use std::collections::{BTreeMap, BTreeSet};

use proofoven_syntax::{Expr, Pattern, ProtoStmt, Spanned, Stmt};

use crate::lower::collect_expr_idents;

// ---------------------------------------------------------------------------
// Gate 7: Party Declarations, Inheritance & t-of-n Validation
//   - E_ADEQ_MISSING_PARTIES
//   - E_ADEQ_UNKNOWN_PARTY
//   - E_ADEQ_PARTY_MISMATCH
//   - W_ADEQ_MISSING_PARTIES
//   - E_ADEQ_THREAT_PARTY_COUNT
// ---------------------------------------------------------------------------

fn pattern_ident_names(pat: &Pattern) -> Vec<String> {
    let mut out = Vec::new();
    match pat {
        Pattern::Ident(s) => out.push(s.clone()),
        Pattern::Tuple(xs) | Pattern::Constructor { args: xs, .. } => {
            for x in xs {
                out.extend(pattern_ident_names(x));
            }
        }
        Pattern::Field { base, .. } | Pattern::Index { base, .. } => {
            out.push(base.clone());
        }
        Pattern::Wildcard | Pattern::Literal(_) => {}
    }
    out
}

fn expr_state_sources(
    expr: &Expr,
    state_slots: &[String],
    tainted: &BTreeMap<String, BTreeSet<String>>,
) -> BTreeSet<String> {
    let mut idents = BTreeSet::new();
    collect_expr_idents(expr, &mut idents);
    let mut sources = BTreeSet::new();
    for id in idents {
        if state_slots.iter().any(|s| s == &id) {
            sources.insert(id.clone());
        }
        if let Some(v) = tainted.get(&id) {
            sources.extend(v.iter().cloned());
        }
    }
    sources
}

struct HandlerReactivity {
    writes: BTreeSet<String>,
    reads: BTreeSet<String>,
}

fn scan_handler_stmts(
    stmts: &[Spanned<Stmt>],
    state_slots: &[String],
    tainted: &mut BTreeMap<String, BTreeSet<String>>,
    writes: &mut BTreeSet<String>,
    reads: &mut BTreeSet<String>,
) {
    for st in stmts {
        match &st.node {
            Stmt::Assign { pattern, value, .. } => {
                let sources = expr_state_sources(&value.node, state_slots, tainted);
                let mut names = pattern_ident_names(pattern);
                if names.is_empty() {
                    names = collect_pattern_idents_public(pattern);
                }
                for name in names {
                    if state_slots.iter().any(|s| s == &name) {
                        writes.insert(name);
                    } else if !sources.is_empty() {
                        tainted.insert(name, sources.clone());
                    }
                }
            }
            Stmt::Sample { pattern, dist } => {
                let sources = expr_state_sources(&dist.node, state_slots, tainted);
                for name in pattern_ident_names(pattern) {
                    if state_slots.iter().any(|s| s == &name) {
                        writes.insert(name);
                    } else if !sources.is_empty() {
                        tainted.insert(name, sources.clone());
                    }
                }
            }
            Stmt::Deliver { msg, .. } => {
                reads.extend(expr_state_sources(&msg.node, state_slots, tainted));
            }
            Stmt::Leak(args) => {
                for a in args {
                    reads.extend(expr_state_sources(&a.value.node, state_slots, tainted));
                }
            }
            Stmt::Output(expr) | Stmt::Yield(expr) | Stmt::Expr(expr) => {
                reads.extend(expr_state_sources(&expr.node, state_slots, tainted));
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                reads.extend(expr_state_sources(&cond.node, state_slots, tainted));
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                reads.extend(expr_state_sources(&cond.node, state_slots, tainted));
                let mut then_taint = tainted.clone();
                scan_handler_stmts(then_branch, state_slots, &mut then_taint, writes, reads);
                if let Some(eb) = else_branch {
                    let mut else_taint = tainted.clone();
                    scan_handler_stmts(eb, state_slots, &mut else_taint, writes, reads);
                }
                // Keep assignments from both branches available conservatively.
                tainted.extend(then_taint);
            }
            Stmt::For { var, iter, body } => {
                reads.extend(expr_state_sources(&iter.node, state_slots, tainted));
                let mut inner = tainted.clone();
                for name in pattern_ident_names(var) {
                    inner.entry(name).or_default();
                }
                scan_handler_stmts(body, state_slots, &mut inner, writes, reads);
            }
            Stmt::While { cond, body, .. } => {
                reads.extend(expr_state_sources(&cond.node, state_slots, tainted));
                let mut inner = tainted.clone();
                scan_handler_stmts(body, state_slots, &mut inner, writes, reads);
            }
            Stmt::Loop { body } => {
                let mut inner = tainted.clone();
                scan_handler_stmts(body, state_slots, &mut inner, writes, reads);
            }
            Stmt::Match { scrutinee, arms } => {
                reads.extend(expr_state_sources(&scrutinee.node, state_slots, tainted));
                for (pat, body) in arms {
                    let mut inner = tainted.clone();
                    for name in pattern_ident_names(pat) {
                        inner.entry(name).or_default();
                    }
                    scan_handler_stmts(body, state_slots, &mut inner, writes, reads);
                }
            }
            Stmt::Recv { pattern, source, .. } => {
                reads.extend(expr_state_sources(&source.node, state_slots, tainted));
                for name in pattern_ident_names(pattern) {
                    if state_slots.iter().any(|s| s == &name) {
                        writes.insert(name);
                    }
                }
            }
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
                reads.extend(expr_state_sources(&e.node, state_slots, tainted));
            }
            _ => {}
        }
    }
}

fn collect_pattern_idents_public(pat: &Pattern) -> Vec<String> {
    let mut out = Vec::new();
    crate::lower::collect_pattern_idents(pat, &mut out);
    out
}

/// Returns functionality state slots that are genuinely reactive: written in
/// one handler and read affecting deliver/leak/output/guard in another handler.
pub(super) fn reactive_state_slots(state_slots: &[String], body: &[Spanned<ProtoStmt>]) -> Vec<String> {
    if state_slots.is_empty() {
        return Vec::new();
    }
    let mut activations: Vec<HandlerReactivity> = Vec::new();
    collect_handler_reactivity(body, state_slots, &mut activations);
    let mut out = Vec::new();
    for slot in state_slots {
        let written_in: BTreeSet<usize> = activations
            .iter()
            .enumerate()
            .filter(|(_, a)| a.writes.contains(slot))
            .map(|(i, _)| i)
            .collect();
        let read_in: BTreeSet<usize> = activations
            .iter()
            .enumerate()
            .filter(|(_, a)| a.reads.contains(slot))
            .map(|(i, _)| i)
            .collect();
        let different = read_in.iter().any(|r| written_in.iter().any(|w| w != r));
        if different {
            out.push(slot.clone());
        }
    }
    out
}

fn collect_handler_reactivity(
    body: &[Spanned<ProtoStmt>],
    state_slots: &[String],
    activations: &mut Vec<HandlerReactivity>,
) {
    for ps in body {
        match &ps.node {
            ProtoStmt::OnHandler { guard, body, .. } => {
                let mut tainted: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
                let mut writes = BTreeSet::new();
                let mut reads = BTreeSet::new();
                if let Some(g) = guard {
                    reads.extend(expr_state_sources(&g.node, state_slots, &tainted));
                }
                scan_handler_stmts(body, state_slots, &mut tainted, &mut writes, &mut reads);
                activations.push(HandlerReactivity { writes, reads });
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                collect_handler_reactivity(body, state_slots, activations);
            }
            _ => {}
        }
    }
}

pub(super) fn protocol_has_persistent_locals(body: &[Spanned<ProtoStmt>]) -> bool {
    for ps in body {
        match &ps.node {
            ProtoStmt::State(_) => return true,
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                if protocol_has_persistent_locals(body) {
                    return true;
                }
            }
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                if stmts_have_persistent_binding(body) {
                    return true;
                }
            }
            ProtoStmt::Stmt(st) => {
                let sp = Spanned::new(st.clone(), ps.span);
                if stmts_have_persistent_binding(std::slice::from_ref(&sp)) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn stmts_have_persistent_binding(stmts: &[Spanned<Stmt>]) -> bool {
    for st in stmts {
        match &st.node {
            Stmt::Assign { .. } | Stmt::Sample { .. } | Stmt::Recv { .. } => return true,
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                if stmts_have_persistent_binding(then_branch)
                    || else_branch
                        .as_ref()
                        .is_some_and(|b| stmts_have_persistent_binding(b))
                {
                    return true;
                }
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                if stmts_have_persistent_binding(body) {
                    return true;
                }
            }
            Stmt::Match { arms, .. } => {
                for (_, body) in arms {
                    if stmts_have_persistent_binding(body) {
                        return true;
                    }
                }
            }
            _ => {}
        }
    }
    false
}

pub(super) fn collect_proto_declared_state(body: &[Spanned<ProtoStmt>], out: &mut Vec<String>) {
    for ps in body {
        match &ps.node {
            ProtoStmt::State(fields) => {
                for (n, _) in fields {
                    if !out.contains(n) {
                        out.push(n.clone());
                    }
                }
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                collect_proto_declared_state(body, out);
            }
            ProtoStmt::PartyBlock { body, .. } => {
                for st in body {
                    collect_stmt_declared_state(st, out);
                }
            }
            ProtoStmt::OnHandler { body, .. } => {
                for st in body {
                    collect_stmt_declared_state(st, out);
                }
            }
            _ => {}
        }
    }
}

fn collect_stmt_declared_state(st: &Spanned<Stmt>, out: &mut Vec<String>) {
    match &st.node {
        Stmt::If {
            then_branch,
            else_branch,
            ..
        } => {
            for s in then_branch {
                collect_stmt_declared_state(s, out);
            }
            if let Some(eb) = else_branch {
                for s in eb {
                    collect_stmt_declared_state(s, out);
                }
            }
        }
        Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
            for s in body {
                collect_stmt_declared_state(s, out);
            }
        }
        Stmt::Match { arms, .. } => {
            for (_, body) in arms {
                for s in body {
                    collect_stmt_declared_state(s, out);
                }
            }
        }
        _ => {}
    }
}

pub(super) fn collect_proto_leak_fields(body: &[Spanned<ProtoStmt>]) -> Vec<String> {
    let mut out = Vec::new();
    for ps in body {
        match &ps.node {
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                out.extend(collect_proto_leak_fields(body));
            }
            ProtoStmt::PartyBlock { body, .. }
            | ProtoStmt::OnHandler { body, .. } => {
                collect_stmt_leak_fields(body, &mut out);
            }
            ProtoStmt::Stmt(st) => {
                let sp = Spanned::new(st.clone(), ps.span);
                collect_stmt_leak_fields(std::slice::from_ref(&sp), &mut out);
            }
            _ => {}
        }
    }
    out.sort();
    out.dedup();
    out
}

fn collect_stmt_leak_fields(stmts: &[Spanned<Stmt>], out: &mut Vec<String>) {
    for st in stmts {
        match &st.node {
            Stmt::Leak(args) => {
                for a in args {
                    if let Some(n) = &a.name {
                        out.push(n.clone());
                    }
                }
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                collect_stmt_leak_fields(body, out);
            }
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                collect_stmt_leak_fields(then_branch, out);
                if let Some(eb) = else_branch {
                    collect_stmt_leak_fields(eb, out);
                }
            }
            Stmt::Match { arms, .. } => {
                for (_, body) in arms {
                    collect_stmt_leak_fields(body, out);
                }
            }
            _ => {}
        }
    }
}

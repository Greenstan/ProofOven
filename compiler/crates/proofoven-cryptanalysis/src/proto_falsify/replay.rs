use crate::witness::{AccessModel, AttackGoal, AttackWitness};
use proofoven_ir::ProtoItem;
use proofoven_syntax::{BinOp, Expr, ProtoStmt, Span, Spanned, Stmt};
use std::collections::BTreeSet;

use super::ast_helpers::{
    collect_expr_idents,
    collect_pattern_idents,
    collect_stmt_all_idents,
    make_heuristic_witness,
};

pub(super) fn collect_proto_state_vars(body: &[Spanned<ProtoStmt>]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for item in body {
        match &item.node {
            ProtoStmt::State(fields) => {
                for (k, _) in fields {
                    out.insert(k.clone());
                }
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                out.extend(collect_proto_state_vars(body));
            }
            _ => {}
        }
    }
    out
}

pub(super) fn collect_proto_idents_and_samples(
    body: &[Spanned<ProtoStmt>],
    used: &mut BTreeSet<String>,
    resampled: &mut BTreeSet<String>,
) {
    for item in body {
        match &item.node {
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                for s in body {
                    collect_stmt_all_idents(&s.node, used);
                    collect_stmt_sampled_names(&s.node, resampled);
                }
            }
            ProtoStmt::SendArrow { msg, .. } => {
                collect_expr_idents(&msg.node, used);
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                collect_proto_idents_and_samples(body, used, resampled);
            }
            ProtoStmt::Stmt(s) => {
                collect_stmt_all_idents(s, used);
                collect_stmt_sampled_names(s, resampled);
            }
            ProtoStmt::State(_) => {}
        }
    }
}

pub(super) fn collect_stmt_sampled_names(stmt: &Stmt, out: &mut BTreeSet<String>) {
    match stmt {
        Stmt::Sample { pattern, .. } => {
            let mut names = Vec::new();
            collect_pattern_idents(pattern, &mut names);
            out.extend(names);
        }
        Stmt::Assign { pattern, value, .. } if matches!(value.node, Expr::InlineSample(_)) => {
            let mut names = Vec::new();
            collect_pattern_idents(pattern, &mut names);
            out.extend(names);
        }
        Stmt::If { then_branch, else_branch, .. } => {
            for s in then_branch {
                collect_stmt_sampled_names(&s.node, out);
            }
            if let Some(eb) = else_branch {
                for s in eb {
                    collect_stmt_sampled_names(&s.node, out);
                }
            }
        }
        Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
            for s in body {
                collect_stmt_sampled_names(&s.node, out);
            }
        }
        _ => {}
    }
}

#[derive(Default)]
struct ReplayFacts {
    state_vars: BTreeSet<String>,
    loop_vars: BTreeSet<String>,
    roundish_vars: BTreeSet<String>,
    updated_state_vars: BTreeSet<String>,
    guard_state_vars: BTreeSet<String>,
    manual_rounds: usize,
    has_loop_round: bool,
    has_send: bool,
    first_sender: Option<String>,
    first_receiver: Option<String>,
}

fn collect_replay_facts(body: &[Spanned<ProtoStmt>], facts: &mut ReplayFacts) {
    for item in body {
        match &item.node {
            ProtoStmt::State(entries) => {
                for (name, _) in entries {
                    facts.state_vars.insert(name.clone());
                }
            }
            ProtoStmt::ManualRound { body, .. } => {
                facts.manual_rounds += 1;
                collect_replay_facts(body, facts);
            }
            ProtoStmt::LoopRound { var, body, .. } => {
                facts.has_loop_round = true;
                facts.loop_vars.insert(var.clone());
                facts.roundish_vars.insert(var.clone());
                collect_replay_facts(body, facts);
            }
            ProtoStmt::Phase { body, .. } => collect_replay_facts(body, facts),
            ProtoStmt::SendArrow { from, to, .. } => {
                facts.has_send = true;
                if facts.first_sender.is_none() {
                    facts.first_sender = Some(from.clone());
                }
                if facts.first_receiver.is_none() {
                    facts.first_receiver = Some(to.clone());
                }
            }
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                for s in body {
                    collect_replay_stmt(&s.node, facts);
                }
            }
            ProtoStmt::Stmt(s) => collect_replay_stmt(s, facts),
        }
    }
}

fn collect_replay_stmt(stmt: &Stmt, facts: &mut ReplayFacts) {
    match stmt {
        Stmt::Assign { pattern, value, .. } => {
            let mut lhs = Vec::new();
            collect_pattern_idents(pattern, &mut lhs);
            for n in &lhs {
                if facts.state_vars.contains(n) {
                    facts.updated_state_vars.insert(n.clone());
                }
            }
            if let Some(sv) = state_plus_one_operand(&value.node, &facts.state_vars) {
                let _ = sv;
                for n in lhs {
                    facts.roundish_vars.insert(n);
                }
            }
        }
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            if let Some(s) = freshness_guard_state_var(&cond.node, facts) {
                facts.guard_state_vars.insert(s);
            }
        }
        Stmt::Send { .. } | Stmt::Recv { .. } => facts.has_send = true,
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(s) = freshness_guard_state_var(&cond.node, facts) {
                facts.guard_state_vars.insert(s);
            }
            for s in then_branch {
                collect_replay_stmt(&s.node, facts);
            }
            if let Some(eb) = else_branch {
                for s in eb {
                    collect_replay_stmt(&s.node, facts);
                }
            }
        }
        Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
            for s in body {
                collect_replay_stmt(&s.node, facts);
            }
        }
        Stmt::Match { scrutinee, arms } => {
            if let Some(s) = freshness_guard_state_var(&scrutinee.node, facts) {
                facts.guard_state_vars.insert(s);
            }
            for (_, body) in arms {
                for s in body {
                    collect_replay_stmt(&s.node, facts);
                }
            }
        }
        _ => {}
    }
}

fn is_ident_named(expr: &Expr, names: &BTreeSet<String>) -> Option<String> {
    match expr {
        Expr::Ident(s) if names.contains(s) => Some(s.clone()),
        _ => None,
    }
}

fn state_plus_one_operand(expr: &Expr, state_vars: &BTreeSet<String>) -> Option<String> {
    match expr {
        Expr::Binary { op: BinOp::Add, lhs, rhs } => {
            if matches!(lhs.node, Expr::Int(1)) {
                is_ident_named(&rhs.node, state_vars)
            } else if matches!(rhs.node, Expr::Int(1)) {
                is_ident_named(&lhs.node, state_vars)
            } else {
                None
            }
        }
        Expr::Binary { op: BinOp::Mod, lhs, .. } => state_plus_one_operand(&lhs.node, state_vars),
        _ => None,
    }
}

/// Structural freshness guard: `round == counter + 1` (or `counter == round - 1`),
/// where `round` is a loop round variable and `counter` is a persistent state slot.
fn freshness_guard_state_var(expr: &Expr, facts: &ReplayFacts) -> Option<String> {
    match expr {
        Expr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
        } => freshness_guard_state_var(&lhs.node, facts)
            .or_else(|| freshness_guard_state_var(&rhs.node, facts)),
        Expr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } => match_round_eq_counter_plus_one(&lhs.node, &rhs.node, facts)
            .or_else(|| match_round_eq_counter_plus_one(&rhs.node, &lhs.node, facts)),
        _ => None,
    }
}

fn match_round_eq_counter_plus_one(
    round_side: &Expr,
    counter_side: &Expr,
    facts: &ReplayFacts,
) -> Option<String> {
    let _round = is_ident_named(round_side, &facts.roundish_vars)?;
    match counter_side {
        Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } => {
            let one_lhs = matches!(lhs.node, Expr::Int(1));
            let one_rhs = matches!(rhs.node, Expr::Int(1));
            if one_lhs {
                is_ident_named(&rhs.node, &facts.state_vars)
            } else if one_rhs {
                is_ident_named(&lhs.node, &facts.state_vars)
            } else {
                None
            }
        }
        Expr::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        } if matches!(rhs.node, Expr::Int(1)) => {
            // Counter is written as `(round - 1) == counter`; re-use matcher by
            // swapping the counter/round roles is handled at the caller for the
            // common `counter == round - 1` shape only.
            let _ = lhs;
            None
        }
        _ => None,
    }
}

fn freshness_guard_state_var_reversed(expr: &Expr, facts: &ReplayFacts) -> Option<String> {
    // Also accept `counter == round - 1`.
    match expr {
        Expr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } => {
            let counter = is_ident_named(&lhs.node, &facts.state_vars)?;
            match &rhs.node {
                Expr::Binary {
                    op: BinOp::Sub,
                    lhs: r,
                    rhs: one,
                } if matches!(one.node, Expr::Int(1))
                    && is_ident_named(&r.node, &facts.roundish_vars).is_some() =>
                {
                    Some(counter)
                }
                _ => None,
            }
        }
        _ => None,
    }
}

pub(super) fn detect_replay(
    name: &str,
    requires: &[Spanned<Expr>],
    body: &[Spanned<ProtoStmt>],
    _proto_item: Option<&ProtoItem>,
    span: Span,
    witnesses: &mut Vec<AttackWitness>,
) {
    let mut facts = ReplayFacts::default();
    collect_replay_facts(body, &mut facts);
    // Collect reversed `counter == round - 1` forms too.
    let mut reversed_guards = BTreeSet::new();
    collect_reversed_freshness_guards(body, &facts, &mut reversed_guards);
    facts.guard_state_vars.extend(reversed_guards);

    let has_valid_guard = facts
        .guard_state_vars
        .iter()
        .any(|s| facts.updated_state_vars.contains(s));
    let _ = requires; // requires text is never used as a guard heuristic

    let is_multi_round =
        facts.has_loop_round || (facts.manual_rounds >= 2 && !facts.state_vars.is_empty());
    if !is_multi_round || !facts.has_send || has_valid_guard {
        return;
    }

    let sender = facts
        .first_sender
        .unwrap_or_else(|| "Client".to_string());
    let receiver = facts
        .first_receiver
        .unwrap_or_else(|| "Server".to_string());
    let summary = format!(
        "Multi-round protocol `{name}` has no structural round-freshness guard pinning a loop round variable to `state_counter + 1` with a matching state update: replaying a prior-round message from `{sender}` into `{receiver}` is not rejected."
    );
    let repairs = vec![
        format!("Maintain a persistent round counter in `state:` on `{receiver}` and update it after each accepted round."),
        "Add `verify r == <counter> + 1 else abort(...)` before updating state or emitting outputs.".to_string(),
    ];
    let trace = vec![
        format!("Structural scan: loop_round={}, manual_rounds={}, state_slots={:?}", facts.has_loop_round, facts.manual_rounds, facts.state_vars),
        format!("No freshness guard binding a round variable to `state + 1` with a state update was found (abort strings are ignored)."),
    ];
    witnesses.push(make_heuristic_witness(
        "PROTO-REPLAY",
        "Replay",
        name,
        span,
        summary,
        trace,
        AttackGoal::SoundnessBreak,
        AccessModel::ActiveProtocol,
        repairs,
    ));
}

fn collect_reversed_freshness_guards(
    body: &[Spanned<ProtoStmt>],
    facts: &ReplayFacts,
    out: &mut BTreeSet<String>,
) {
    fn scan_stmt(stmt: &Stmt, facts: &ReplayFacts, out: &mut BTreeSet<String>) {
        match stmt {
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                if let Some(s) = freshness_guard_state_var_reversed(&cond.node, facts) {
                    out.insert(s);
                }
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                if let Some(s) = freshness_guard_state_var_reversed(&cond.node, facts) {
                    out.insert(s);
                }
                for s in then_branch {
                    scan_stmt(&s.node, facts, out);
                }
                if let Some(eb) = else_branch {
                    for s in eb {
                        scan_stmt(&s.node, facts, out);
                    }
                }
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                for s in body {
                    scan_stmt(&s.node, facts, out);
                }
            }
            Stmt::Match { arms, .. } => {
                for (_, body) in arms {
                    for s in body {
                        scan_stmt(&s.node, facts, out);
                    }
                }
            }
            _ => {}
        }
    }
    for item in body {
        match &item.node {
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => collect_reversed_freshness_guards(body, facts, out),
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                for s in body {
                    scan_stmt(&s.node, facts, out);
                }
            }
            ProtoStmt::Stmt(s) => scan_stmt(s, facts, out),
            _ => {}
        }
    }
}


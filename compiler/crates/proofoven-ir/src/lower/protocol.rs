use std::collections::{BTreeMap, BTreeSet};

use proofoven_syntax::*;

use crate::names::QualifiedName;
use crate::types::{CohortIr, ProtoItem, ProtocolIr};

use super::ast_helpers::{format_expr, push_unique};
use super::protocol_info::collect_proto_info;
use super::threat_parse::{eval_const_u64, parse_corruption_mode};

/// Lower dedicated [`CohortDecl`] AST nodes into [`CohortIr`] entries (Spec 14 PRO-21).
pub fn lower_cohort_decls(cohorts: &[Spanned<CohortDecl>]) -> Vec<CohortIr> {
    cohorts
        .iter()
        .map(|item| {
            let CohortDecl {
                name,
                size,
                threshold,
            } = &item.node;
            let size_expr = format_expr(&size.node);
            let size_const = eval_const_u64(&size.node);
            let (threshold_expr, threshold_const) = match threshold {
                Some(t) => (Some(format_expr(&t.node)), eval_const_u64(&t.node)),
                None => (None, None),
            };
            CohortIr {
                name: name.clone(),
                size_expr,
                size_const,
                threshold_expr,
                threshold_const,
                span: item.span,
            }
        })
        .collect()
}

pub(super) fn collect_functionality_parties(items: &[Spanned<TopDecl>]) -> BTreeMap<String, Vec<String>> {
    let mut out = BTreeMap::new();
    for item in items {
        match &item.node {
            TopDecl::Functionality {
                name,
                parties,
                cohorts,
                ..
            } => {
                let mut resolved = Vec::new();
                for p in parties {
                    push_unique(&mut resolved, p);
                }
                for c in lower_cohort_decls(cohorts) {
                    push_unique(&mut resolved, &c.name);
                }
                out.insert(name.clone(), resolved);
            }
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. } => {
                out.extend(collect_functionality_parties(body));
            }
            _ => {}
        }
    }
    out
}

pub(super) fn realizes_head_name(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Ident(s) => Some(s.clone()),
        Expr::Field { field, .. } => Some(field.clone()),
        Expr::Call { callee, .. } => realizes_head_name(&callee.node),
        _ => None,
    }
}

/// Lower every `TopDecl::Protocol` (including nested inside modules) into [`ProtocolIr`].
pub fn lower_protocol_irs(ast: &SourceFile) -> Vec<ProtocolIr> {
    let mut out = Vec::new();
    let functionality_parties = collect_functionality_parties(&ast.items);
    let mut module_path = Vec::new();
    collect_protocol_irs(&ast.items, &mut module_path, &functionality_parties, &mut out);
    out
}

fn collect_protocol_irs(
    items: &[Spanned<TopDecl>],
    module_path: &mut Vec<String>,
    functionality_parties: &BTreeMap<String, Vec<String>>,
    out: &mut Vec<ProtocolIr>,
) {
    for decl in items {
        match &decl.node {
            TopDecl::Module { name, body, .. } => {
                module_path.push(name.clone());
                collect_protocol_irs(body, module_path, functionality_parties, out);
                module_path.pop();
            }
            TopDecl::Algebra { body, .. } | TopDecl::Scheme { body, .. } => {
                collect_protocol_irs(body, module_path, functionality_parties, out);
            }
            TopDecl::Protocol {
                name,
                parties,
                realizes,
                requires,
                assuming,
                threat,
                body,
                cohorts,
                ..
            } => {
                let qname = QualifiedName::in_module(module_path.clone(), name).display_name();
                let inherited = if parties.is_empty() {
                    realizes
                        .as_ref()
                        .and_then(|e| realizes_head_name(&e.node))
                        .and_then(|fname| functionality_parties.get(&fname).cloned())
                        .unwrap_or_default()
                } else {
                    Vec::new()
                };
                out.push(lower_protocol_ir(
                    &qname,
                    parties,
                    &inherited,
                    realizes.as_ref().map(|e| &e.node),
                    requires,
                    assuming,
                    threat.as_deref(),
                    body,
                    cohorts,
                    decl.span,
                ));
            }
            _ => {}
        }
    }
}

/// Collect every party identifier referenced in a protocol body along with its first-use [`Span`].
///
/// Covers `P: ...` action blocks, `P -> Q: ...` message arrows, `send ... to Q`,
/// `deliver(P, ...)`, and `on input(P, ...)` handlers.
pub fn collect_used_parties(body: &[Spanned<ProtoStmt>]) -> Vec<(String, Span)> {
    let mut out: Vec<(String, Span)> = Vec::new();
    let mut seen = BTreeSet::new();
    collect_used_parties_proto(body, &mut seen, &mut out);
    out
}

fn push_used_party(
    name: &str,
    span: Span,
    seen: &mut BTreeSet<String>,
    out: &mut Vec<(String, Span)>,
) {
    if !name.is_empty() && seen.insert(name.to_string()) {
        out.push((name.to_string(), span));
    }
}

fn collect_used_parties_proto(
    stmts: &[Spanned<ProtoStmt>],
    seen: &mut BTreeSet<String>,
    out: &mut Vec<(String, Span)>,
) {
    for item in stmts {
        match &item.node {
            ProtoStmt::State(_) => {}
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                collect_used_parties_proto(body, seen, out);
            }
            ProtoStmt::PartyBlock { party, body } => {
                push_used_party(party, item.span, seen, out);
                collect_used_parties_stmts(body, seen, out);
            }
            ProtoStmt::SendArrow { from, to, .. } => {
                push_used_party(from, item.span, seen, out);
                push_used_party(to, item.span, seen, out);
            }
            ProtoStmt::OnHandler { trigger, args, body, .. } => {
                if trigger == "input" {
                    if let Some(first) = args.first() {
                        if let Expr::Ident(p) = &first.node {
                            push_used_party(p, first.span, seen, out);
                        }
                    }
                }
                collect_used_parties_stmts(body, seen, out);
            }
            ProtoStmt::Stmt(s) => {
                collect_used_parties_single_stmt(s, item.span, seen, out);
            }
        }
    }
}

fn collect_used_parties_stmts(
    stmts: &[Spanned<Stmt>],
    seen: &mut BTreeSet<String>,
    out: &mut Vec<(String, Span)>,
) {
    for s in stmts {
        collect_used_parties_single_stmt(&s.node, s.span, seen, out);
    }
}

fn collect_used_parties_single_stmt(
    stmt: &Stmt,
    span: Span,
    seen: &mut BTreeSet<String>,
    out: &mut Vec<(String, Span)>,
) {
    match stmt {
        Stmt::Deliver { party, .. } => push_used_party(party, span, seen, out),
        Stmt::Send { to, .. } => push_used_party(to, span, seen, out),
        Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
            collect_used_parties_stmts(body, seen, out);
        }
        Stmt::If {
            then_branch,
            else_branch,
            ..
        } => {
            collect_used_parties_stmts(then_branch, seen, out);
            if let Some(eb) = else_branch {
                collect_used_parties_stmts(eb, seen, out);
            }
        }
        Stmt::Match { arms, .. } => {
            for (_, body) in arms {
                collect_used_parties_stmts(body, seen, out);
            }
        }
        _ => {}
    }
}

fn lower_protocol_ir(
    name: &str,
    declared_parties_in: &[String],
    inherited_parties_in: &[String],
    realizes: Option<&Expr>,
    requires: &[Spanned<Expr>],
    assuming: &[Spanned<Expr>],
    threat: Option<&str>,
    body: &[Spanned<ProtoStmt>],
    cohorts_in: &[Spanned<CohortDecl>],
    span: Span,
) -> ProtocolIr {
    let mut declared_parties = Vec::new();
    let mut parties = Vec::new();
    for p in declared_parties_in {
        push_unique(&mut declared_parties, p);
        push_unique(&mut parties, p);
    }
    for p in inherited_parties_in {
        push_unique(&mut parties, p);
    }
    let mut manual_rounds = 0usize;
    let mut loop_rounds = Vec::new();
    let mut has_state = false;
    let mut has_on = false;
    let mut has_loop = false;
    let mut has_send_arrow = false;
    let mut has_verify = false;
    let mut has_replay_guard = false;
    let cohorts = lower_cohort_decls(cohorts_in);
    for c in &cohorts {
        push_unique(&mut parties, &c.name);
    }
    let mut on_heal_hooks = Vec::new();

    collect_proto_info(
        body,
        &mut parties,
        &mut manual_rounds,
        &mut loop_rounds,
        &mut has_state,
        &mut has_on,
        &mut has_loop,
        &mut has_send_arrow,
        &mut has_verify,
        &mut has_replay_guard,
        &mut on_heal_hooks,
    );

    let rounds_expr = if !loop_rounds.is_empty() {
        let joined = loop_rounds.join(", ");
        if manual_rounds > 0 {
            format!("{joined} + {manual_rounds}")
        } else {
            joined
        }
    } else if manual_rounds > 0 {
        manual_rounds.to_string()
    } else if has_loop {
        "unbounded".to_string()
    } else if has_send_arrow {
        "1".to_string()
    } else {
        "0".to_string()
    };

    let stateful = has_state || has_on || !loop_rounds.is_empty() || manual_rounds > 1 || has_loop;
    let corruption_mode = threat.map(parse_corruption_mode);

    ProtocolIr {
        name: name.to_string(),
        realizes: realizes.map(format_expr),
        declared_parties,
        parties,
        rounds_expr,
        stateful,
        requires: requires.iter().map(|e| format_expr(&e.node)).collect(),
        assuming: assuming.iter().map(|e| format_expr(&e.node)).collect(),
        threat: threat.map(|s| s.to_string()),
        corruption_mode,
        cohorts,
        on_heal_hooks,
        has_verify,
        has_replay_guard,
        span,
    }
}

pub(super) fn lower_proto_item(
    name: &str,
    declared_parties_in: &[String],
    inherited_parties_in: &[String],
    realizes: Option<&Expr>,
    requires: &[Spanned<Expr>],
    assuming: &[Spanned<Expr>],
    threat: Option<&str>,
    body: &[Spanned<ProtoStmt>],
    cohorts_in: &[Spanned<CohortDecl>],
    span: Span,
) -> ProtoItem {
    let p = lower_protocol_ir(
        name,
        declared_parties_in,
        inherited_parties_in,
        realizes,
        requires,
        assuming,
        threat,
        body,
        cohorts_in,
        span,
    );
    ProtoItem {
        name: p.name,
        realizes: p.realizes,
        declared_parties: p.declared_parties,
        parties: p.parties,
        rounds_expr: p.rounds_expr,
        stateful: p.stateful,
        requires: p.requires,
        assuming: p.assuming,
        threat: p.threat,
        has_verify: p.has_verify,
        has_replay_guard: p.has_replay_guard,
        span: p.span,
    }
}

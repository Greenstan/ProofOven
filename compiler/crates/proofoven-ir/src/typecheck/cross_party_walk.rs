use proofoven_syntax::*;
use std::collections::BTreeSet;

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::collect_pattern_idents;

use super::cross_party_state::{CrossPartyState, check_party_expr_reads, collect_transmitted_expr_forms, collect_transmitted_idents, expr_wire_arity};

pub(super) fn collect_proto_state_fields(stmts: &[Spanned<ProtoStmt>], shared: &mut BTreeSet<String>) {
    for item in stmts {
        match &item.node {
            ProtoStmt::State(fields) => {
                for (name, _) in fields {
                    shared.insert(name.clone());
                }
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                collect_proto_state_fields(body, shared);
            }
            _ => {}
        }
    }
}

pub(super) fn check_cross_party_proto_stmts(
    stmts: &[Spanned<ProtoStmt>],
    state: &mut CrossPartyState,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for item in stmts {
        match &item.node {
            ProtoStmt::State(fields) => {
                for (name, _) in fields {
                    state.shared_vars.insert(name.clone());
                }
            }
            ProtoStmt::ManualRound { body, .. } | ProtoStmt::Phase { body, .. } => {
                check_cross_party_proto_stmts(body, state, diags);
            }
            ProtoStmt::LoopRound { var, body, .. } => {
                state.shared_vars.insert(var.clone());
                check_cross_party_proto_stmts(body, state, diags);
            }
            ProtoStmt::PartyBlock { party, body } => {
                let mut lexical = BTreeSet::new();
                check_cross_party_stmts(party, body, state, &mut lexical, diags);
            }
            ProtoStmt::SendArrow { from, to, msg } => {
                // Sender reads `msg` in its own visibility scope.
                let lexical = BTreeSet::new();
                check_party_expr_reads(from, &msg.node, msg.span, state, &lexical, diags);
                // Propagate directly transmitted identifiers and canonical wire expressions to `to`.
                let mut tx_idents = BTreeSet::new();
                collect_transmitted_idents(&msg.node, &mut tx_idents);
                let to_vis = state.party_visible.entry(to.clone()).or_default();
                for id in tx_idents {
                    to_vis.insert(id);
                }
                let mut tx_exprs = BTreeSet::new();
                collect_transmitted_expr_forms(&msg.node, &mut tx_exprs);
                if !tx_exprs.is_empty() {
                    state
                        .party_visible_exprs
                        .entry(to.clone())
                        .or_default()
                        .extend(tx_exprs);
                }
                // Record wire tuple arity in FIFO queue for `(from, to)`.
                let arity = expr_wire_arity(&msg.node, from, &state.party_tuple_arities);
                state.push_wire_msg(from, to, arity, msg.span);
            }
            ProtoStmt::OnHandler { .. } => {
                // Reactive handlers have their own event scope.
            }
            ProtoStmt::Stmt(s) => {
                // Protocol-level statement outside any PartyBlock defines shared setup bindings.
                match s {
                    Stmt::Assign { pattern, .. }
                    | Stmt::Sample { pattern, .. }
                    | Stmt::Recv { pattern, .. } => {
                        let mut bound = Vec::new();
                        collect_pattern_idents(pattern, &mut bound);
                        for v in bound {
                            state.shared_vars.insert(v);
                        }
                    }
                    _ => {}
                }
            }
        }
    }
}

pub(super) fn check_cross_party_stmts(
    party: &str,
    stmts: &[Spanned<Stmt>],
    state: &mut CrossPartyState,
    lexical_shadow: &mut BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, value, .. } => {
                check_party_expr_reads(party, &value.node, value.span, state, lexical_shadow, diags);
                if let Pattern::Ident(name) = pattern {
                    let arity = expr_wire_arity(&value.node, party, &state.party_tuple_arities);
                    if let Some(n) = arity {
                        state
                            .party_tuple_arities
                            .insert((party.to_string(), name.clone()), Some(n));
                    } else {
                        state
                            .party_tuple_arities
                            .insert((party.to_string(), name.clone()), None);
                    }
                }
                check_party_pattern_reads(party, pattern, s.span, state, lexical_shadow, diags);
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                for v in bound {
                    state.record_party_def(party, v, s.span);
                }
            }
            Stmt::Sample { pattern, dist, .. } => {
                check_party_expr_reads(party, &dist.node, dist.span, state, lexical_shadow, diags);
                check_party_pattern_reads(party, pattern, s.span, state, lexical_shadow, diags);
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                for v in bound {
                    state.party_tuple_arities.remove(&(party.to_string(), v.clone()));
                    state.record_party_def(party, v, s.span);
                }
            }
            Stmt::Recv {
                pattern,
                source,
                from_recv,
                ..
            } => {
                if !from_recv {
                    check_party_expr_reads(
                        party,
                        &source.node,
                        source.span,
                        state,
                        lexical_shadow,
                        diags,
                    );
                } else {
                    // Explicit `recv`: dequeue from FIFO wire queue and validate tuple destructuring
                    // arity only when the sent arity is statically known (`Some(n)`).
                    let recv_arity = match pattern {
                        Pattern::Tuple(pats) => pats.len(),
                        _ => 1,
                    };
                    let sender_name = match &source.node {
                        Expr::Ident(id) => Some(id.as_str()),
                        Expr::Str(s) => Some(s.as_str()),
                        _ => None,
                    };
                    let matched_wire = state.pop_wire_msg(party, sender_name);
                    if recv_arity > 1 {
                        if let Some((from_party, Some(sent_arity), _)) = matched_wire {
                            if sent_arity != recv_arity {
                                diags.push(
                                    DiagnosticEnvelope::error(
                                        "E_TYPE_WIRE_ARITY_MISMATCH",
                                        OvenVerdict::Raw,
                                        s.span,
                                        format!(
                                            "protocol '{}': party '{}' destructures {recv_arity} tuple elements on `recv`, but '{}' sent {sent_arity} element(s)",
                                            state.protocol_name, party, from_party
                                        ),
                                    )
                                    .with_cause(BurnCause::SyntaxOrTypeError)
                                    .with_repair(format!(
                                        "Match the `recv` tuple pattern in '{party}' to the {sent_arity}-element wire message sent by '{from_party}'."
                                    )),
                                );
                            }
                        }
                    }
                }
                check_party_pattern_reads(party, pattern, s.span, state, lexical_shadow, diags);
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                for v in bound {
                    state.party_tuple_arities.remove(&(party.to_string(), v.clone()));
                    state.record_party_def(party, v, s.span);
                }
            }
            Stmt::Send { msg, to } => {
                check_party_expr_reads(party, &msg.node, msg.span, state, lexical_shadow, diags);
                let mut tx_idents = BTreeSet::new();
                collect_transmitted_idents(&msg.node, &mut tx_idents);
                let to_vis = state.party_visible.entry(to.clone()).or_default();
                for id in tx_idents {
                    to_vis.insert(id);
                }
                let mut tx_exprs = BTreeSet::new();
                collect_transmitted_expr_forms(&msg.node, &mut tx_exprs);
                if !tx_exprs.is_empty() {
                    state
                        .party_visible_exprs
                        .entry(to.clone())
                        .or_default()
                        .extend(tx_exprs);
                }
                let arity = expr_wire_arity(&msg.node, party, &state.party_tuple_arities);
                state.push_wire_msg(party, to, arity, msg.span);
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                check_party_expr_reads(party, &cond.node, cond.span, state, lexical_shadow, diags);
            }
            Stmt::Deliver { msg, .. }
            | Stmt::Output(msg)
            | Stmt::Yield(msg)
            | Stmt::Expr(msg) => {
                check_party_expr_reads(party, &msg.node, msg.span, state, lexical_shadow, diags);
            }
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
                check_party_expr_reads(party, &e.node, e.span, state, lexical_shadow, diags);
            }
            Stmt::Print(es) | Stmt::Log(es) => {
                for e in es {
                    check_party_expr_reads(party, &e.node, e.span, state, lexical_shadow, diags);
                }
            }
            Stmt::Leak(args) | Stmt::Plot { args } => {
                for a in args {
                    check_party_expr_reads(party, &a.value.node, a.value.span, state, lexical_shadow, diags);
                }
            }
            Stmt::StepRound { round } => {
                check_party_expr_reads(party, &round.node, round.span, state, lexical_shadow, diags);
            }
            Stmt::Time { expr, iters, .. } => {
                check_party_expr_reads(party, &expr.node, expr.span, state, lexical_shadow, diags);
                if let Some(it) = iters {
                    check_party_expr_reads(party, &it.node, it.span, state, lexical_shadow, diags);
                }
            }
            Stmt::BigO { target, vary } => {
                check_party_expr_reads(party, &target.node, target.span, state, lexical_shadow, diags);
                for (_, v) in vary {
                    check_party_expr_reads(party, &v.node, v.span, state, lexical_shadow, diags);
                }
            }
            Stmt::If { cond, then_branch, else_branch } => {
                check_party_expr_reads(party, &cond.node, cond.span, state, lexical_shadow, diags);
                let mut then_lex = lexical_shadow.clone();
                check_cross_party_stmts(party, then_branch, state, &mut then_lex, diags);
                if let Some(eb) = else_branch {
                    let mut else_lex = lexical_shadow.clone();
                    check_cross_party_stmts(party, eb, state, &mut else_lex, diags);
                }
            }
            Stmt::Match { scrutinee, arms } => {
                check_party_expr_reads(
                    party,
                    &scrutinee.node,
                    scrutinee.span,
                    state,
                    lexical_shadow,
                    diags,
                );
                for (pat, body) in arms {
                    let mut arm_lex = lexical_shadow.clone();
                    let mut bound = Vec::new();
                    collect_pattern_idents(pat, &mut bound);
                    arm_lex.extend(bound);
                    check_cross_party_stmts(party, body, state, &mut arm_lex, diags);
                }
            }
            Stmt::For { var, iter, body } => {
                check_party_expr_reads(party, &iter.node, iter.span, state, lexical_shadow, diags);
                let mut loop_lex = lexical_shadow.clone();
                let mut bound = Vec::new();
                collect_pattern_idents(var, &mut bound);
                loop_lex.extend(bound);
                check_cross_party_stmts(party, body, state, &mut loop_lex, diags);
            }
            Stmt::While { cond, body, .. } => {
                check_party_expr_reads(party, &cond.node, cond.span, state, lexical_shadow, diags);
                let mut loop_lex = lexical_shadow.clone();
                check_cross_party_stmts(party, body, state, &mut loop_lex, diags);
            }
            Stmt::Loop { body } => {
                let mut loop_lex = lexical_shadow.clone();
                check_cross_party_stmts(party, body, state, &mut loop_lex, diags);
            }
            _ => {}
        }
    }
}

fn check_party_pattern_reads(
    party: &str,
    pattern: &Pattern,
    span: Span,
    state: &mut CrossPartyState,
    lexical_shadow: &BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match pattern {
        Pattern::Place { root, steps } => {
            check_party_expr_reads(
                party,
                &Expr::Ident(root.clone()),
                span,
                state,
                lexical_shadow,
                diags,
            );
            for step in steps {
                if let PlaceStep::Index(index) = step {
                    check_party_expr_reads(
                        party,
                        &index.node,
                        index.span,
                        state,
                        lexical_shadow,
                        diags,
                    );
                }
            }
        }
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            for p in ps {
                check_party_pattern_reads(party, p, span, state, lexical_shadow, diags);
            }
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// 15. Termination `decreases` Measure Validation (DCL-22)
//     - E_LEAN_TERMINATION_UNPROVED
// ---------------------------------------------------------------------------


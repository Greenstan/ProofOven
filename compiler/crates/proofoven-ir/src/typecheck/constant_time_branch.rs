use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::{callee_base_name_of_call, collect_pattern_idents};

use super::constant_time_check::{check_ct_expr, check_ct_pattern, expr_uses_secret};
use super::constant_time_summary::{FnDeclRef, FnSecretSummary, SecretState, is_secret_type};

#[allow(clippy::too_many_arguments)]
pub(super) fn check_secret_branch_stmts(
    fn_name: &str,
    stmts: &[Spanned<Stmt>],
    state: &mut SecretState,
    fn_map: &BTreeMap<String, FnDeclRef<'_>>,
    summaries: &BTreeMap<String, FnSecretSummary>,
    checked_calls: &mut BTreeSet<(String, Vec<bool>)>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for item in stmts {
        match &item.node {
            Stmt::Assign { pattern, ty, value } => {
                check_ct_pattern(fn_name, pattern, state, fn_map, summaries, checked_calls, diags);
                check_ct_expr(
                    fn_name,
                    &value.node,
                    value.span,
                    state,
                    fn_map,
                    summaries,
                    checked_calls,
                    diags,
                );
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                let is_declassified = callee_base_name_of_call(&value.node) == Some("declassify")
                    && !ty.as_ref().is_some_and(is_secret_type);
                if is_declassified {
                    for b in &bound {
                        state.mark_public(b);
                    }
                } else if ty.as_ref().is_some_and(is_secret_type)
                    || expr_uses_secret(&value.node, state, summaries).is_some()
                {
                    for b in bound {
                        state.mark_secret(b);
                    }
                } else {
                    for b in &bound {
                        state.mark_public(b);
                    }
                }
            }
            Stmt::If { cond, then_branch, else_branch } => {
                if let Some(sec) = expr_uses_secret(&cond.node, state, summaries) {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_SECRET_BRANCH",
                            OvenVerdict::Raw,
                            cond.span,
                            format!(
                                "secret value '{sec}' used in branch condition inside [constant_time] fn '{fn_name}' without declassify"
                            ),
                        )
                        .with_cause(BurnCause::SecretEscape)
                        .with_repair("Replace the branch with a constant-time select/mux, or explicitly wrap the condition with declassify(...)."),
                    );
                }
                check_ct_expr(
                    fn_name,
                    &cond.node,
                    cond.span,
                    state,
                    fn_map,
                    summaries,
                    checked_calls,
                    diags,
                );
                let mut then_t = state.clone();
                check_secret_branch_stmts(
                    fn_name,
                    then_branch,
                    &mut then_t,
                    fn_map,
                    summaries,
                    checked_calls,
                    diags,
                );
                if let Some(eb) = else_branch {
                    let mut else_t = state.clone();
                    check_secret_branch_stmts(
                        fn_name,
                        eb,
                        &mut else_t,
                        fn_map,
                        summaries,
                        checked_calls,
                        diags,
                    );
                    state.union_from(then_t);
                    state.union_from(else_t);
                } else {
                    state.union_from(then_t);
                }
            }
            Stmt::While { cond, body, .. } => {
                if let Some(sec) = expr_uses_secret(&cond.node, state, summaries) {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_SECRET_BRANCH",
                            OvenVerdict::Raw,
                            cond.span,
                            format!(
                                "secret value '{sec}' used in while condition inside [constant_time] fn '{fn_name}' without declassify"
                            ),
                        )
                        .with_cause(BurnCause::SecretEscape)
                        .with_repair("Use a fixed public loop bound or explicitly wrap with declassify(...)."),
                    );
                }
                check_ct_expr(
                    fn_name,
                    &cond.node,
                    cond.span,
                    state,
                    fn_map,
                    summaries,
                    checked_calls,
                    diags,
                );
                check_secret_branch_stmts(
                    fn_name,
                    body,
                    state,
                    fn_map,
                    summaries,
                    checked_calls,
                    diags,
                );
            }
            Stmt::For { iter, body, .. } => {
                if let Some(sec) = expr_uses_secret(&iter.node, state, summaries) {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_SECRET_BRANCH",
                            OvenVerdict::Raw,
                            iter.span,
                            format!(
                                "secret value '{sec}' used in for-loop bound inside [constant_time] fn '{fn_name}' without declassify"
                            ),
                        )
                        .with_cause(BurnCause::SecretEscape)
                        .with_repair("Use a fixed public loop bound or explicitly wrap with declassify(...)."),
                    );
                }
                check_ct_expr(
                    fn_name,
                    &iter.node,
                    iter.span,
                    state,
                    fn_map,
                    summaries,
                    checked_calls,
                    diags,
                );
                check_secret_branch_stmts(
                    fn_name,
                    body,
                    state,
                    fn_map,
                    summaries,
                    checked_calls,
                    diags,
                );
            }
            Stmt::Loop { body } => {
                check_secret_branch_stmts(
                    fn_name,
                    body,
                    state,
                    fn_map,
                    summaries,
                    checked_calls,
                    diags,
                );
            }
            Stmt::Match { scrutinee, arms } => {
                if let Some(sec) = expr_uses_secret(&scrutinee.node, state, summaries) {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_SECRET_BRANCH",
                            OvenVerdict::Raw,
                            scrutinee.span,
                            format!(
                                "secret value '{sec}' used in match scrutinee inside [constant_time] fn '{fn_name}' without declassify"
                            ),
                        )
                        .with_cause(BurnCause::SecretEscape)
                        .with_repair("Avoid secret-dependent match arms or wrap with declassify(...)."),
                    );
                }
                check_ct_expr(
                    fn_name,
                    &scrutinee.node,
                    scrutinee.span,
                    state,
                    fn_map,
                    summaries,
                    checked_calls,
                    diags,
                );
                for (_, body) in arms {
                    let mut arm_state = state.clone();
                    check_secret_branch_stmts(
                        fn_name,
                        body,
                        &mut arm_state,
                        fn_map,
                        summaries,
                        checked_calls,
                        diags,
                    );
                    state.union_from(arm_state);
                }
            }
            Stmt::Return(Some(e))
            | Stmt::Output(e)
            | Stmt::Yield(e)
            | Stmt::Expr(e)
            | Stmt::Break(Some(e)) => {
                check_ct_expr(
                    fn_name,
                    &e.node,
                    e.span,
                    state,
                    fn_map,
                    summaries,
                    checked_calls,
                    diags,
                );
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                check_ct_expr(
                    fn_name,
                    &cond.node,
                    cond.span,
                    state,
                    fn_map,
                    summaries,
                    checked_calls,
                    diags,
                );
            }
            Stmt::Sample { dist, .. } => {
                check_ct_expr(
                    fn_name,
                    &dist.node,
                    dist.span,
                    state,
                    fn_map,
                    summaries,
                    checked_calls,
                    diags,
                );
            }
            Stmt::Recv { source, .. } => {
                check_ct_expr(
                    fn_name,
                    &source.node,
                    source.span,
                    state,
                    fn_map,
                    summaries,
                    checked_calls,
                    diags,
                );
            }
            Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
                check_ct_expr(
                    fn_name,
                    &msg.node,
                    msg.span,
                    state,
                    fn_map,
                    summaries,
                    checked_calls,
                    diags,
                );
            }
            Stmt::Print(xs) | Stmt::Log(xs) => {
                for x in xs {
                    check_ct_expr(
                        fn_name,
                        &x.node,
                        x.span,
                        state,
                        fn_map,
                        summaries,
                        checked_calls,
                        diags,
                    );
                }
            }
            _ => {}
        }
    }
}

// ---------------------------------------------------------------------------
// 4. Rigor-level admit checks
// ---------------------------------------------------------------------------


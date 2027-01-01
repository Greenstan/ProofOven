use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::callee_base_name;

use super::constant_time_branch::check_secret_branch_stmts;
use super::constant_time_summary::{FnDeclRef, FnSecretSummary, SecretState, is_lattice_vartime_method, is_secret_param};

pub(super) fn expr_uses_secret(
    expr: &Expr,
    state: &SecretState,
    summaries: &BTreeMap<String, FnSecretSummary>,
) -> Option<String> {
    match expr {
        Expr::Call { callee, args, .. } => {
            let cname = callee_base_name(&callee.node);
            if matches!(cname, Some("declassify")) {
                return None;
            }
            if matches!(cname, Some("Secret")) {
                return Some("Secret(...)".to_string());
            }
            if let Some(fn_name) = cname {
                if let Some(summary) = summaries.get(fn_name) {
                    if summary.always_returns_secret {
                        return Some(format!("{fn_name}(...)"));
                    }
                    for (idx, a) in args.iter().enumerate() {
                        if summary.propagates_params.contains(&idx) {
                            if let Some(s) = expr_uses_secret(&a.value.node, state, summaries) {
                                return Some(s);
                            }
                        }
                    }
                    return None;
                }
            }
            if let Expr::Field { base, .. } = &callee.node {
                if let Some(s) = expr_uses_secret(&base.node, state, summaries) {
                    return Some(s);
                }
            }
            for a in args {
                if let Some(s) = expr_uses_secret(&a.value.node, state, summaries) {
                    return Some(s);
                }
            }
            None
        }
        Expr::Ident(name) => {
            if state.is_ident_secret(name) {
                Some(name.clone())
            } else {
                None
            }
        }
        Expr::Unary { expr, .. }
        | Expr::Card(expr)
        | Expr::InlineSample(expr)
        | Expr::Prob(expr) => expr_uses_secret(&expr.node, state, summaries),
        Expr::Binary { lhs, rhs, .. } => expr_uses_secret(&lhs.node, state, summaries)
            .or_else(|| expr_uses_secret(&rhs.node, state, summaries)),
        Expr::Field { base, .. } => expr_uses_secret(&base.node, state, summaries),
        Expr::Index { base, index } => expr_uses_secret(&base.node, state, summaries)
            .or_else(|| expr_uses_secret(&index.node, state, summaries)),
        Expr::Slice { base, start, end } => expr_uses_secret(&base.node, state, summaries)
            .or_else(|| {
                start
                    .as_deref()
                    .and_then(|s| expr_uses_secret(&s.node, state, summaries))
            })
            .or_else(|| {
                end.as_deref()
                    .and_then(|e| expr_uses_secret(&e.node, state, summaries))
            }),
        Expr::Range { start, end, .. } => expr_uses_secret(&start.node, state, summaries)
            .or_else(|| expr_uses_secret(&end.node, state, summaries)),
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => xs
            .iter()
            .find_map(|x| expr_uses_secret(&x.node, state, summaries)),
        Expr::Map(pairs) => pairs.iter().find_map(|(k, v)| {
            expr_uses_secret(&k.node, state, summaries)
                .or_else(|| expr_uses_secret(&v.node, state, summaries))
        }),
        Expr::IfExpr { cond, then_expr, else_expr } => {
            expr_uses_secret(&cond.node, state, summaries)
                .or_else(|| expr_uses_secret(&then_expr.node, state, summaries))
                .or_else(|| expr_uses_secret(&else_expr.node, state, summaries))
        }
        Expr::ListComp { elem, iter, filter, .. } | Expr::SetComp { elem, iter, filter, .. } => {
            expr_uses_secret(&elem.node, state, summaries)
                .or_else(|| expr_uses_secret(&iter.node, state, summaries))
                .or_else(|| {
                    filter
                        .as_deref()
                        .and_then(|f| expr_uses_secret(&f.node, state, summaries))
                })
        }
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn check_ct_expr(
    fn_name: &str,
    expr: &Expr,
    span: Span,
    state: &SecretState,
    fn_map: &BTreeMap<String, FnDeclRef<'_>>,
    summaries: &BTreeMap<String, FnSecretSummary>,
    checked_calls: &mut BTreeSet<(String, Vec<bool>)>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match expr {
        Expr::IfExpr { cond, then_expr, else_expr } => {
            if let Some(sec) = expr_uses_secret(&cond.node, state, summaries) {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_SECRET_BRANCH",
                        OvenVerdict::Raw,
                        cond.span,
                        format!(
                            "secret value '{sec}' used in inline if-expression condition inside [constant_time] fn '{fn_name}' without declassify"
                        ),
                    )
                    .with_cause(BurnCause::SecretEscape)
                    .with_repair("Replace the conditional expression with a constant-time select/mux, or explicitly wrap the condition with declassify(...)."),
                );
            }
            check_ct_expr(fn_name, &cond.node, cond.span, state, fn_map, summaries, checked_calls, diags);
            check_ct_expr(fn_name, &then_expr.node, then_expr.span, state, fn_map, summaries, checked_calls, diags);
            check_ct_expr(fn_name, &else_expr.node, else_expr.span, state, fn_map, summaries, checked_calls, diags);
        }
        Expr::Index { base, index } => {
            if let Some(sec) = expr_uses_secret(&index.node, state, summaries) {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_SECRET_INDEX",
                        OvenVerdict::Raw,
                        index.span,
                        format!(
                            "secret value '{sec}' used as array/table index inside [constant_time] fn '{fn_name}' without declassify"
                        ),
                    )
                    .with_cause(BurnCause::SecretEscape)
                    .with_repair("Replace secret-indexed lookup with a constant-time linear scan using ct_select, or explicitly wrap the index with declassify(...)."),
                );
            }
            check_ct_expr(fn_name, &base.node, base.span, state, fn_map, summaries, checked_calls, diags);
            check_ct_expr(fn_name, &index.node, index.span, state, fn_map, summaries, checked_calls, diags);
        }
        Expr::Slice { base, start, end } => {
            if let Some(s) = start {
                if let Some(sec) = expr_uses_secret(&s.node, state, summaries) {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_SECRET_INDEX",
                            OvenVerdict::Raw,
                            s.span,
                            format!(
                                "secret value '{sec}' used as slice start index inside [constant_time] fn '{fn_name}' without declassify"
                            ),
                        )
                        .with_cause(BurnCause::SecretEscape)
                        .with_repair("Use public slice bounds or explicitly wrap the index with declassify(...)."),
                    );
                }
                check_ct_expr(fn_name, &s.node, s.span, state, fn_map, summaries, checked_calls, diags);
            }
            if let Some(e) = end {
                if let Some(sec) = expr_uses_secret(&e.node, state, summaries) {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_SECRET_INDEX",
                            OvenVerdict::Raw,
                            e.span,
                            format!(
                                "secret value '{sec}' used as slice end index inside [constant_time] fn '{fn_name}' without declassify"
                            ),
                        )
                        .with_cause(BurnCause::SecretEscape)
                        .with_repair("Use public slice bounds or explicitly wrap the index with declassify(...)."),
                    );
                }
                check_ct_expr(fn_name, &e.node, e.span, state, fn_map, summaries, checked_calls, diags);
            }
            check_ct_expr(fn_name, &base.node, base.span, state, fn_map, summaries, checked_calls, diags);
        }
        Expr::Binary { op, lhs, rhs } => {
            if matches!(op, BinOp::Div | BinOp::Mod) {
                if let Some(sec) = expr_uses_secret(&lhs.node, state, summaries)
                    .or_else(|| expr_uses_secret(&rhs.node, state, summaries))
                {
                    let op_sym = if *op == BinOp::Div { "/" } else { "%" };
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_SECRET_VARTIME_OP",
                            OvenVerdict::Raw,
                            span,
                            format!(
                                "secret value '{sec}' used in variable-time operator '{op_sym}' inside [constant_time] fn '{fn_name}' without declassify"
                            ),
                        )
                        .with_cause(BurnCause::SecretEscape)
                        .with_repair("Replace hardware '/' or '%' on secret operands with Barrett/Montgomery reduction or constant-time shifts, or explicitly wrap with declassify(...)."),
                    );
                }
            }
            check_ct_expr(fn_name, &lhs.node, lhs.span, state, fn_map, summaries, checked_calls, diags);
            check_ct_expr(fn_name, &rhs.node, rhs.span, state, fn_map, summaries, checked_calls, diags);
        }
        Expr::Call { callee, using, args } => {
            // Variable-time lattice reduction / SVP / CVP / HNF operations on secret-tainted
            // receivers or arguments are forbidden inside @constant_time functions.
            let lattice_op: Option<(String, Option<String>)> = match &callee.node {
                Expr::Field { base, field } if is_lattice_vartime_method(field) => {
                    let sec = expr_uses_secret(&base.node, state, summaries)
                        .or_else(|| {
                            args.iter()
                                .find_map(|a| expr_uses_secret(&a.value.node, state, summaries))
                        })
                        .or_else(|| {
                            using
                                .iter()
                                .find_map(|(_, u)| expr_uses_secret(&u.node, state, summaries))
                        });
                    let op_label = match &base.node {
                        Expr::Ident(owner) if owner == "Lattice" => format!("Lattice.{field}()"),
                        _ => format!(".{field}()"),
                    };
                    Some((op_label, sec))
                }
                Expr::Ident(name) if is_lattice_vartime_method(name) => {
                    let sec = args
                        .iter()
                        .find_map(|a| expr_uses_secret(&a.value.node, state, summaries))
                        .or_else(|| {
                            using
                                .iter()
                                .find_map(|(_, u)| expr_uses_secret(&u.node, state, summaries))
                        });
                    Some((format!("{name}()"), sec))
                }
                _ => None,
            };
            if let Some((op_label, Some(sec))) = lattice_op {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_SECRET_VARTIME_OP",
                        OvenVerdict::Raw,
                        span,
                        format!(
                            "secret value '{sec}' used in variable-time lattice operation '{op_label}' inside [constant_time] fn '{fn_name}' without declassify"
                        ),
                    )
                    .with_cause(BurnCause::SecretEscape)
                    .with_repair("Lattice reduction (LLL/BKZ/HNF) and exact SVP/CVP enumeration are inherently data-dependent variable-time operations whose iteration counts and branch decisions leak secret basis or target geometry. Run lattice reduction only on public data, move it outside @constant_time, or explicitly wrap the operand with declassify(...)."),
                );
            }

            check_ct_expr(fn_name, &callee.node, callee.span, state, fn_map, summaries, checked_calls, diags);
            for (_, u) in using {
                check_ct_expr(fn_name, &u.node, u.span, state, fn_map, summaries, checked_calls, diags);
            }
            for a in args {
                check_ct_expr(fn_name, &a.value.node, a.value.span, state, fn_map, summaries, checked_calls, diags);
            }
            // Interprocedural propagation: if a @constant_time fn invokes a helper with secret args,
            // verify the helper body under those tainted parameters as well.
            if let Some(callee_name) = callee_base_name(&callee.node) {
                if callee_name != "declassify" {
                    if let Some(callee_fn) = fn_map.get(callee_name) {
                        let arg_taints: Vec<bool> = callee_fn
                            .params
                            .iter()
                            .enumerate()
                            .map(|(i, p)| {
                                is_secret_param(p)
                                    || args.get(i).is_some_and(|a| {
                                        expr_uses_secret(&a.value.node, state, summaries).is_some()
                                    })
                            })
                            .collect();
                        if arg_taints.iter().any(|&t| t)
                            && checked_calls.insert((callee_name.to_string(), arg_taints.clone()))
                        {
                            let mut callee_state = SecretState::default();
                            for (p, &is_t) in callee_fn.params.iter().zip(arg_taints.iter()) {
                                if is_t {
                                    callee_state.mark_secret(p.name.clone());
                                }
                            }
                            check_secret_branch_stmts(
                                callee_name,
                                callee_fn.body,
                                &mut callee_state,
                                fn_map,
                                summaries,
                                checked_calls,
                                diags,
                            );
                        }
                    }
                }
            }
        }
        Expr::Unary { expr, .. }
        | Expr::Card(expr)
        | Expr::InlineSample(expr)
        | Expr::Prob(expr) => {
            check_ct_expr(fn_name, &expr.node, expr.span, state, fn_map, summaries, checked_calls, diags);
        }
        Expr::Field { base, .. } => {
            check_ct_expr(fn_name, &base.node, base.span, state, fn_map, summaries, checked_calls, diags);
        }
        Expr::Range { start, end, .. } => {
            check_ct_expr(fn_name, &start.node, start.span, state, fn_map, summaries, checked_calls, diags);
            check_ct_expr(fn_name, &end.node, end.span, state, fn_map, summaries, checked_calls, diags);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                check_ct_expr(fn_name, &x.node, x.span, state, fn_map, summaries, checked_calls, diags);
            }
        }
        Expr::Map(pairs) => {
            for (k, v) in pairs {
                check_ct_expr(fn_name, &k.node, k.span, state, fn_map, summaries, checked_calls, diags);
                check_ct_expr(fn_name, &v.node, v.span, state, fn_map, summaries, checked_calls, diags);
            }
        }
        Expr::ListComp { elem, iter, filter, .. } | Expr::SetComp { elem, iter, filter, .. } => {
            check_ct_expr(fn_name, &iter.node, iter.span, state, fn_map, summaries, checked_calls, diags);
            if let Some(f) = filter {
                if let Some(sec) = expr_uses_secret(&f.node, state, summaries) {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_SECRET_BRANCH",
                            OvenVerdict::Raw,
                            f.span,
                            format!(
                                "secret value '{sec}' used in comprehension filter inside [constant_time] fn '{fn_name}' without declassify"
                            ),
                        )
                        .with_cause(BurnCause::SecretEscape)
                        .with_repair("Avoid secret-dependent comprehension filters or wrap with declassify(...)."),
                    );
                }
                check_ct_expr(fn_name, &f.node, f.span, state, fn_map, summaries, checked_calls, diags);
            }
            check_ct_expr(fn_name, &elem.node, elem.span, state, fn_map, summaries, checked_calls, diags);
        }
        Expr::Lambda { params, body } => {
            let mut lam_state = state.clone();
            for p in params {
                if is_secret_param(p) {
                    lam_state.mark_secret(p.name.clone());
                }
            }
            match body {
                LambdaBody::Expr(e) => {
                    check_ct_expr(fn_name, &e.node, e.span, &lam_state, fn_map, summaries, checked_calls, diags);
                }
                LambdaBody::Block(stmts) => {
                    check_secret_branch_stmts(
                        fn_name,
                        stmts,
                        &mut lam_state,
                        fn_map,
                        summaries,
                        checked_calls,
                        diags,
                    );
                }
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn check_ct_pattern(
    fn_name: &str,
    pattern: &Pattern,
    state: &SecretState,
    fn_map: &BTreeMap<String, FnDeclRef<'_>>,
    summaries: &BTreeMap<String, FnSecretSummary>,
    checked_calls: &mut BTreeSet<(String, Vec<bool>)>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match pattern {
        Pattern::Index { index, .. } => {
            if let Some(sec) = expr_uses_secret(&index.node, state, summaries) {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_SECRET_INDEX",
                        OvenVerdict::Raw,
                        index.span,
                        format!(
                            "secret value '{sec}' used as array/table write index inside [constant_time] fn '{fn_name}' without declassify"
                        ),
                    )
                    .with_cause(BurnCause::SecretEscape)
                    .with_repair("Replace secret-indexed write with a constant-time linear update using ct_select, or explicitly wrap the index with declassify(...)."),
                );
            }
            check_ct_expr(fn_name, &index.node, index.span, state, fn_map, summaries, checked_calls, diags);
        }
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            for p in ps {
                check_ct_pattern(fn_name, p, state, fn_map, summaries, checked_calls, diags);
            }
        }
        _ => {}
    }
}

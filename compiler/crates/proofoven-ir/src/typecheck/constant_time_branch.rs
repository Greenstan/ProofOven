use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::collect_pattern_idents;

use super::constant_time_check::{check_ct_expr, check_ct_pattern};
use super::constant_time_summary::{
    FnDeclRef, FnSecretSummary, SecretState, expr_callable_key, is_secret_ident, is_secret_param,
    is_secret_type, is_trusted_declassify_call, is_trusted_declassify_value,
    resolve_call_arg_param_indices, resolve_qualified_key, stmts_return_secret,
};

pub(super) fn expr_uses_secret<'a>(
    expr: &'a Expr,
    caller_scope: &[String],
    state: &SecretState<'a>,
    summaries: &BTreeMap<String, FnSecretSummary>,
) -> Option<String> {
    expr_uses_secret_depth(expr, caller_scope, state, summaries, 0)
}

fn lambda_returns_secret<'a>(
    label: &str,
    params: &'a [Param],
    body: &'a LambdaBody,
    args: &'a [CallArg],
    caller_scope: &[String],
    state: &SecretState<'a>,
    summaries: &BTreeMap<String, FnSecretSummary>,
    depth: usize,
) -> Option<String> {
    let param_names: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
    let arg_map = resolve_call_arg_param_indices(args, &param_names);
    let mut lam_state = state.clone();
    for p in params {
        if is_secret_param(p) {
            lam_state.mark_secret(p.name.clone());
        } else {
            lam_state.mark_public(&p.name);
        }
    }
    for (arg, opt_idx) in args.iter().zip(arg_map.into_iter()) {
        if expr_uses_secret_depth(&arg.value.node, caller_scope, state, summaries, depth + 1)
            .is_some()
        {
            if let Some(p) = opt_idx.and_then(|i| params.get(i)) {
                lam_state.mark_secret(p.name.clone());
            }
        }
    }
    match body {
        LambdaBody::Expr(e) => {
            expr_uses_secret_depth(&e.node, caller_scope, &lam_state, summaries, depth + 1)
        }
        LambdaBody::Block(bs) => stmts_return_secret(bs, caller_scope, &mut lam_state, summaries)
            .then(|| format!("{label}(...)")),
    }
}

fn expr_uses_secret_depth<'a>(
    expr: &'a Expr,
    caller_scope: &[String],
    state: &SecretState<'a>,
    summaries: &BTreeMap<String, FnSecretSummary>,
    depth: usize,
) -> Option<String> {
    if depth >= 6 {
        return Some("<depth-limit>".to_string());
    }
    match expr {
        Expr::Call { callee, args, .. } => {
            if is_trusted_declassify_call(&callee.node, caller_scope, summaries, state) {
                return None;
            }
            if matches!(&callee.node, Expr::Ident(n) if n == "Secret") {
                return Some("Secret(...)".to_string());
            }
            if let Expr::Lambda { params, body } = &callee.node {
                return lambda_returns_secret(
                    "<lambda>", params, body, args, caller_scope, state, summaries, depth,
                );
            }
            let callee_key_opt = expr_callable_key(&callee.node);
            if let Some(key_path) = callee_key_opt.as_deref() {
                if let Some(lams) = state.local_lambdas.get(key_path) {
                    if let Some(hit) = lams.iter().find_map(|(params, body)| {
                        lambda_returns_secret(
                            key_path, params, body, args, caller_scope, state, summaries, depth,
                        )
                    }) {
                        return Some(hit);
                    }
                    if !state.fn_aliases.contains_key(key_path) {
                        return None;
                    }
                }
            }
            let summary_keys: Vec<String> = if let Some(aliases) = callee_key_opt
                .as_deref()
                .and_then(|k| state.fn_aliases.get(k))
            {
                aliases.clone()
            } else if let Some(key) = resolve_qualified_key(&callee.node, caller_scope, summaries) {
                vec![key]
            } else {
                Vec::new()
            };
            if !summary_keys.is_empty() {
                for key in summary_keys {
                    if let Some(summary) = summaries.get(&key) {
                        if summary.always_returns_secret {
                            return Some(format!("{key}(...)"));
                        }
                        let arg_map = resolve_call_arg_param_indices(args, &summary.param_names);
                        for (arg, opt_idx) in args.iter().zip(arg_map.into_iter()) {
                            let propagates = match opt_idx {
                                Some(idx) => summary.propagates_params.contains(&idx),
                                None => !summary.propagates_params.is_empty(),
                            };
                            if propagates {
                                if let Some(s) = expr_uses_secret_depth(
                                    &arg.value.node, caller_scope, state, summaries, depth + 1,
                                ) {
                                    return Some(s);
                                }
                            }
                        }
                    }
                }
                return None;
            }
            if let Expr::Field { base, .. } = &callee.node {
                if let Some(s) = expr_uses_secret_depth(&base.node, caller_scope, state, summaries, depth + 1) {
                    return Some(s);
                }
            }
            args.iter().find_map(|a| {
                expr_uses_secret_depth(&a.value.node, caller_scope, state, summaries, depth + 1)
            })
        }
        Expr::Ident(name) => state.is_ident_secret(name).then(|| name.clone()),
        Expr::Unary { expr, .. } | Expr::Card(expr) | Expr::InlineSample(expr) | Expr::Prob(expr) => {
            expr_uses_secret_depth(&expr.node, caller_scope, state, summaries, depth + 1)
        }
        Expr::Binary { lhs, rhs, .. } => {
            expr_uses_secret_depth(&lhs.node, caller_scope, state, summaries, depth + 1)
                .or_else(|| expr_uses_secret_depth(&rhs.node, caller_scope, state, summaries, depth + 1))
        }
        Expr::Field { base, .. } => expr_uses_secret_depth(&base.node, caller_scope, state, summaries, depth + 1),
        Expr::Index { base, index } => {
            expr_uses_secret_depth(&base.node, caller_scope, state, summaries, depth + 1)
                .or_else(|| expr_uses_secret_depth(&index.node, caller_scope, state, summaries, depth + 1))
        }
        Expr::Slice { base, start, end, .. } => {
            expr_uses_secret_depth(&base.node, caller_scope, state, summaries, depth + 1)
                .or_else(|| start.as_deref().and_then(|s| expr_uses_secret_depth(&s.node, caller_scope, state, summaries, depth + 1)))
                .or_else(|| end.as_deref().and_then(|e| expr_uses_secret_depth(&e.node, caller_scope, state, summaries, depth + 1)))
        }
        Expr::Range { start, end, .. } => {
            expr_uses_secret_depth(&start.node, caller_scope, state, summaries, depth + 1)
                .or_else(|| expr_uses_secret_depth(&end.node, caller_scope, state, summaries, depth + 1))
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => xs
            .iter()
            .find_map(|x| expr_uses_secret_depth(&x.node, caller_scope, state, summaries, depth + 1)),
        Expr::Map(pairs) => pairs.iter().find_map(|(k, v)| {
            expr_uses_secret_depth(&k.node, caller_scope, state, summaries, depth + 1)
                .or_else(|| expr_uses_secret_depth(&v.node, caller_scope, state, summaries, depth + 1))
        }),
        Expr::IfExpr { cond, then_expr, else_expr } => {
            expr_uses_secret_depth(&cond.node, caller_scope, state, summaries, depth + 1)
                .or_else(|| expr_uses_secret_depth(&then_expr.node, caller_scope, state, summaries, depth + 1))
                .or_else(|| expr_uses_secret_depth(&else_expr.node, caller_scope, state, summaries, depth + 1))
        }
        Expr::ListComp { elem, iter, filter, .. } | Expr::SetComp { elem, iter, filter, .. } => {
            expr_uses_secret_depth(&elem.node, caller_scope, state, summaries, depth + 1)
                .or_else(|| expr_uses_secret_depth(&iter.node, caller_scope, state, summaries, depth + 1))
                .or_else(|| filter.as_deref().and_then(|f| expr_uses_secret_depth(&f.node, caller_scope, state, summaries, depth + 1)))
        }
        Expr::Realizes { proto, func } => {
            expr_uses_secret_depth(&proto.node, caller_scope, state, summaries, depth + 1)
                .or_else(|| expr_uses_secret_depth(&func.node, caller_scope, state, summaries, depth + 1))
        }
        Expr::Indiff { construction, ideal, simulator } => {
            expr_uses_secret_depth(&construction.node, caller_scope, state, summaries, depth + 1)
                .or_else(|| expr_uses_secret_depth(&ideal.node, caller_scope, state, summaries, depth + 1))
                .or_else(|| simulator.as_deref().and_then(|s| expr_uses_secret_depth(&s.node, caller_scope, state, summaries, depth + 1)))
        }
        Expr::Lambda { .. }
        | Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_) => None,
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn check_secret_pow_call<'a>(
    fn_name: &str,
    caller_scope: &[String],
    callee: &'a Expr,
    args: &'a [CallArg],
    span: Span,
    state: &SecretState<'a>,
    summaries: &BTreeMap<String, FnSecretSummary>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let (op_name, is_method_on_value) = match callee {
        Expr::Ident(n) if matches!(n.as_str(), "mod_pow" | "modpow" | "pow") => (n.as_str(), false),
        Expr::Field { base, field } if matches!(field.as_str(), "mod_pow" | "modpow" | "pow") => {
            let is_ns = matches!(
                &base.node,
                Expr::Ident(owner)
                    if matches!(owner.as_str(), "Math" | "BigInt" | "Int" | "Field" | "Mod" | "Crypto" | "std")
            );
            (field.as_str(), !is_ns)
        }
        _ => return,
    };
    let secret_arg = args.iter().enumerate().find_map(|(i, a)| {
        let sensitive = match a.name.as_deref() {
            Some("exp" | "exponent" | "e" | "mod" | "modulus" | "m" | "n") => true,
            Some(_) => false,
            None => is_method_on_value || i >= 1,
        };
        sensitive
            .then(|| expr_uses_secret(&a.value.node, caller_scope, state, summaries))
            .flatten()
    });
    if let Some(sec) = secret_arg {
        diags.push(
            DiagnosticEnvelope::error(
                "E_TYPE_SECRET_VARTIME_OP",
                OvenVerdict::Raw,
                span,
                format!(
                    "secret value '{sec}' used in variable-time exponentiation '{op_name}(...)' inside [constant_time] fn '{fn_name}' without declassify"
                ),
            )
            .with_cause(BurnCause::SecretEscape)
            .with_repair("Replace variable-time pow/mod_pow on secret exponents or moduli with a fixed-window constant-time ladder, or explicitly wrap with declassify(...)."),
        );
    }
}

fn emit_secret_branch(fn_name: &str, span: Span, sec: &str, ctx_desc: &str, repair: &str, diags: &mut Vec<DiagnosticEnvelope>) {
    diags.push(
        DiagnosticEnvelope::error(
            "E_TYPE_SECRET_BRANCH",
            OvenVerdict::Raw,
            span,
            format!("secret value '{sec}' used in {ctx_desc} inside [constant_time] fn '{fn_name}' without declassify"),
        )
        .with_cause(BurnCause::SecretEscape)
        .with_repair(repair),
    );
}

#[allow(clippy::too_many_arguments)]
pub(super) fn check_secret_branch_stmts<'a>(
    fn_name: &str,
    caller_scope: &[String],
    stmts: &'a [Spanned<Stmt>],
    state: &mut SecretState<'a>,
    fn_map: &BTreeMap<String, FnDeclRef<'a>>,
    summaries: &BTreeMap<String, FnSecretSummary>,
    checked_calls: &mut BTreeSet<(String, Vec<bool>)>,
    checked_lambdas: &mut BTreeSet<(usize, Vec<bool>)>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for item in stmts {
        match &item.node {
            Stmt::Assign { pattern, ty, value } => {
                check_ct_pattern(fn_name, caller_scope, pattern, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
                check_ct_expr(fn_name, caller_scope, &value.node, value.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                let is_declassified =
                    is_trusted_declassify_value(&value.node, caller_scope, summaries, state)
                        && !ty.as_ref().is_some_and(is_secret_type);
                if is_declassified {
                    for b in &bound { state.mark_public(b); }
                } else if ty.as_ref().is_some_and(is_secret_type)
                    || expr_uses_secret(&value.node, caller_scope, state, summaries).is_some()
                {
                    for b in &bound { state.mark_secret(b.clone()); }
                } else {
                    for b in &bound { state.mark_public(b); }
                }
                state.record_callable_pattern_binding(pattern, &value.node, caller_scope, summaries);
            }
            Stmt::If { cond, then_branch, else_branch } => {
                if let Some(sec) = expr_uses_secret(&cond.node, caller_scope, state, summaries) {
                    emit_secret_branch(fn_name, cond.span, &sec, "branch condition", "Replace the branch with a constant-time select/mux, or explicitly wrap the condition with declassify(...).", diags);
                }
                check_ct_expr(fn_name, caller_scope, &cond.node, cond.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
                let mut then_t = state.clone();
                check_secret_branch_stmts(fn_name, caller_scope, then_branch, &mut then_t, fn_map, summaries, checked_calls, checked_lambdas, diags);
                if let Some(eb) = else_branch {
                    let mut else_t = state.clone();
                    check_secret_branch_stmts(fn_name, caller_scope, eb, &mut else_t, fn_map, summaries, checked_calls, checked_lambdas, diags);
                    state.union_from(then_t);
                    state.union_from(else_t);
                } else {
                    state.union_from(then_t);
                }
            }
            Stmt::While { cond, expected_iters, body } => {
                if let Some(sec) = expr_uses_secret(&cond.node, caller_scope, state, summaries) {
                    emit_secret_branch(fn_name, cond.span, &sec, "while condition", "Use a fixed public loop bound or explicitly wrap with declassify(...).", diags);
                }
                check_ct_expr(fn_name, caller_scope, &cond.node, cond.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
                if let Some(ei) = expected_iters {
                    check_ct_expr(fn_name, caller_scope, &ei.node, ei.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
                }
                check_secret_branch_stmts(fn_name, caller_scope, body, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
            }
            Stmt::For { iter, body, .. } => {
                if let Some(sec) = expr_uses_secret(&iter.node, caller_scope, state, summaries) {
                    emit_secret_branch(fn_name, iter.span, &sec, "for-loop bound", "Use a fixed public loop bound or explicitly wrap with declassify(...).", diags);
                }
                check_ct_expr(fn_name, caller_scope, &iter.node, iter.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
                check_secret_branch_stmts(fn_name, caller_scope, body, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
            }
            Stmt::Loop { body } => {
                check_secret_branch_stmts(fn_name, caller_scope, body, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
            }
            Stmt::Match { scrutinee, arms } => {
                if let Some(sec) = expr_uses_secret(&scrutinee.node, caller_scope, state, summaries) {
                    emit_secret_branch(fn_name, scrutinee.span, &sec, "match scrutinee", "Avoid secret-dependent match arms or wrap with declassify(...).", diags);
                }
                check_ct_expr(fn_name, caller_scope, &scrutinee.node, scrutinee.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
                for (_, body) in arms {
                    let mut arm_state = state.clone();
                    check_secret_branch_stmts(fn_name, caller_scope, body, &mut arm_state, fn_map, summaries, checked_calls, checked_lambdas, diags);
                    state.union_from(arm_state);
                }
            }
            Stmt::Verify { cond, .. } => {
                if let Some(sec) = expr_uses_secret(&cond.node, caller_scope, state, summaries) {
                    emit_secret_branch(fn_name, cond.span, &sec, "verify condition", "Avoid secret-dependent early abort/verify conditions or explicitly wrap with declassify(...).", diags);
                }
                check_ct_expr(fn_name, caller_scope, &cond.node, cond.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
            }
            Stmt::Assert { cond, .. } => {
                if let Some(sec) = expr_uses_secret(&cond.node, caller_scope, state, summaries) {
                    emit_secret_branch(fn_name, cond.span, &sec, "assert condition", "Avoid secret-dependent assert/abort conditions or explicitly wrap with declassify(...).", diags);
                }
                check_ct_expr(fn_name, caller_scope, &cond.node, cond.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
            }
            Stmt::Recv { pattern, ty, source, .. } => {
                check_ct_pattern(fn_name, caller_scope, pattern, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
                check_ct_expr(fn_name, caller_scope, &source.node, source.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                let src_secret = ty.as_ref().is_some_and(is_secret_type)
                    || expr_uses_secret(&source.node, caller_scope, state, summaries).is_some();
                for b in bound {
                    state.clear_callable_prefix(&b);
                    if src_secret { state.mark_secret(b); } else if !is_secret_ident(&b) { state.mark_public(&b); }
                }
            }
            Stmt::Sample { pattern, ty, dist } => {
                check_ct_pattern(fn_name, caller_scope, pattern, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
                check_ct_expr(fn_name, caller_scope, &dist.node, dist.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                let src_secret = ty.as_ref().is_some_and(is_secret_type)
                    || expr_uses_secret(&dist.node, caller_scope, state, summaries).is_some();
                for b in bound {
                    state.clear_callable_prefix(&b);
                    if src_secret { state.mark_secret(b); }
                }
            }
            Stmt::Return(Some(e)) | Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) | Stmt::Break(Some(e)) => {
                check_ct_expr(fn_name, caller_scope, &e.node, e.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
            }
            Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
                check_ct_expr(fn_name, caller_scope, &msg.node, msg.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
            }
            Stmt::Print(xs) | Stmt::Log(xs) => {
                for x in xs { check_ct_expr(fn_name, caller_scope, &x.node, x.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags); }
            }
            Stmt::Leak(args) | Stmt::Plot { args } => {
                for a in args { check_ct_expr(fn_name, caller_scope, &a.value.node, a.value.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags); }
            }
            Stmt::StepRound { round } => check_ct_expr(fn_name, caller_scope, &round.node, round.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags),
            Stmt::Time { expr, iters, .. } => {
                check_ct_expr(fn_name, caller_scope, &expr.node, expr.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
                if let Some(it) = iters { check_ct_expr(fn_name, caller_scope, &it.node, it.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags); }
            }
            Stmt::BigO { target, vary } => {
                check_ct_expr(fn_name, caller_scope, &target.node, target.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
                for (_, v) in vary { check_ct_expr(fn_name, caller_scope, &v.node, v.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags); }
            }
            Stmt::Return(None) | Stmt::Break(None) | Stmt::Continue | Stmt::Abort(_) => {}
        }
    }
}

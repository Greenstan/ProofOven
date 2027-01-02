use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};

use super::constant_time_branch::{check_secret_branch_stmts, check_secret_pow_call, expr_uses_secret};
use super::constant_time_summary::{
    FnDeclRef, FnSecretSummary, SecretState, expr_callable_key, is_lattice_vartime_method,
    is_secret_param, is_trusted_declassify_call, resolve_call_arg_param_indices,
    resolve_qualified_key,
};

#[allow(clippy::too_many_arguments)]
fn check_lambda_call<'a>(
    fn_name: &str,
    caller_scope: &[String],
    params: &'a [Param],
    body: &'a LambdaBody,
    args: &'a [CallArg],
    state: &SecretState<'a>,
    fn_map: &BTreeMap<String, FnDeclRef<'a>>,
    summaries: &BTreeMap<String, FnSecretSummary>,
    checked_calls: &mut BTreeSet<(String, Vec<bool>)>,
    checked_lambdas: &mut BTreeSet<(usize, Vec<bool>)>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let param_names: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
    let arg_map = resolve_call_arg_param_indices(args, &param_names);
    let mut arg_taints: Vec<bool> = params.iter().map(is_secret_param).collect();
    for (arg, opt_idx) in args.iter().zip(arg_map.into_iter()) {
        if expr_uses_secret(&arg.value.node, caller_scope, state, summaries).is_some() {
            if let Some(slot) = opt_idx.and_then(|i| arg_taints.get_mut(i)) {
                *slot = true;
            }
        }
    }
    let body_ptr = body as *const LambdaBody as usize;
    if arg_taints.iter().any(|&t| t) && checked_lambdas.insert((body_ptr, arg_taints.clone())) {
        let mut lam_state = state.clone();
        for (p, &is_t) in params.iter().zip(arg_taints.iter()) {
            if is_t {
                lam_state.mark_secret(p.name.clone());
            } else {
                lam_state.mark_public(&p.name);
            }
        }
        match body {
            LambdaBody::Expr(e) => {
                check_ct_expr(fn_name, caller_scope, &e.node, e.span, &lam_state, fn_map, summaries, checked_calls, checked_lambdas, diags);
            }
            LambdaBody::Block(bs) => {
                check_secret_branch_stmts(fn_name, caller_scope, bs, &mut lam_state, fn_map, summaries, checked_calls, checked_lambdas, diags);
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn check_ct_expr<'a>(
    fn_name: &str,
    caller_scope: &[String],
    expr: &'a Expr,
    span: Span,
    state: &SecretState<'a>,
    fn_map: &BTreeMap<String, FnDeclRef<'a>>,
    summaries: &BTreeMap<String, FnSecretSummary>,
    checked_calls: &mut BTreeSet<(String, Vec<bool>)>,
    checked_lambdas: &mut BTreeSet<(usize, Vec<bool>)>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match expr {
        Expr::IfExpr { cond, then_expr, else_expr } => {
            if let Some(sec) = expr_uses_secret(&cond.node, caller_scope, state, summaries) {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_SECRET_BRANCH",
                        OvenVerdict::Raw,
                        cond.span,
                        format!("secret value '{sec}' used in inline if-expression condition inside [constant_time] fn '{fn_name}' without declassify"),
                    )
                    .with_cause(BurnCause::SecretEscape)
                    .with_repair("Replace the conditional expression with a constant-time select/mux, or explicitly wrap the condition with declassify(...)."),
                );
            }
            check_ct_expr(fn_name, caller_scope, &cond.node, cond.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
            check_ct_expr(fn_name, caller_scope, &then_expr.node, then_expr.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
            check_ct_expr(fn_name, caller_scope, &else_expr.node, else_expr.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
        }
        Expr::Index { base, index } => {
            if let Some(sec) = expr_uses_secret(&index.node, caller_scope, state, summaries) {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_SECRET_INDEX",
                        OvenVerdict::Raw,
                        index.span,
                        format!("secret value '{sec}' used as array/table index inside [constant_time] fn '{fn_name}' without declassify"),
                    )
                    .with_cause(BurnCause::SecretEscape)
                    .with_repair("Replace secret-indexed lookup with a constant-time linear scan using ct_select, or explicitly wrap the index with declassify(...)."),
                );
            }
            check_ct_expr(fn_name, caller_scope, &base.node, base.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
            check_ct_expr(fn_name, caller_scope, &index.node, index.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
        }
        Expr::Slice { base, start, end, .. } => {
            if let Some(s) = start {
                if let Some(sec) = expr_uses_secret(&s.node, caller_scope, state, summaries) {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_SECRET_INDEX",
                            OvenVerdict::Raw,
                            s.span,
                            format!("secret value '{sec}' used as slice start index inside [constant_time] fn '{fn_name}' without declassify"),
                        )
                        .with_cause(BurnCause::SecretEscape)
                        .with_repair("Use public slice bounds or explicitly wrap the index with declassify(...)."),
                    );
                }
                check_ct_expr(fn_name, caller_scope, &s.node, s.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
            }
            if let Some(e) = end {
                if let Some(sec) = expr_uses_secret(&e.node, caller_scope, state, summaries) {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_SECRET_INDEX",
                            OvenVerdict::Raw,
                            e.span,
                            format!("secret value '{sec}' used as slice end index inside [constant_time] fn '{fn_name}' without declassify"),
                        )
                        .with_cause(BurnCause::SecretEscape)
                        .with_repair("Use public slice bounds or explicitly wrap the index with declassify(...)."),
                    );
                }
                check_ct_expr(fn_name, caller_scope, &e.node, e.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
            }
            check_ct_expr(fn_name, caller_scope, &base.node, base.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
        }
        Expr::Binary { op, lhs, rhs } => {
            if matches!(op, BinOp::Div | BinOp::Mod) {
                if let Some(sec) = expr_uses_secret(&lhs.node, caller_scope, state, summaries)
                    .or_else(|| expr_uses_secret(&rhs.node, caller_scope, state, summaries))
                {
                    let op_sym = if *op == BinOp::Div { "/" } else { "%" };
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_SECRET_VARTIME_OP",
                            OvenVerdict::Raw,
                            span,
                            format!("secret value '{sec}' used in variable-time operator '{op_sym}' inside [constant_time] fn '{fn_name}' without declassify"),
                        )
                        .with_cause(BurnCause::SecretEscape)
                        .with_repair("Replace hardware '/' or '%' on secret operands with Barrett/Montgomery reduction or constant-time shifts, or explicitly wrap with declassify(...)."),
                    );
                }
            } else if *op == BinOp::Pow {
                if let Some(sec) = expr_uses_secret(&rhs.node, caller_scope, state, summaries) {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_SECRET_VARTIME_OP",
                            OvenVerdict::Raw,
                            span,
                            format!("secret value '{sec}' used as exponent in variable-time operator '^' inside [constant_time] fn '{fn_name}' without declassify"),
                        )
                        .with_cause(BurnCause::SecretEscape)
                        .with_repair("Replace variable-time exponentiation on a secret exponent with a constant-time ladder, or explicitly wrap with declassify(...)."),
                    );
                }
            }
            check_ct_expr(fn_name, caller_scope, &lhs.node, lhs.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
            check_ct_expr(fn_name, caller_scope, &rhs.node, rhs.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
        }
        Expr::Call { callee, using, args } => {
            let lattice_op: Option<(String, Option<String>)> = match &callee.node {
                Expr::Field { base, field } if is_lattice_vartime_method(field) => {
                    let sec = expr_uses_secret(&base.node, caller_scope, state, summaries)
                        .or_else(|| args.iter().find_map(|a| expr_uses_secret(&a.value.node, caller_scope, state, summaries)))
                        .or_else(|| using.iter().find_map(|(_, u)| expr_uses_secret(&u.node, caller_scope, state, summaries)));
                    let op_label = match &base.node {
                        Expr::Ident(owner) if owner == "Lattice" => format!("Lattice.{field}()"),
                        _ => format!(".{field}()"),
                    };
                    Some((op_label, sec))
                }
                Expr::Ident(name) if is_lattice_vartime_method(name) => {
                    let sec = args
                        .iter()
                        .find_map(|a| expr_uses_secret(&a.value.node, caller_scope, state, summaries))
                        .or_else(|| using.iter().find_map(|(_, u)| expr_uses_secret(&u.node, caller_scope, state, summaries)));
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
                        format!("secret value '{sec}' used in variable-time lattice operation '{op_label}' inside [constant_time] fn '{fn_name}' without declassify"),
                    )
                    .with_cause(BurnCause::SecretEscape)
                    .with_repair("Lattice reduction (LLL/BKZ/HNF) and exact SVP/CVP enumeration are inherently data-dependent variable-time operations whose iteration counts and branch decisions leak secret basis or target geometry. Run lattice reduction only on public data, move it outside @constant_time, or explicitly wrap the operand with declassify(...)."),
                );
            }
            check_secret_pow_call(fn_name, caller_scope, &callee.node, args, span, state, summaries, diags);
            check_ct_expr(fn_name, caller_scope, &callee.node, callee.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
            for (_, u) in using {
                check_ct_expr(fn_name, caller_scope, &u.node, u.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
            }
            for a in args {
                check_ct_expr(fn_name, caller_scope, &a.value.node, a.value.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
            }
            if is_trusted_declassify_call(&callee.node, caller_scope, fn_map, state) {
                return;
            }
            if let Expr::Lambda { params, body } = &callee.node {
                check_lambda_call(fn_name, caller_scope, params, body, args, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
                return;
            }
            let callee_key_opt = expr_callable_key(&callee.node);
            if let Some(lams) = callee_key_opt
                .as_deref()
                .and_then(|k| state.local_lambdas.get(k))
            {
                for (params, body) in lams {
                    check_lambda_call(fn_name, caller_scope, params, body, args, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
                }
                return;
            }
            let callee_keys: Vec<String> = if let Some(aliases) = callee_key_opt
                .as_deref()
                .and_then(|k| state.fn_aliases.get(k))
            {
                aliases.clone()
            } else if let Some(k) = resolve_qualified_key(&callee.node, caller_scope, fn_map) {
                vec![k]
            } else {
                Vec::new()
            };
            for callee_key in callee_keys {
                if let Some(callee_fn) = fn_map.get(&callee_key) {
                    let arg_map = resolve_call_arg_param_indices(args, &callee_fn.param_names);
                    let mut arg_taints: Vec<bool> = callee_fn.params.iter().map(is_secret_param).collect();
                    for (arg, opt_idx) in args.iter().zip(arg_map.into_iter()) {
                        if expr_uses_secret(&arg.value.node, caller_scope, state, summaries).is_some() {
                            if let Some(slot) = opt_idx.and_then(|i| arg_taints.get_mut(i)) {
                                *slot = true;
                            }
                        }
                    }
                    if arg_taints.iter().any(|&t| t) && checked_calls.insert((callee_key.clone(), arg_taints.clone())) {
                        let mut callee_state = SecretState::default();
                        for (p, &is_t) in callee_fn.params.iter().zip(arg_taints.iter()) {
                            if is_t {
                                callee_state.mark_secret(p.name.clone());
                            }
                        }
                        check_secret_branch_stmts(&callee_key, &callee_fn.scope_prefix, callee_fn.body, &mut callee_state, fn_map, summaries, checked_calls, checked_lambdas, diags);
                    }
                }
            }
        }
        Expr::Unary { expr, .. } | Expr::Card(expr) | Expr::InlineSample(expr) | Expr::Prob(expr) => {
            check_ct_expr(fn_name, caller_scope, &expr.node, expr.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
        }
        Expr::Field { base, .. } => {
            check_ct_expr(fn_name, caller_scope, &base.node, base.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
        }
        Expr::Range { start, end, .. } => {
            check_ct_expr(fn_name, caller_scope, &start.node, start.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
            check_ct_expr(fn_name, caller_scope, &end.node, end.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                check_ct_expr(fn_name, caller_scope, &x.node, x.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
            }
        }
        Expr::Map(pairs) => {
            for (k, v) in pairs {
                check_ct_expr(fn_name, caller_scope, &k.node, k.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
                check_ct_expr(fn_name, caller_scope, &v.node, v.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
            }
        }
        Expr::ListComp { elem, iter, filter, .. } | Expr::SetComp { elem, iter, filter, .. } => {
            check_ct_expr(fn_name, caller_scope, &iter.node, iter.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
            if let Some(f) = filter {
                if let Some(sec) = expr_uses_secret(&f.node, caller_scope, state, summaries) {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_TYPE_SECRET_BRANCH",
                            OvenVerdict::Raw,
                            f.span,
                            format!("secret value '{sec}' used in comprehension filter inside [constant_time] fn '{fn_name}' without declassify"),
                        )
                        .with_cause(BurnCause::SecretEscape)
                        .with_repair("Avoid secret-dependent comprehension filters or wrap with declassify(...)."),
                    );
                }
                check_ct_expr(fn_name, caller_scope, &f.node, f.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
            }
            check_ct_expr(fn_name, caller_scope, &elem.node, elem.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
        }
        Expr::Lambda { params, body } => {
            let mut lam_state = state.clone();
            for p in params {
                if is_secret_param(p) {
                    lam_state.mark_secret(p.name.clone());
                } else {
                    lam_state.mark_public(&p.name);
                }
            }
            match body {
                LambdaBody::Expr(e) => check_ct_expr(fn_name, caller_scope, &e.node, e.span, &lam_state, fn_map, summaries, checked_calls, checked_lambdas, diags),
                LambdaBody::Block(stmts) => check_secret_branch_stmts(fn_name, caller_scope, stmts, &mut lam_state, fn_map, summaries, checked_calls, checked_lambdas, diags),
            }
        }
        Expr::Realizes { proto, func } => {
            check_ct_expr(fn_name, caller_scope, &proto.node, proto.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
            check_ct_expr(fn_name, caller_scope, &func.node, func.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
        }
        Expr::Indiff { construction, ideal, simulator } => {
            check_ct_expr(fn_name, caller_scope, &construction.node, construction.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
            check_ct_expr(fn_name, caller_scope, &ideal.node, ideal.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
            if let Some(sim) = simulator {
                check_ct_expr(fn_name, caller_scope, &sim.node, sim.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
            }
        }
        Expr::Ident(_) | Expr::Int(_) | Expr::BigInt(_) | Expr::Float(_) | Expr::Bool(_) | Expr::Str(_) | Expr::Bits { .. } | Expr::HexBytes(_) => {}
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn check_ct_pattern<'a>(
    fn_name: &str,
    caller_scope: &[String],
    pattern: &'a Pattern,
    state: &SecretState<'a>,
    fn_map: &BTreeMap<String, FnDeclRef<'a>>,
    summaries: &BTreeMap<String, FnSecretSummary>,
    checked_calls: &mut BTreeSet<(String, Vec<bool>)>,
    checked_lambdas: &mut BTreeSet<(usize, Vec<bool>)>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match pattern {
        Pattern::Index { index, .. } => {
            if let Some(sec) = expr_uses_secret(&index.node, caller_scope, state, summaries) {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_SECRET_INDEX",
                        OvenVerdict::Raw,
                        index.span,
                        format!("secret value '{sec}' used as array/table write index inside [constant_time] fn '{fn_name}' without declassify"),
                    )
                    .with_cause(BurnCause::SecretEscape)
                    .with_repair("Replace secret-indexed write with a constant-time linear update using ct_select, or explicitly wrap the index with declassify(...)."),
                );
            }
            check_ct_expr(fn_name, caller_scope, &index.node, index.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
        }
        Pattern::Place { steps, .. } => {
            for step in steps {
                if let PlaceStep::Index(index) = step {
                    if let Some(sec) = expr_uses_secret(&index.node, caller_scope, state, summaries) {
                        diags.push(
                            DiagnosticEnvelope::error(
                                "E_TYPE_SECRET_INDEX",
                                OvenVerdict::Raw,
                                index.span,
                                format!("secret value '{sec}' used as array/table write index inside [constant_time] fn '{fn_name}' without declassify"),
                            )
                            .with_cause(BurnCause::SecretEscape)
                            .with_repair("Replace secret-indexed write with a constant-time linear update using ct_select, or explicitly wrap the index with declassify(...)."),
                        );
                    }
                    check_ct_expr(fn_name, caller_scope, &index.node, index.span, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
                }
            }
        }
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            for p in ps {
                check_ct_pattern(fn_name, caller_scope, p, state, fn_map, summaries, checked_calls, checked_lambdas, diags);
            }
        }
        Pattern::Ident(_) | Pattern::Wildcard | Pattern::Field { .. } | Pattern::Literal(_) => {}
    }
}

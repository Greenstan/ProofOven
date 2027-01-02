use proofoven_syntax::*;
use std::collections::BTreeSet;

use crate::diag::DiagnosticEnvelope;
use crate::lower::{collect_expr_idents, collect_pattern_idents};

use super::free_idents::collect_lambda_free_idents;
use super::linear_env::{
    LinearCtx, LinearEnv, LinearStatus, emit_linear_use_after_move, is_linear_clone_call,
    is_linear_consuming_builtin, is_linear_extract_method, is_linear_in_place_gate,
    is_linear_producer_expr, is_linear_readonly_query_call, is_linear_type_ctx,
    is_unit_enum_variant_name,
};

pub(super) fn check_linear_stmts(
    stmts: &[Spanned<Stmt>],
    env: &mut LinearEnv,
    ctx: &LinearCtx<'_>,
    scope: &[String],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for s in stmts {
        check_linear_stmt(&s.node, s.span, env, ctx, scope, diags);
    }
}

fn eval_linear_expr(
    e: &Spanned<Expr>,
    env: &mut LinearEnv,
    consume_here: bool,
    ctx: &LinearCtx<'_>,
    scope: &[String],
    diags: &mut Vec<DiagnosticEnvelope>,
) -> Vec<(String, Span)> {
    let mut seen = BTreeSet::new();
    let mut used = Vec::new();
    check_linear_expr(&e.node, e.span, env, &mut seen, &mut used, consume_here, ctx, scope, diags);
    for (v, sp) in &used {
        env.mark_consumed(v, *sp);
    }
    used
}

fn check_linear_loop_body(
    body: &[Spanned<Stmt>],
    env: &mut LinearEnv,
    ctx: &LinearCtx<'_>,
    scope: &[String],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let outer_live = env.live_vars();
    let mut body_env = env.clone();
    check_linear_stmts(body, &mut body_env, ctx, scope, diags);
    for v in &outer_live {
        if let Some(LinearStatus::Consumed(sp)) = body_env.vars.get(v) {
            emit_linear_use_after_move(
                v,
                *sp,
                "linear quantum value from outer scope cannot be consumed inside a repeatable loop",
                diags,
            );
        }
    }
    env.merge_consumed_from(&body_env);
}

pub(super) fn check_linear_stmt(
    stmt: &Stmt,
    span: Span,
    env: &mut LinearEnv,
    ctx: &LinearCtx<'_>,
    scope: &[String],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match stmt {
        Stmt::Assign { pattern, ty, value } => {
            let is_readonly = matches!(&value.node, Expr::Call { callee, .. } if is_linear_readonly_query_call(&callee.node, ctx, scope));
            let is_consuming_builtin = matches!(&value.node, Expr::Call { callee, .. } if is_linear_consuming_builtin(&callee.node) && !ctx.is_user_fn(&callee.node, scope));
            let is_producer = is_linear_producer_expr(&value.node, ctx, scope);
            let ty_is_linear = ty.as_ref().is_some_and(|t| is_linear_type_ctx(t, ctx, scope));
            let used = eval_linear_expr(value, env, !is_readonly, ctx, scope, diags);
            check_linear_pattern_place(pattern, span, env, ctx, scope, diags);

            let user_ret_is_linear = match &value.node {
                Expr::Call { callee, .. } => match ctx.fn_ret_type(&callee.node, scope) {
                    Some(Some(ret_ty)) => Some(is_linear_type_ctx(ret_ty, ctx, scope)),
                    Some(None) => None,
                    None => None,
                },
                _ => None,
            };
            let result_is_linear = if ty_is_linear || is_producer {
                true
            } else if let Some(ret_lin) = user_ret_is_linear {
                ret_lin
            } else {
                !is_consuming_builtin && !is_readonly && !used.is_empty()
            };
            let mut bound = Vec::new();
            collect_pattern_idents(pattern, &mut bound);
            for name in bound {
                if result_is_linear {
                    env.declare_live(name);
                } else {
                    env.declare_classical(&name);
                }
            }
        }
        Stmt::Sample { pattern, ty, dist } => {
            eval_linear_expr(dist, env, false, ctx, scope, diags);
            check_linear_pattern_place(pattern, span, env, ctx, scope, diags);
            let ty_is_linear = ty.as_ref().is_some_and(|t| is_linear_type_ctx(t, ctx, scope));
            let mut bound = Vec::new();
            collect_pattern_idents(pattern, &mut bound);
            if ty_is_linear || is_linear_producer_expr(&dist.node, ctx, scope) {
                for name in bound { env.declare_live(name); }
            } else {
                for name in bound { env.declare_classical(&name); }
            }
        }
        Stmt::Recv { pattern, ty, source, .. } => {
            let used = eval_linear_expr(source, env, true, ctx, scope, diags);
            check_linear_pattern_place(pattern, span, env, ctx, scope, diags);
            let ty_is_linear = ty.as_ref().is_some_and(|t| is_linear_type_ctx(t, ctx, scope));
            let result_is_linear = ty_is_linear || !used.is_empty();
            let mut bound = Vec::new();
            collect_pattern_idents(pattern, &mut bound);
            for name in bound {
                if result_is_linear { env.declare_live(name); } else { env.declare_classical(&name); }
            }
        }
        Stmt::Send { msg, .. } | Stmt::Deliver { msg, .. } | Stmt::Output(msg) | Stmt::Yield(msg) => {
            eval_linear_expr(msg, env, true, ctx, scope, diags);
        }
        Stmt::Print(xs) | Stmt::Log(xs) => {
            for x in xs {
                eval_linear_expr(x, env, true, ctx, scope, diags);
            }
        }
        Stmt::Leak(args) | Stmt::Plot { args } => {
            for a in args {
                eval_linear_expr(&a.value, env, true, ctx, scope, diags);
            }
        }
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
            eval_linear_expr(e, env, true, ctx, scope, diags);
        }
        Stmt::Expr(e) => {
            eval_linear_expr(e, env, false, ctx, scope, diags);
        }
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            eval_linear_expr(cond, env, false, ctx, scope, diags);
        }
        Stmt::StepRound { round } => {
            eval_linear_expr(round, env, false, ctx, scope, diags);
        }
        Stmt::Time { expr, iters, .. } => {
            eval_linear_expr(expr, env, false, ctx, scope, diags);
            if let Some(it) = iters {
                eval_linear_expr(it, env, false, ctx, scope, diags);
            }
        }
        Stmt::BigO { target, vary } => {
            eval_linear_expr(target, env, false, ctx, scope, diags);
            for (_, v) in vary {
                eval_linear_expr(v, env, false, ctx, scope, diags);
            }
        }
        Stmt::If { cond, then_branch, else_branch } => {
            eval_linear_expr(cond, env, false, ctx, scope, diags);
            let mut then_env = env.clone();
            check_linear_stmts(then_branch, &mut then_env, ctx, scope, diags);
            let mut else_env = env.clone();
            if let Some(eb) = else_branch {
                check_linear_stmts(eb, &mut else_env, ctx, scope, diags);
            }
            env.merge_branches(&then_env, &else_env);
        }
        Stmt::Match { scrutinee, arms } => {
            let mut seen = BTreeSet::new();
            let mut call_consumed = Vec::new();
            check_linear_expr(
                &scrutinee.node,
                scrutinee.span,
                env,
                &mut seen,
                &mut call_consumed,
                false,
                ctx,
                scope,
                diags,
            );
            for (v, sp) in &call_consumed {
                env.mark_consumed(v, *sp);
            }
            let used: Vec<(String, Span)> = seen
                .into_iter()
                .filter(|name| matches!(env.vars.get(name), Some(LinearStatus::Live)))
                .map(|name| (name, scrutinee.span))
                .collect();
            let scrut_wraps_consumed = !call_consumed.is_empty()
                && match &scrutinee.node {
                    Expr::Call { callee, .. } => {
                        let is_consuming = is_linear_consuming_builtin(&callee.node)
                            && !ctx.is_user_fn(&callee.node, scope);
                        let is_readonly = is_linear_readonly_query_call(&callee.node, ctx, scope);
                        let user_ret_is_non_linear = matches!(
                            ctx.fn_ret_type(&callee.node, scope),
                            Some(Some(ret_ty)) if !is_linear_type_ctx(ret_ty, ctx, scope)
                        );
                        !is_consuming && !is_readonly && !user_ret_is_non_linear
                    }
                    _ => true,
                };
            let scrut_is_linear = !used.is_empty()
                || scrut_wraps_consumed
                || is_linear_producer_expr(&scrutinee.node, ctx, scope);
            let mut merged = env.clone();
            let mut consumed_scrutinee = false;
            for (pat, body) in arms {
                let mut arm_env = env.clone();
                if scrut_is_linear {
                    let mut bound = Vec::new();
                    collect_pattern_idents(pat, &mut bound);
                    let bindings: Vec<String> = bound
                        .into_iter()
                        .filter(|name| name != "_" && !is_unit_enum_variant_name(name, ctx))
                        .collect();
                    if !bindings.is_empty() {
                        consumed_scrutinee = true;
                        for (v, sp) in &used {
                            arm_env.mark_consumed(v, *sp);
                        }
                        for b in bindings {
                            arm_env.declare_live(b);
                        }
                    }
                }
                check_linear_stmts(body, &mut arm_env, ctx, scope, diags);
                merged.merge_branches(&arm_env, env);
            }
            if consumed_scrutinee {
                for (v, sp) in &used {
                    merged.mark_consumed(v, *sp);
                }
            }
            *env = merged;
        }
        Stmt::For { iter, body, .. } => {
            eval_linear_expr(iter, env, false, ctx, scope, diags);
            check_linear_loop_body(body, env, ctx, scope, diags);
        }
        Stmt::While { cond, expected_iters, body } => {
            eval_linear_expr(cond, env, false, ctx, scope, diags);
            if let Some(ei) = expected_iters {
                eval_linear_expr(ei, env, false, ctx, scope, diags);
            }
            check_linear_loop_body(body, env, ctx, scope, diags);
        }
        Stmt::Loop { body } => {
            check_linear_loop_body(body, env, ctx, scope, diags);
        }
        Stmt::Return(None) | Stmt::Break(None) | Stmt::Continue | Stmt::Abort(_) => {}
    }
}

fn check_linear_pattern_place(
    pattern: &Pattern,
    span: Span,
    env: &LinearEnv,
    ctx: &LinearCtx<'_>,
    scope: &[String],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match pattern {
        Pattern::Place { root, steps } => {
            let (mut seen, mut unused) = (BTreeSet::new(), Vec::new());
            check_linear_expr(&Expr::Ident(root.clone()), span, env, &mut seen, &mut unused, false, ctx, scope, diags);
            for step in steps {
                if let PlaceStep::Index(index) = step {
                    check_linear_expr(&index.node, index.span, env, &mut seen, &mut unused, false, ctx, scope, diags);
                }
            }
        }
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            for p in ps {
                check_linear_pattern_place(p, span, env, ctx, scope, diags);
            }
        }
        Pattern::Ident(_) | Pattern::Wildcard | Pattern::Index { .. } | Pattern::Field { .. } | Pattern::Literal(_) => {}
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn check_linear_expr(
    expr: &Expr,
    span: Span,
    env: &LinearEnv,
    seen_in_expr: &mut BTreeSet<String>,
    to_consume: &mut Vec<(String, Span)>,
    consume_here: bool,
    ctx: &LinearCtx<'_>,
    scope: &[String],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match expr {
        Expr::Ident(name) => match env.vars.get(name) {
            Some(LinearStatus::Consumed(_)) => {
                emit_linear_use_after_move(name, span, "variable was already moved or consumed by an earlier operation", diags);
            }
            Some(LinearStatus::Live) => {
                if !seen_in_expr.insert(name.clone()) {
                    emit_linear_use_after_move(name, span, "duplicate use in the same expression violates linear no-cloning", diags);
                }
                if consume_here {
                    to_consume.push((name.clone(), span));
                }
            }
            None => {}
        },
        Expr::Call { callee, using, args } => {
            if is_linear_clone_call(&callee.node) {
                for a in args {
                    let mut idents = BTreeSet::new();
                    collect_expr_idents(&a.value.node, &mut idents);
                    for id in idents {
                        if env.vars.contains_key(&id) {
                            emit_linear_use_after_move(&id, a.value.span, "explicit copy/clone of a linear quantum register is forbidden", diags);
                            to_consume.push((id, a.value.span));
                        }
                    }
                }
                return;
            }
            let child_consume = if is_linear_readonly_query_call(&callee.node, ctx, scope) {
                false
            } else if is_linear_in_place_gate(&callee.node, ctx, scope) {
                consume_here
            } else {
                true
            };
            let callee_consume = matches!(
                &callee.node,
                Expr::Field { field, .. } if is_linear_extract_method(field)
            );
            check_linear_expr(&callee.node, callee.span, env, seen_in_expr, to_consume, callee_consume, ctx, scope, diags);
            for (_, e) in using {
                check_linear_expr(&e.node, e.span, env, seen_in_expr, to_consume, false, ctx, scope, diags);
            }
            for a in args {
                check_linear_expr(&a.value.node, a.value.span, env, seen_in_expr, to_consume, child_consume, ctx, scope, diags);
            }
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                check_linear_expr(&x.node, x.span, env, seen_in_expr, to_consume, consume_here, ctx, scope, diags);
            }
        }
        Expr::Map(pairs) => {
            for (k, v) in pairs {
                check_linear_expr(&k.node, k.span, env, seen_in_expr, to_consume, consume_here, ctx, scope, diags);
                check_linear_expr(&v.node, v.span, env, seen_in_expr, to_consume, consume_here, ctx, scope, diags);
            }
        }
        Expr::ListComp { elem, var, iter, filter } | Expr::SetComp { elem, var, iter, filter } => {
            check_linear_expr(&iter.node, iter.span, env, seen_in_expr, to_consume, consume_here, ctx, scope, diags);
            let mut bound = Vec::new();
            collect_pattern_idents(var, &mut bound);
            let bound_set: BTreeSet<String> = bound.into_iter().collect();
            let mut comp_ids = BTreeSet::new();
            collect_expr_idents(&elem.node, &mut comp_ids);
            if let Some(f) = filter {
                collect_expr_idents(&f.node, &mut comp_ids);
            }
            for id in comp_ids {
                if !bound_set.contains(&id) && env.vars.contains_key(&id) {
                    emit_linear_use_after_move(
                        &id,
                        span,
                        "linear quantum value cannot be referenced inside a comprehension (would clone across iterations)",
                        diags,
                    );
                    to_consume.push((id, span));
                }
            }
            let empty_env = LinearEnv::default();
            let (mut eseen, mut eused) = (BTreeSet::new(), Vec::new());
            check_linear_expr(&elem.node, elem.span, &empty_env, &mut eseen, &mut eused, true, ctx, scope, diags);
            if let Some(f) = filter {
                let (mut fseen, mut fused) = (BTreeSet::new(), Vec::new());
                check_linear_expr(&f.node, f.span, &empty_env, &mut fseen, &mut fused, false, ctx, scope, diags);
            }
        }
        Expr::Slice { base, start, end, .. } => {
            check_linear_expr(&base.node, base.span, env, seen_in_expr, to_consume, consume_here, ctx, scope, diags);
            if let Some(s) = start {
                check_linear_expr(&s.node, s.span, env, seen_in_expr, to_consume, false, ctx, scope, diags);
            }
            if let Some(e) = end {
                check_linear_expr(&e.node, e.span, env, seen_in_expr, to_consume, false, ctx, scope, diags);
            }
        }
        Expr::Range { start, end, .. } => {
            check_linear_expr(&start.node, start.span, env, seen_in_expr, to_consume, consume_here, ctx, scope, diags);
            check_linear_expr(&end.node, end.span, env, seen_in_expr, to_consume, consume_here, ctx, scope, diags);
        }
        Expr::Binary { lhs, rhs, .. } => {
            check_linear_expr(&lhs.node, lhs.span, env, seen_in_expr, to_consume, consume_here, ctx, scope, diags);
            check_linear_expr(&rhs.node, rhs.span, env, seen_in_expr, to_consume, consume_here, ctx, scope, diags);
        }
        Expr::Unary { expr: inner, .. } | Expr::InlineSample(inner) | Expr::Card(inner) | Expr::Prob(inner) => {
            check_linear_expr(&inner.node, inner.span, env, seen_in_expr, to_consume, consume_here, ctx, scope, diags);
        }
        Expr::Field { base, .. } => {
            check_linear_expr(&base.node, base.span, env, seen_in_expr, to_consume, consume_here, ctx, scope, diags);
        }
        Expr::Index { base, index } => {
            check_linear_expr(&base.node, base.span, env, seen_in_expr, to_consume, consume_here, ctx, scope, diags);
            check_linear_expr(&index.node, index.span, env, seen_in_expr, to_consume, false, ctx, scope, diags);
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            check_linear_expr(&cond.node, cond.span, env, seen_in_expr, to_consume, false, ctx, scope, diags);
            let mut seen_then = seen_in_expr.clone();
            let mut seen_else = seen_in_expr.clone();
            check_linear_expr(&then_expr.node, then_expr.span, env, &mut seen_then, to_consume, consume_here, ctx, scope, diags);
            check_linear_expr(&else_expr.node, else_expr.span, env, &mut seen_else, to_consume, consume_here, ctx, scope, diags);
        }
        Expr::Realizes { proto, func } => {
            check_linear_expr(&proto.node, proto.span, env, seen_in_expr, to_consume, consume_here, ctx, scope, diags);
            check_linear_expr(&func.node, func.span, env, seen_in_expr, to_consume, consume_here, ctx, scope, diags);
        }
        Expr::Indiff { construction, ideal, simulator } => {
            check_linear_expr(&construction.node, construction.span, env, seen_in_expr, to_consume, consume_here, ctx, scope, diags);
            check_linear_expr(&ideal.node, ideal.span, env, seen_in_expr, to_consume, consume_here, ctx, scope, diags);
            if let Some(sim) = simulator {
                check_linear_expr(&sim.node, sim.span, env, seen_in_expr, to_consume, consume_here, ctx, scope, diags);
            }
        }
        Expr::Lambda { params, body } => {
            let mut shadowed: BTreeSet<String> = params.iter().map(|p| p.name.clone()).collect();
            let mut captured = Vec::new();
            collect_lambda_free_idents(body, &mut shadowed, &mut captured);
            let mut reported = BTreeSet::new();
            for (id, use_span) in captured {
                if env.vars.contains_key(&id) && reported.insert(id.clone()) {
                    emit_linear_use_after_move(&id, use_span, "linear quantum value from outer scope cannot be captured inside a closure", diags);
                }
            }
            let mut local = LinearEnv::default();
            for p in params {
                if p.ty.as_ref().is_some_and(|t| is_linear_type_ctx(t, ctx, scope)) {
                    local.declare_live(p.name.clone());
                } else {
                    local.declare_classical(&p.name);
                }
            }
            match body {
                LambdaBody::Expr(e) => {
                    let (mut lseen, mut lused) = (BTreeSet::new(), Vec::new());
                    check_linear_expr(&e.node, e.span, &local, &mut lseen, &mut lused, true, ctx, scope, diags);
                }
                LambdaBody::Block(stmts) => check_linear_stmts(stmts, &mut local, ctx, scope, diags),
            }
        }
        Expr::Int(_) | Expr::BigInt(_) | Expr::Float(_) | Expr::Bool(_) | Expr::Str(_) | Expr::Bits { .. } | Expr::HexBytes(_) => {}
    }
}

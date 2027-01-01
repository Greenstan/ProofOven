use proofoven_syntax::*;
use std::collections::BTreeSet;

use crate::diag::DiagnosticEnvelope;
use crate::lower::{collect_expr_idents, collect_pattern_idents};

use super::free_idents::collect_lambda_free_idents;
use super::linear_env::{LinearEnv, LinearStatus, emit_linear_use_after_move, is_linear_clone_call, is_linear_consuming_call, is_linear_producer_expr, is_linear_readonly_query_call, is_linear_type};

pub(super) fn check_linear_stmts(
    stmts: &[Spanned<Stmt>],
    env: &mut LinearEnv,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for s in stmts {
        check_linear_stmt(&s.node, s.span, env, diags);
    }
}

pub(super) fn check_linear_stmt(
    stmt: &Stmt,
    _span: Span,
    env: &mut LinearEnv,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match stmt {
        Stmt::Assign { pattern, ty, value } => {
            let is_consuming = matches!(&value.node, Expr::Call { callee, .. } if is_linear_consuming_call(&callee.node));
            let is_readonly = matches!(&value.node, Expr::Call { callee, .. } if is_linear_readonly_query_call(&callee.node));
            let is_producer = is_linear_producer_expr(&value.node);
            let ty_is_linear = ty.as_ref().is_some_and(is_linear_type);

            let consume_rhs = !is_readonly;
            let mut seen = BTreeSet::new();
            let mut used = Vec::new();
            check_linear_expr(
                &value.node,
                value.span,
                env,
                &mut seen,
                &mut used,
                consume_rhs,
                diags,
            );
            for (v, sp) in &used {
                env.mark_consumed(v, *sp);
            }

            let mut bound = Vec::new();
            collect_pattern_idents(pattern, &mut bound);
            let result_is_linear = ty_is_linear || is_producer || (!is_consuming && !is_readonly && !used.is_empty());
            for name in bound {
                if result_is_linear {
                    env.declare_live(name);
                } else {
                    env.declare_classical(&name);
                }
            }
        }
        Stmt::Sample { pattern, dist } => {
            let mut seen = BTreeSet::new();
            let mut used = Vec::new();
            check_linear_expr(&dist.node, dist.span, env, &mut seen, &mut used, false, diags);
            for (v, sp) in &used {
                env.mark_consumed(v, *sp);
            }
            let mut bound = Vec::new();
            collect_pattern_idents(pattern, &mut bound);
            if is_linear_producer_expr(&dist.node) {
                for name in bound {
                    env.declare_live(name);
                }
            } else {
                for name in bound {
                    env.declare_classical(&name);
                }
            }
        }
        Stmt::Send { msg, .. }
        | Stmt::Deliver { msg, .. }
        | Stmt::Output(msg)
        | Stmt::Yield(msg) => {
            let mut seen = BTreeSet::new();
            let mut used = Vec::new();
            check_linear_expr(&msg.node, msg.span, env, &mut seen, &mut used, true, diags);
            for (v, sp) in &used {
                env.mark_consumed(v, *sp);
            }
        }
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
            let mut seen = BTreeSet::new();
            let mut used = Vec::new();
            check_linear_expr(&e.node, e.span, env, &mut seen, &mut used, true, diags);
            for (v, sp) in &used {
                env.mark_consumed(v, *sp);
            }
        }
        Stmt::Expr(e) => {
            let mut seen = BTreeSet::new();
            let mut used = Vec::new();
            check_linear_expr(&e.node, e.span, env, &mut seen, &mut used, false, diags);
            for (v, sp) in &used {
                env.mark_consumed(v, *sp);
            }
        }
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            let mut seen = BTreeSet::new();
            let mut used = Vec::new();
            check_linear_expr(&cond.node, cond.span, env, &mut seen, &mut used, false, diags);
            for (v, sp) in &used {
                env.mark_consumed(v, *sp);
            }
        }
        Stmt::If { cond, then_branch, else_branch } => {
            let mut seen = BTreeSet::new();
            let mut used = Vec::new();
            check_linear_expr(&cond.node, cond.span, env, &mut seen, &mut used, false, diags);
            for (v, sp) in &used {
                env.mark_consumed(v, *sp);
            }
            let mut then_env = env.clone();
            check_linear_stmts(then_branch, &mut then_env, diags);
            let mut else_env = env.clone();
            if let Some(eb) = else_branch {
                check_linear_stmts(eb, &mut else_env, diags);
            }
            env.merge_branches(&then_env, &else_env);
        }
        Stmt::Match { scrutinee, arms } => {
            let mut seen = BTreeSet::new();
            let mut used = Vec::new();
            check_linear_expr(
                &scrutinee.node,
                scrutinee.span,
                env,
                &mut seen,
                &mut used,
                false,
                diags,
            );
            for (v, sp) in &used {
                env.mark_consumed(v, *sp);
            }
            let mut merged = env.clone();
            for (_, body) in arms {
                let mut arm_env = env.clone();
                check_linear_stmts(body, &mut arm_env, diags);
                merged.merge_branches(&arm_env, env);
            }
            *env = merged;
        }
        Stmt::For { iter, body, .. } => {
            let mut seen = BTreeSet::new();
            let mut used = Vec::new();
            check_linear_expr(&iter.node, iter.span, env, &mut seen, &mut used, false, diags);
            for (v, sp) in &used {
                env.mark_consumed(v, *sp);
            }
            let outer_live: BTreeSet<String> = env
                .vars
                .iter()
                .filter_map(|(k, v)| matches!(v, LinearStatus::Live).then(|| k.clone()))
                .collect();
            let mut body_env = env.clone();
            check_linear_stmts(body, &mut body_env, diags);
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
        Stmt::While { cond, body, .. } => {
            let mut seen = BTreeSet::new();
            let mut used = Vec::new();
            check_linear_expr(&cond.node, cond.span, env, &mut seen, &mut used, false, diags);
            for (v, sp) in &used {
                env.mark_consumed(v, *sp);
            }
            let outer_live: BTreeSet<String> = env
                .vars
                .iter()
                .filter_map(|(k, v)| matches!(v, LinearStatus::Live).then(|| k.clone()))
                .collect();
            let mut body_env = env.clone();
            check_linear_stmts(body, &mut body_env, diags);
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
        Stmt::Loop { body } => {
            let outer_live: BTreeSet<String> = env
                .vars
                .iter()
                .filter_map(|(k, v)| matches!(v, LinearStatus::Live).then(|| k.clone()))
                .collect();
            let mut body_env = env.clone();
            check_linear_stmts(body, &mut body_env, diags);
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
        _ => {}
    }
}

pub(super) fn check_linear_expr(
    expr: &Expr,
    span: Span,
    env: &LinearEnv,
    seen_in_expr: &mut BTreeSet<String>,
    to_consume: &mut Vec<(String, Span)>,
    consume_here: bool,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match expr {
        Expr::Ident(name) => match env.vars.get(name) {
            Some(LinearStatus::Consumed(_)) => {
                emit_linear_use_after_move(
                    name,
                    span,
                    "variable was already moved or consumed by an earlier operation",
                    diags,
                );
            }
            Some(LinearStatus::Live) => {
                if !seen_in_expr.insert(name.clone()) {
                    emit_linear_use_after_move(
                        name,
                        span,
                        "duplicate use in the same expression violates linear no-cloning",
                        diags,
                    );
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
                            emit_linear_use_after_move(
                                &id,
                                a.value.span,
                                "explicit copy/clone of a linear quantum register is forbidden",
                                diags,
                            );
                            to_consume.push((id, a.value.span));
                        }
                    }
                }
                return;
            }
            let child_consume = consume_here || is_linear_consuming_call(&callee.node);
            check_linear_expr(
                &callee.node,
                callee.span,
                env,
                seen_in_expr,
                to_consume,
                false,
                diags,
            );
            for (_, e) in using {
                check_linear_expr(&e.node, e.span, env, seen_in_expr, to_consume, false, diags);
            }
            for a in args {
                check_linear_expr(
                    &a.value.node,
                    a.value.span,
                    env,
                    seen_in_expr,
                    to_consume,
                    child_consume,
                    diags,
                );
            }
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                check_linear_expr(
                    &x.node,
                    x.span,
                    env,
                    seen_in_expr,
                    to_consume,
                    consume_here,
                    diags,
                );
            }
        }
        Expr::Binary { lhs, rhs, .. } => {
            check_linear_expr(
                &lhs.node,
                lhs.span,
                env,
                seen_in_expr,
                to_consume,
                consume_here,
                diags,
            );
            check_linear_expr(
                &rhs.node,
                rhs.span,
                env,
                seen_in_expr,
                to_consume,
                consume_here,
                diags,
            );
        }
        Expr::Unary { expr: inner, .. }
        | Expr::InlineSample(inner)
        | Expr::Card(inner)
        | Expr::Prob(inner) => {
            check_linear_expr(
                &inner.node,
                inner.span,
                env,
                seen_in_expr,
                to_consume,
                consume_here,
                diags,
            );
        }
        Expr::Field { base, .. } => {
            check_linear_expr(
                &base.node,
                base.span,
                env,
                seen_in_expr,
                to_consume,
                consume_here,
                diags,
            );
        }
        Expr::Index { base, index } => {
            check_linear_expr(
                &base.node,
                base.span,
                env,
                seen_in_expr,
                to_consume,
                consume_here,
                diags,
            );
            check_linear_expr(
                &index.node,
                index.span,
                env,
                seen_in_expr,
                to_consume,
                false,
                diags,
            );
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            check_linear_expr(
                &cond.node,
                cond.span,
                env,
                seen_in_expr,
                to_consume,
                false,
                diags,
            );
            let mut seen_then = seen_in_expr.clone();
            let mut seen_else = seen_in_expr.clone();
            check_linear_expr(
                &then_expr.node,
                then_expr.span,
                env,
                &mut seen_then,
                to_consume,
                consume_here,
                diags,
            );
            check_linear_expr(
                &else_expr.node,
                else_expr.span,
                env,
                &mut seen_else,
                to_consume,
                consume_here,
                diags,
            );
        }
        Expr::Lambda { params, body } => {
            let mut shadowed: BTreeSet<String> = params.iter().map(|p| p.name.clone()).collect();
            let mut captured = Vec::new();
            collect_lambda_free_idents(body, &mut shadowed, &mut captured);
            let mut reported = BTreeSet::new();
            for (id, use_span) in captured {
                if env.vars.contains_key(&id) && reported.insert(id.clone()) {
                    emit_linear_use_after_move(
                        &id,
                        use_span,
                        "linear quantum value from outer scope cannot be captured inside a closure",
                        diags,
                    );
                }
            }

            let mut local = LinearEnv::default();
            for p in params {
                if p.ty.as_ref().is_some_and(is_linear_type) {
                    local.declare_live(p.name.clone());
                } else {
                    local.declare_classical(&p.name);
                }
            }
            match body {
                LambdaBody::Expr(e) => {
                    let mut lseen = BTreeSet::new();
                    let mut lused = Vec::new();
                    check_linear_expr(&e.node, e.span, &local, &mut lseen, &mut lused, true, diags);
                }
                LambdaBody::Block(stmts) => check_linear_stmts(stmts, &mut local, diags),
            }
        }
        _ => {}
    }
}


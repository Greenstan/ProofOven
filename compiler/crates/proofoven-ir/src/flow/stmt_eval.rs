use super::expr_eval::eval_expr;
use super::types::{FlowVal, FunctionFlowSummary, ParamFlow};
use proofoven_syntax::{Pattern, Span, Spanned, Stmt};
use std::collections::BTreeMap;

#[allow(clippy::too_many_arguments)]
pub(super) fn eval_stmts(
    stmts: &[Spanned<Stmt>],
    env: &mut BTreeMap<String, FlowVal>,
    param_flows: &mut [ParamFlow],
    output: &mut FlowVal,
    scope: &[String],
    summaries: &BTreeMap<String, FunctionFlowSummary>,
    suffix_index: &BTreeMap<String, Option<String>>,
) {
    for s in stmts {
        eval_stmt(
            &s.node,
            s.span,
            env,
            param_flows,
            output,
            scope,
            summaries,
            suffix_index,
        );
    }
}

fn bind_pattern(pat: &Pattern, val: &FlowVal, env: &mut BTreeMap<String, FlowVal>) {
    match pat {
        Pattern::Ident(name) if name != "_" => {
            env.insert(name.clone(), val.clone());
        }
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            for p in ps {
                bind_pattern(p, val, env);
            }
        }
        Pattern::Index { base, .. } | Pattern::Field { base, .. } => {
            // Assignment mutates a container; conservatively taint the base binding.
            if let Some(prev) = env.get(base).cloned() {
                env.insert(base.clone(), prev.union(val));
            } else {
                env.insert(base.clone(), val.clone());
            }
        }
        _ => {}
    }
}

fn merge_envs(
    a: &BTreeMap<String, FlowVal>,
    b: &BTreeMap<String, FlowVal>,
) -> BTreeMap<String, FlowVal> {
    let mut out = a.clone();
    for (k, vb) in b {
        out.entry(k.clone())
            .and_modify(|va| va.union_assign(vb))
            .or_insert_with(|| vb.clone());
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn eval_stmt(
    stmt: &Stmt,
    span: Span,
    env: &mut BTreeMap<String, FlowVal>,
    param_flows: &mut [ParamFlow],
    output: &mut FlowVal,
    scope: &[String],
    summaries: &BTreeMap<String, FunctionFlowSummary>,
    suffix_index: &BTreeMap<String, Option<String>>,
) {
    match stmt {
        Stmt::Assign { pattern, value, .. } => {
            let val = eval_expr(&value.node, env, param_flows, scope, summaries, suffix_index);
            bind_pattern(pattern, &val, env);
        }
        Stmt::Sample { pattern, dist } => {
            let mut val = eval_expr(&dist.node, env, param_flows, scope, summaries, suffix_index);
            val.random = true;
            bind_pattern(pattern, &val, env);
        }
        Stmt::Recv {
            pattern, source, ..
        } => {
            let val = eval_expr(&source.node, env, param_flows, scope, summaries, suffix_index);
            bind_pattern(pattern, &val, env);
        }
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            let _ = eval_expr(&cond.node, env, param_flows, scope, summaries, suffix_index);
        }
        Stmt::Print(xs) | Stmt::Log(xs) => {
            for x in xs {
                let _ = eval_expr(&x.node, env, param_flows, scope, summaries, suffix_index);
            }
        }
        Stmt::Output(e) | Stmt::Yield(e) => {
            let v = eval_expr(&e.node, env, param_flows, scope, summaries, suffix_index);
            output.union_assign(&v);
        }
        Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
            let _ = eval_expr(&msg.node, env, param_flows, scope, summaries, suffix_index);
        }
        Stmt::Leak(args) | Stmt::Plot { args } => {
            for a in args {
                let _ = eval_expr(&a.value.node, env, param_flows, scope, summaries, suffix_index);
            }
        }
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
            let v = eval_expr(&e.node, env, param_flows, scope, summaries, suffix_index);
            output.union_assign(&v);
        }
        Stmt::For {
            var, iter, body, ..
        } => {
            let it = eval_expr(&iter.node, env, param_flows, scope, summaries, suffix_index);
            bind_pattern(var, &it, env);
            for _ in 0..2 {
                eval_stmts(body, env, param_flows, output, scope, summaries, suffix_index);
            }
        }
        Stmt::While {
            cond,
            expected_iters,
            body,
        } => {
            let _ = eval_expr(&cond.node, env, param_flows, scope, summaries, suffix_index);
            if let Some(it) = expected_iters {
                let _ = eval_expr(&it.node, env, param_flows, scope, summaries, suffix_index);
            }
            for _ in 0..2 {
                eval_stmts(body, env, param_flows, output, scope, summaries, suffix_index);
            }
        }
        Stmt::Loop { body } => {
            for _ in 0..2 {
                eval_stmts(body, env, param_flows, output, scope, summaries, suffix_index);
            }
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let _ = eval_expr(&cond.node, env, param_flows, scope, summaries, suffix_index);
            let mut then_env = env.clone();
            eval_stmts(
                then_branch,
                &mut then_env,
                param_flows,
                output,
                scope,
                summaries,
                suffix_index,
            );
            let mut else_env = env.clone();
            if let Some(eb) = else_branch {
                eval_stmts(
                    eb,
                    &mut else_env,
                    param_flows,
                    output,
                    scope,
                    summaries,
                    suffix_index,
                );
            }
            *env = merge_envs(&then_env, &else_env);
        }
        Stmt::Match { scrutinee, arms } => {
            let _ = eval_expr(
                &scrutinee.node,
                env,
                param_flows,
                scope,
                summaries,
                suffix_index,
            );
            let mut merged: Option<BTreeMap<String, FlowVal>> = None;
            for (pat, body) in arms {
                let mut arm_env = env.clone();
                bind_pattern(pat, &FlowVal::default(), &mut arm_env);
                eval_stmts(
                    body,
                    &mut arm_env,
                    param_flows,
                    output,
                    scope,
                    summaries,
                    suffix_index,
                );
                merged = Some(match merged {
                    Some(prev) => merge_envs(&prev, &arm_env),
                    None => arm_env,
                });
            }
            if let Some(m) = merged {
                *env = merge_envs(env, &m);
            }
        }
        Stmt::Expr(e) | Stmt::StepRound { round: e } => {
            let _ = eval_expr(&e.node, env, param_flows, scope, summaries, suffix_index);
        }
        Stmt::Time { expr, iters, .. } => {
            let _ = eval_expr(&expr.node, env, param_flows, scope, summaries, suffix_index);
            if let Some(it) = iters {
                let _ = eval_expr(&it.node, env, param_flows, scope, summaries, suffix_index);
            }
        }
        Stmt::BigO { target, vary } => {
            let _ = eval_expr(&target.node, env, param_flows, scope, summaries, suffix_index);
            for (_, e) in vary {
                let _ = eval_expr(&e.node, env, param_flows, scope, summaries, suffix_index);
            }
        }
        _ => {
            let _ = span;
        }
    }
}

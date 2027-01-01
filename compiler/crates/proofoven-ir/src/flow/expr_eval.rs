use super::call_eval::{eval_call, expr_path, mark_params_with_sink};
use super::stmt_eval::eval_stmts;
use super::types::{FlowVal, FunctionFlowSummary, ParamFlow};
use proofoven_syntax::{BinOp, Expr, LambdaBody};
use std::collections::{BTreeMap, BTreeSet};

fn expr_is_multiplicative(expr: &Expr) -> bool {
    match expr {
        Expr::Binary { op, .. } => matches!(op, BinOp::Mul | BinOp::Div | BinOp::ClMul | BinOp::Pow),
        _ => false,
    }
}

pub(super) fn eval_expr(
    expr: &Expr,
    env: &BTreeMap<String, FlowVal>,
    param_flows: &mut [ParamFlow],
    scope: &[String],
    summaries: &BTreeMap<String, FunctionFlowSummary>,
    suffix_index: &BTreeMap<String, Option<String>>,
) -> FlowVal {
    match expr {
        Expr::InlineSample(inner) => {
            let _ = eval_expr(&inner.node, env, param_flows, scope, summaries, suffix_index);
            FlowVal {
                random: true,
                params: BTreeSet::new(),
                mask_params: BTreeSet::new(),
            }
        }
        Expr::Ident(name) => env.get(name).cloned().unwrap_or_default(),
        Expr::Unary { expr: inner, .. } | Expr::Card(inner) | Expr::Prob(inner) => {
            eval_expr(&inner.node, env, param_flows, scope, summaries, suffix_index)
        }
        Expr::Binary { op, lhs, rhs } => {
            let lv = eval_expr(&lhs.node, env, param_flows, scope, summaries, suffix_index);
            let rv = eval_expr(&rhs.node, env, param_flows, scope, summaries, suffix_index);
            let is_add_mask = matches!(op, BinOp::Add | BinOp::Sub)
                && !expr_is_multiplicative(&lhs.node)
                && !expr_is_multiplicative(&rhs.node);
            if matches!(op, BinOp::Xor) {
                mark_params_with_sink(&lv, param_flows, true, false, Some("xor"));
                mark_params_with_sink(&rv, param_flows, true, false, Some("xor"));
            } else if is_add_mask {
                mark_params_with_sink(&lv, param_flows, true, false, Some("additive mask"));
                mark_params_with_sink(&rv, param_flows, true, false, Some("additive mask"));
            }
            lv.union(&rv)
        }
        Expr::Call {
            callee,
            using,
            args,
        } => {
            for (_, e) in using {
                let _ = eval_expr(&e.node, env, param_flows, scope, summaries, suffix_index);
            }
            if let Some(path) = expr_path(&callee.node) {
                eval_call(
                    &callee.node,
                    &path,
                    args,
                    env,
                    param_flows,
                    scope,
                    summaries,
                    suffix_index,
                )
            } else {
                let _ = eval_expr(&callee.node, env, param_flows, scope, summaries, suffix_index);
                let mut out = FlowVal::default();
                for a in args {
                    let av =
                        eval_expr(&a.value.node, env, param_flows, scope, summaries, suffix_index);
                    out.union_assign(&av);
                }
                out
            }
        }
        Expr::Field { base, .. } => {
            eval_expr(&base.node, env, param_flows, scope, summaries, suffix_index)
        }
        Expr::Index { base, index } => {
            let bv = eval_expr(&base.node, env, param_flows, scope, summaries, suffix_index);
            let iv = eval_expr(&index.node, env, param_flows, scope, summaries, suffix_index);
            bv.union(&iv)
        }
        Expr::Slice { base, start, end } => {
            let mut v = eval_expr(&base.node, env, param_flows, scope, summaries, suffix_index);
            if let Some(s) = start {
                v.union_assign(&eval_expr(
                    &s.node,
                    env,
                    param_flows,
                    scope,
                    summaries,
                    suffix_index,
                ));
            }
            if let Some(e) = end {
                v.union_assign(&eval_expr(
                    &e.node,
                    env,
                    param_flows,
                    scope,
                    summaries,
                    suffix_index,
                ));
            }
            v
        }
        Expr::Range { start, end, .. } => {
            let sv = eval_expr(&start.node, env, param_flows, scope, summaries, suffix_index);
            let ev = eval_expr(&end.node, env, param_flows, scope, summaries, suffix_index);
            sv.union(&ev)
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            let mut v = FlowVal::default();
            for x in xs {
                v.union_assign(&eval_expr(
                    &x.node,
                    env,
                    param_flows,
                    scope,
                    summaries,
                    suffix_index,
                ));
            }
            v
        }
        Expr::Map(entries) => {
            let mut v = FlowVal::default();
            for (k, val) in entries {
                v.union_assign(&eval_expr(
                    &k.node,
                    env,
                    param_flows,
                    scope,
                    summaries,
                    suffix_index,
                ));
                v.union_assign(&eval_expr(
                    &val.node,
                    env,
                    param_flows,
                    scope,
                    summaries,
                    suffix_index,
                ));
            }
            v
        }
        Expr::ListComp {
            elem, iter, filter, ..
        }
        | Expr::SetComp {
            elem, iter, filter, ..
        } => {
            let mut v = eval_expr(&iter.node, env, param_flows, scope, summaries, suffix_index);
            v.union_assign(&eval_expr(
                &elem.node,
                env,
                param_flows,
                scope,
                summaries,
                suffix_index,
            ));
            if let Some(f) = filter {
                v.union_assign(&eval_expr(
                    &f.node,
                    env,
                    param_flows,
                    scope,
                    summaries,
                    suffix_index,
                ));
            }
            v
        }
        Expr::Lambda { body, .. } => match body {
            LambdaBody::Expr(e) => {
                eval_expr(&e.node, env, param_flows, scope, summaries, suffix_index)
            }
            LambdaBody::Block(stmts) => {
                let mut env2 = env.clone();
                let mut out = FlowVal::default();
                eval_stmts(
                    stmts,
                    &mut env2,
                    param_flows,
                    &mut out,
                    scope,
                    summaries,
                    suffix_index,
                );
                out
            }
        },
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            let _ = eval_expr(&cond.node, env, param_flows, scope, summaries, suffix_index);
            let tv = eval_expr(
                &then_expr.node,
                env,
                param_flows,
                scope,
                summaries,
                suffix_index,
            );
            let ev = eval_expr(
                &else_expr.node,
                env,
                param_flows,
                scope,
                summaries,
                suffix_index,
            );
            tv.union(&ev)
        }
        Expr::Realizes { proto, func } => {
            let pv = eval_expr(&proto.node, env, param_flows, scope, summaries, suffix_index);
            let fv = eval_expr(&func.node, env, param_flows, scope, summaries, suffix_index);
            pv.union(&fv)
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            let mut v = eval_expr(
                &construction.node,
                env,
                param_flows,
                scope,
                summaries,
                suffix_index,
            );
            v.union_assign(&eval_expr(
                &ideal.node,
                env,
                param_flows,
                scope,
                summaries,
                suffix_index,
            ));
            if let Some(s) = simulator {
                v.union_assign(&eval_expr(
                    &s.node,
                    env,
                    param_flows,
                    scope,
                    summaries,
                    suffix_index,
                ));
            }
            v
        }
        _ => FlowVal::default(),
    }
}

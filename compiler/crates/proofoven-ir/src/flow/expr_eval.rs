use super::call_eval::{eval_call, expr_path, mark_params_with_sink};
use super::stmt_eval::{eval_const_bool, eval_const_int, eval_stmts, merge_param_flows};
use super::types::{FlowVal, FunctionFlowSummary, ParamFlow};
use proofoven_syntax::{BinOp, Expr, LambdaBody, UnaryOp};
use std::collections::BTreeMap;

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
                ..FlowVal::default()
            }
        }
        Expr::Ident(name) => env.get(name).cloned().unwrap_or_default(),
        Expr::Unary { op, expr: inner } => {
            let v = eval_expr(&inner.node, env, param_flows, scope, summaries, suffix_index);
            if matches!(op, UnaryOp::Neg | UnaryOp::BitNot) {
                v
            } else {
                v.without_aliases()
            }
        }
        Expr::Card(inner) | Expr::Prob(inner) => {
            eval_expr(&inner.node, env, param_flows, scope, summaries, suffix_index)
                .without_aliases()
        }
        Expr::Binary { op, lhs, rhs } => {
            let lv = eval_expr(&lhs.node, env, param_flows, scope, summaries, suffix_index);
            let rv = eval_expr(&rhs.node, env, param_flows, scope, summaries, suffix_index);
            let is_add_mask = matches!(op, BinOp::Add | BinOp::Sub)
                && !expr_is_multiplicative(&lhs.node)
                && !expr_is_multiplicative(&rhs.node);
            if matches!(op, BinOp::Xor) || is_add_mask {
                let sink = if matches!(op, BinOp::Xor) {
                    "xor"
                } else {
                    "additive mask"
                };
                let l_is_ct_of_r = !lv.ct_params.is_disjoint(&rv.mask_params);
                let r_is_ct_of_l = !rv.ct_params.is_disjoint(&lv.mask_params);
                if !r_is_ct_of_l {
                    mark_params_with_sink(&lv, param_flows, true, false, Some(sink));
                }
                if !l_is_ct_of_r {
                    mark_params_with_sink(&rv, param_flows, true, false, Some(sink));
                }
                let mut out = lv.union(&rv).without_aliases();
                out.ct_params.extend(lv.mask_params.iter().copied());
                out.ct_params.extend(rv.mask_params.iter().copied());
                return out;
            }
            lv.union(&rv).without_aliases()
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
        Expr::Field { base, field } => {
            let bv = eval_expr(&base.node, env, param_flows, scope, summaries, suffix_index);
            if let Ok(idx) = field.parse::<i64>() {
                if idx >= 0 {
                    if let Some(el_ap) = bv.tuple_alias_params.get(idx as usize) {
                        let mut out = bv.clone().without_aliases();
                        out.alias_params = el_ap.clone();
                        return out;
                    }
                }
                if bv.alias_params.len() == 1 {
                    if let Some(&p) = bv.alias_params.iter().next() {
                        let mut out = bv.without_aliases();
                        out.elem_access = Some((p, Some(idx)));
                        return out;
                    }
                }
            }
            bv.without_aliases()
        }
        Expr::Index { base, index } => {
            let bv = eval_expr(&base.node, env, param_flows, scope, summaries, suffix_index);
            let iv = eval_expr(&index.node, env, param_flows, scope, summaries, suffix_index);
            let mut out = bv.union(&iv).without_aliases();
            if let Some(idx) = eval_const_int(&index.node) {
                if idx >= 0 {
                    if let Some(el_ap) = bv.tuple_alias_params.get(idx as usize) {
                        out.alias_params = el_ap.clone();
                        return out;
                    }
                }
                if bv.alias_params.len() == 1 {
                    if let Some(&p) = bv.alias_params.iter().next() {
                        out.elem_access = Some((p, Some(idx)));
                    }
                }
            } else if bv.alias_params.len() == 1 {
                if let Some(&p) = bv.alias_params.iter().next() {
                    out.elem_access = Some((p, None));
                }
            }
            out
        }
        Expr::Slice { base, start, end, .. } => {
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
            v.without_aliases()
        }
        Expr::Range { start, end, .. } => {
            let sv = eval_expr(&start.node, env, param_flows, scope, summaries, suffix_index);
            let ev = eval_expr(&end.node, env, param_flows, scope, summaries, suffix_index);
            sv.union(&ev).without_aliases()
        }
        Expr::Tuple(xs) | Expr::List(xs) => {
            let mut v = FlowVal::default();
            let mut elem_aliases = Vec::with_capacity(xs.len());
            for x in xs {
                let ev = eval_expr(&x.node, env, param_flows, scope, summaries, suffix_index);
                elem_aliases.push(ev.alias_params.clone());
                v.union_assign(&ev);
            }
            v = v.without_aliases();
            v.tuple_alias_params = elem_aliases;
            v
        }
        Expr::Set(xs) => {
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
            v.without_aliases()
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
            v.without_aliases()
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
            v.without_aliases()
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
            match eval_const_bool(&cond.node) {
                Some(true) => eval_expr(
                    &then_expr.node,
                    env,
                    param_flows,
                    scope,
                    summaries,
                    suffix_index,
                ),
                Some(false) => eval_expr(
                    &else_expr.node,
                    env,
                    param_flows,
                    scope,
                    summaries,
                    suffix_index,
                ),
                None => {
                    let mut then_flows = param_flows.to_vec();
                    let tv = eval_expr(
                        &then_expr.node,
                        env,
                        &mut then_flows,
                        scope,
                        summaries,
                        suffix_index,
                    );
                    let mut else_flows = param_flows.to_vec();
                    let ev = eval_expr(
                        &else_expr.node,
                        env,
                        &mut else_flows,
                        scope,
                        summaries,
                        suffix_index,
                    );
                    merge_param_flows(param_flows, &[then_flows, else_flows]);
                    tv.union(&ev)
                }
            }
        }
        Expr::Realizes { proto, func } => {
            let pv = eval_expr(&proto.node, env, param_flows, scope, summaries, suffix_index);
            let fv = eval_expr(&func.node, env, param_flows, scope, summaries, suffix_index);
            pv.union(&fv).without_aliases()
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
            v.without_aliases()
        }
        _ => FlowVal::default(),
    }
}

use super::call_eval::{eval_call, eval_xor_pair, expr_path, mark_params_with_sink};
use super::stmt_eval::{eval_const_bool, eval_const_int, eval_stmts, merge_param_flows};
use super::types::{DomainPadTracker, FlowVal, FunctionFlowSummary, ParamFlow};
use crate::freshness::{canonical_pad_const_key, fold_pad_const_binary, fold_pad_const_unary, CtOrigin};
use proofoven_syntax::{BinOp, Expr, LambdaBody, UnaryOp};
use std::collections::{BTreeMap, BTreeSet};

fn expr_is_multiplicative(expr: &Expr) -> bool {
    match expr {
        Expr::Binary { op, .. } => matches!(op, BinOp::Mul | BinOp::Div | BinOp::ClMul | BinOp::Pow),
        _ => false,
    }
}

fn ct_params_match(
    ct_params: &BTreeMap<usize, BTreeSet<CtOrigin>>,
    mask_params: &BTreeSet<usize>,
    pred: impl Fn(&CtOrigin) -> bool,
) -> bool {
    mask_params
        .iter()
        .any(|p| ct_params.get(p).is_some_and(|os| os.iter().any(&pred)))
}

fn extract_mod_shift_ct(
    ct_params: &BTreeMap<usize, BTreeSet<CtOrigin>>,
    c: i64,
    want_add: bool,
) -> BTreeMap<usize, BTreeSet<CtOrigin>> {
    if c <= 0 {
        return BTreeMap::new();
    }
    let mut out = BTreeMap::new();
    for (&p, os) in ct_params {
        let matched: BTreeSet<CtOrigin> = os
            .iter()
            .copied()
            .filter(|o| match (want_add, o) {
                (true, CtOrigin::ModAdd(q)) | (false, CtOrigin::ModSub(q)) => {
                    *q >= 2 && c % *q == 0
                }
                _ => false,
            })
            .collect();
        if !matched.is_empty() {
            out.insert(p, matched);
        }
    }
    out
}

fn clear_deferred(mut v: FlowVal, pads: &mut DomainPadTracker) -> FlowVal {
    if !v.deferred_pads.is_empty() {
        pads.invalidate(&v.deferred_pads);
        v.deferred_pads.clear();
    }
    v
}

#[allow(clippy::too_many_arguments)]
pub(super) fn eval_expr(
    expr: &Expr,
    env: &BTreeMap<String, FlowVal>,
    param_flows: &mut [ParamFlow],
    pads: &mut DomainPadTracker,
    scope: &[String],
    summaries: &BTreeMap<String, FunctionFlowSummary>,
    suffix_index: &BTreeMap<String, Option<String>>,
    enum_variants: &BTreeSet<String>,
) -> FlowVal {
    eval_expr_inner(expr, env, param_flows, pads, scope, summaries, suffix_index,
 enum_variants, None)
}

#[allow(clippy::too_many_arguments)]
fn eval_expr_inner(
    expr: &Expr,
    env: &BTreeMap<String, FlowVal>,
    param_flows: &mut [ParamFlow],
    pads: &mut DomainPadTracker,
    scope: &[String],
    summaries: &BTreeMap<String, FunctionFlowSummary>,
    suffix_index: &BTreeMap<String, Option<String>>,
    enum_variants: &BTreeSet<String>,
    mod_ctx: Option<i64>,
) -> FlowVal {
    match expr {
        Expr::InlineSample(inner) => {
            let iv = eval_expr(
                &inner.node,
                env,
                param_flows,
                pads,
                scope,
                summaries,
                suffix_index,
                enum_variants,
            );
            pads.invalidate(&iv.deferred_pads);
            FlowVal {
                random: true,
                ..FlowVal::default()
            }
        }
        Expr::Ident(name) => env.get(name).cloned().unwrap_or_default(),
        Expr::Unary { op, expr: inner } => {
            let mut v = clear_deferred(
                eval_expr(
                    &inner.node,
                    env,
                    param_flows,
                    pads,
                    scope,
                    summaries,
                    suffix_index,
                    enum_variants,
                ),
                pads,
            );
            v.ct_params.clear();
            let mut out = if matches!(op, UnaryOp::Neg | UnaryOp::BitNot) {
                v
            } else {
                v.without_aliases()
            };
            if out.params.is_empty() && !out.random && out.deferred_pads.is_empty() {
                out.const_key = canonical_pad_const_key(expr)
                    .or_else(|| out.const_key.as_deref().and_then(|k| fold_pad_const_unary(*op, k)));
            } else {
                out.const_key = None;
            }
            out
        }
        Expr::Card(inner) | Expr::Prob(inner) => {
            let mut v = clear_deferred(
                eval_expr(
                    &inner.node,
                    env,
                    param_flows,
                    pads,
                    scope,
                    summaries,
                    suffix_index,
                    enum_variants,
                ),
                pads,
            )
            .without_aliases();
            v.ct_params.clear();
            v
        }
        Expr::Binary { op, lhs, rhs } => {
            let child_mod = match op {
                BinOp::Mod => eval_const_int(&rhs.node).filter(|&q| q >= 2),
                BinOp::Add | BinOp::Sub => mod_ctx,
                _ => None,
            };
            let lv = eval_expr_inner(
                &lhs.node,
                env,
                param_flows,
                pads,
                scope,
                summaries,
                suffix_index,
                enum_variants,
                child_mod,
            );
            let rv = eval_expr_inner(
                &rhs.node,
                env,
                param_flows,
                pads,
                scope,
                summaries,
                suffix_index,
                enum_variants,
                None,
            );
            if matches!(op, BinOp::Xor) {
                return eval_xor_pair(&lv, &rv, param_flows, pads, "xor");
            }
            if matches!(op, BinOp::Concat) {
                let mut out = lv.union(&rv).without_aliases();
                out.ct_params.clear();
                return out;
            }
            let lv = clear_deferred(lv, pads);
            let rv = clear_deferred(rv, pads);
            let is_add_mask = matches!(op, BinOp::Add | BinOp::Sub)
                && !expr_is_multiplicative(&lhs.node)
                && !expr_is_multiplicative(&rhs.node);
            if is_add_mask {
                let lc = eval_const_int(&lhs.node);
                let rc = eval_const_int(&rhs.node);
                let shift_l = match (op, rc) {
                    (BinOp::Add, Some(c)) => extract_mod_shift_ct(&lv.ct_params, c, true),
                    (BinOp::Sub, Some(c)) => extract_mod_shift_ct(&lv.ct_params, c, false),
                    _ => BTreeMap::new(),
                };
                let shift_r = match (op, lc) {
                    (BinOp::Add, Some(c)) => extract_mod_shift_ct(&rv.ct_params, c, true),
                    _ => BTreeMap::new(),
                };
                let (l_is_ct_of_r, r_is_ct_of_l) = match op {
                    BinOp::Add => (
                        ct_params_match(&lv.ct_params, &rv.mask_params, |o| {
                            matches!(o, CtOrigin::Sub | CtOrigin::ModSub(_))
                        }),
                        ct_params_match(&rv.ct_params, &lv.mask_params, |o| {
                            matches!(o, CtOrigin::Sub | CtOrigin::ModSub(_))
                        }),
                    ),
                    _ => (
                        ct_params_match(&lv.ct_params, &rv.mask_params, |o| {
                            matches!(o, CtOrigin::Add | CtOrigin::ModAdd(_))
                        }),
                        false,
                    ),
                };
                if shift_l.is_empty() && !l_is_ct_of_r && !r_is_ct_of_l {
                    mark_params_with_sink(
                        &lv,
                        param_flows,
                        pads,
                        true,
                        false,
                        Some("additive mask"),
                    );
                }
                if shift_r.is_empty() && !l_is_ct_of_r && !r_is_ct_of_l {
                    mark_params_with_sink(
                        &rv,
                        param_flows,
                        pads,
                        true,
                        false,
                        Some("additive mask"),
                    );
                }
                let mut out = lv.union(&rv).without_aliases();
                out.ct_params.clear();
                if !shift_l.is_empty() {
                    out.ct_params = shift_l;
                } else if !shift_r.is_empty() {
                    out.ct_params = shift_r;
                } else if !l_is_ct_of_r && !r_is_ct_of_l {
                    match op {
                        BinOp::Add => {
                            let orig = mod_ctx
                                .filter(|&q| q >= 2)
                                .map(CtOrigin::ModAdd)
                                .unwrap_or(CtOrigin::Add);
                            for &p in lv.mask_params.iter().chain(rv.mask_params.iter()) {
                                out.ct_params.entry(p).or_default().insert(orig);
                            }
                        }
                        _ => {
                            let orig = mod_ctx
                                .filter(|&q| q >= 2)
                                .map(CtOrigin::ModSub)
                                .unwrap_or(CtOrigin::Sub);
                            for &p in &rv.mask_params {
                                out.ct_params.entry(p).or_default().insert(orig);
                            }
                        }
                    }
                }
                if out.params.is_empty() && !out.random && out.deferred_pads.is_empty() {
                    out.const_key = canonical_pad_const_key(expr).or_else(|| {
                        match (lv.const_key.as_deref(), rv.const_key.as_deref()) {
                            (Some(lk), Some(rk)) => fold_pad_const_binary(*op, lk, rk),
                            _ => None,
                        }
                    });
                }
                return out;
            }
            let mut out = lv.union(&rv).without_aliases();
            let preserve_mod_ct = matches!(op, BinOp::Mod)
                && matches!(
                    lhs.node,
                    Expr::Binary {
                        op: BinOp::Add | BinOp::Sub,
                        ..
                    }
                )
                && eval_const_int(&rhs.node).is_some_and(|q| q >= 2);
            if !preserve_mod_ct {
                out.ct_params.clear();
            }
            if out.params.is_empty() && !out.random && out.deferred_pads.is_empty() {
                out.const_key = canonical_pad_const_key(expr).or_else(|| {
                    match (lv.const_key.as_deref(), rv.const_key.as_deref()) {
                        (Some(lk), Some(rk)) => fold_pad_const_binary(*op, lk, rk),
                        _ => None,
                    }
                });
            }
            out
        }
        Expr::Call {
            callee,
            using,
            args,
        } => {
            for (_, e) in using {
                let uv =
                    eval_expr(&e.node, env, param_flows, pads, scope, summaries, suffix_index, enum_variants);
                pads.invalidate(&uv.deferred_pads);
            }
            let mut out = if let Some(path) = expr_path(&callee.node) {
                eval_call(
                    &callee.node,
                    &path,
                    args,
                    env,
                    param_flows,
                    pads,
                    scope,
                    summaries,
                    suffix_index,
                    enum_variants,
                )
            } else {
                let cv = eval_expr(
                    &callee.node,
                    env,
                    param_flows,
                    pads,
                    scope,
                    summaries,
                    suffix_index,
                    enum_variants,
                );
                pads.invalidate(&cv.deferred_pads);
                let mut out = FlowVal::default();
                for a in args {
                    let av = clear_deferred(
                        eval_expr(
                            &a.value.node,
                            env,
                            param_flows,
                            pads,
                            scope,
                            summaries,
                            suffix_index,
                            enum_variants,
                        ),
                        pads,
                    );
                    out.union_assign(&av);
                }
                out
            };
            if out.params.is_empty() && !out.random && out.const_key.is_none() {
                out.const_key = canonical_pad_const_key(expr);
            }
            out
        }
        Expr::Field { base, field } => {
            let bv = clear_deferred(
                eval_expr(
                    &base.node,
                    env,
                    param_flows,
                    pads,
                    scope,
                    summaries,
                    suffix_index,
                    enum_variants,
                ),
                pads,
            );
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
            let bv = clear_deferred(
                eval_expr(
                    &base.node,
                    env,
                    param_flows,
                    pads,
                    scope,
                    summaries,
                    suffix_index,
                    enum_variants,
                ),
                pads,
            );
            let iv = clear_deferred(
                eval_expr(
                    &index.node,
                    env,
                    param_flows,
                    pads,
                    scope,
                    summaries,
                    suffix_index,
                    enum_variants,
                ),
                pads,
            );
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
            let mut v = clear_deferred(
                eval_expr(
                    &base.node,
                    env,
                    param_flows,
                    pads,
                    scope,
                    summaries,
                    suffix_index,
                    enum_variants,
                ),
                pads,
            );
            if let Some(s) = start {
                v.union_assign(&clear_deferred(
                    eval_expr(
                        &s.node,
                        env,
                        param_flows,
                        pads,
                        scope,
                        summaries,
                        suffix_index,
                        enum_variants,
                    ),
                    pads,
                ));
            }
            if let Some(e) = end {
                v.union_assign(&clear_deferred(
                    eval_expr(
                        &e.node,
                        env,
                        param_flows,
                        pads,
                        scope,
                        summaries,
                        suffix_index,
                        enum_variants,
                    ),
                    pads,
                ));
            }
            v.without_aliases()
        }
        Expr::Range { start, end, .. } => {
            let sv = clear_deferred(
                eval_expr(
                    &start.node,
                    env,
                    param_flows,
                    pads,
                    scope,
                    summaries,
                    suffix_index,
                    enum_variants,
                ),
                pads,
            );
            let ev = clear_deferred(
                eval_expr(
                    &end.node,
                    env,
                    param_flows,
                    pads,
                    scope,
                    summaries,
                    suffix_index,
                    enum_variants,
                ),
                pads,
            );
            sv.union(&ev).without_aliases()
        }
        Expr::Tuple(xs) | Expr::List(xs) => {
            let mut v = FlowVal::default();
            let mut elem_aliases = Vec::with_capacity(xs.len());
            for x in xs {
                let ev = clear_deferred(
                    eval_expr(
                        &x.node,
                        env,
                        param_flows,
                        pads,
                        scope,
                        summaries,
                        suffix_index,
                        enum_variants,
                    ),
                    pads,
                );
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
                v.union_assign(&clear_deferred(
                    eval_expr(
                        &x.node,
                        env,
                        param_flows,
                        pads,
                        scope,
                        summaries,
                        suffix_index,
                        enum_variants,
                    ),
                    pads,
                ));
            }
            v.without_aliases()
        }
        Expr::Map(entries) => {
            let mut v = FlowVal::default();
            for (k, val) in entries {
                v.union_assign(&clear_deferred(
                    eval_expr(
                        &k.node,
                        env,
                        param_flows,
                        pads,
                        scope,
                        summaries,
                        suffix_index,
                        enum_variants,
                    ),
                    pads,
                ));
                v.union_assign(&clear_deferred(
                    eval_expr(
                        &val.node,
                        env,
                        param_flows,
                        pads,
                        scope,
                        summaries,
                        suffix_index,
                        enum_variants,
                    ),
                    pads,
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
            let mut v = clear_deferred(
                eval_expr(
                    &iter.node,
                    env,
                    param_flows,
                    pads,
                    scope,
                    summaries,
                    suffix_index,
                    enum_variants,
                ),
                pads,
            );
            v.union_assign(&clear_deferred(
                eval_expr(
                    &elem.node,
                    env,
                    param_flows,
                    pads,
                    scope,
                    summaries,
                    suffix_index,
                    enum_variants,
                ),
                pads,
            ));
            if let Some(f) = filter {
                v.union_assign(&clear_deferred(
                    eval_expr(
                        &f.node,
                        env,
                        param_flows,
                        pads,
                        scope,
                        summaries,
                        suffix_index,
                        enum_variants,
                    ),
                    pads,
                ));
            }
            v.without_aliases()
        }
        Expr::Lambda { body, .. } => match body {
            LambdaBody::Expr(e) => clear_deferred(
                eval_expr(
                    &e.node,
                    env,
                    param_flows,
                    pads,
                    scope,
                    summaries,
                    suffix_index,
                    enum_variants,
                ),
                pads,
            ),
            LambdaBody::Block(stmts) => {
                let mut env2 = env.clone();
                let mut out = FlowVal::default();
                eval_stmts(
                    stmts,
                    &mut env2,
                    param_flows,
                    pads,
                    &mut out,
                    scope,
                    summaries,
                    suffix_index,
                    enum_variants,
                );
                clear_deferred(out, pads)
            }
        },
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            let cv =
                eval_expr(&cond.node, env, param_flows, pads, scope, summaries, suffix_index, enum_variants);
            pads.invalidate(&cv.deferred_pads);
            match eval_const_bool(&cond.node) {
                Some(true) => eval_expr(
                    &then_expr.node,
                    env,
                    param_flows,
                    pads,
                    scope,
                    summaries,
                    suffix_index,
                    enum_variants,
                ),
                Some(false) => eval_expr(
                    &else_expr.node,
                    env,
                    param_flows,
                    pads,
                    scope,
                    summaries,
                    suffix_index,
                    enum_variants,
                ),
                None => {
                    let mut then_flows = param_flows.to_vec();
                    let mut then_pads = pads.clone();
                    let tv = eval_expr(
                        &then_expr.node,
                        env,
                        &mut then_flows,
                        &mut then_pads,
                        scope,
                        summaries,
                        suffix_index,
                        enum_variants,
                    );
                    let mut else_flows = param_flows.to_vec();
                    let mut else_pads = pads.clone();
                    else_pads.next_id = then_pads.next_id;
                    let ev = eval_expr(
                        &else_expr.node,
                        env,
                        &mut else_flows,
                        &mut else_pads,
                        scope,
                        summaries,
                        suffix_index,
                        enum_variants,
                    );
                    merge_param_flows(param_flows, &[then_flows, else_flows]);
                    pads.merge_branches(&[then_pads, else_pads]);
                    tv.union(&ev)
                }
            }
        }
        Expr::Realizes { proto, func } => {
            let pv = clear_deferred(
                eval_expr(
                    &proto.node,
                    env,
                    param_flows,
                    pads,
                    scope,
                    summaries,
                    suffix_index,
                    enum_variants,
                ),
                pads,
            );
            let fv = clear_deferred(
                eval_expr(
                    &func.node,
                    env,
                    param_flows,
                    pads,
                    scope,
                    summaries,
                    suffix_index,
                    enum_variants,
                ),
                pads,
            );
            pv.union(&fv).without_aliases()
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            let mut v = clear_deferred(
                eval_expr(
                    &construction.node,
                    env,
                    param_flows,
                    pads,
                    scope,
                    summaries,
                    suffix_index,
                    enum_variants,
                ),
                pads,
            );
            v.union_assign(&clear_deferred(
                eval_expr(
                    &ideal.node,
                    env,
                    param_flows,
                    pads,
                    scope,
                    summaries,
                    suffix_index,
                    enum_variants,
                ),
                pads,
            ));
            if let Some(s) = simulator {
                v.union_assign(&clear_deferred(
                    eval_expr(
                        &s.node,
                        env,
                        param_flows,
                        pads,
                        scope,
                        summaries,
                        suffix_index,
                        enum_variants,
                    ),
                    pads,
                ));
            }
            v.without_aliases()
        }
        _ => FlowVal {
            const_key: canonical_pad_const_key(expr),
            ..FlowVal::default()
        },
    }
}

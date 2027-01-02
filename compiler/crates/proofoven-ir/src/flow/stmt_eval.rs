use super::expr_eval::eval_expr;
use super::types::{merge_elem_uses, DomainPadTracker, FlowVal, FunctionFlowSummary, ParamFlow};
use proofoven_syntax::{BinOp, Expr, Pattern, Span, Spanned, Stmt, UnaryOp};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn eval_const_int(expr: &Expr) -> Option<i64> {
    match expr {
        Expr::Int(n) => i64::try_from(*n).ok(),
        Expr::BigInt(s) => s.parse::<i64>().ok(),
        Expr::Unary {
            op: UnaryOp::Neg,
            expr,
        } => eval_const_int(&expr.node)?.checked_neg(),
        Expr::Binary { op, lhs, rhs } => {
            let l = eval_const_int(&lhs.node)?;
            let r = eval_const_int(&rhs.node)?;
            match op {
                BinOp::Add => l.checked_add(r),
                BinOp::Sub => l.checked_sub(r),
                BinOp::Mul => l.checked_mul(r),
                BinOp::Div if r != 0 => l.checked_div(r),
                BinOp::Mod if r != 0 => l.checked_rem(r),
                _ => None,
            }
        }
        _ => None,
    }
}

pub(super) fn eval_const_bool(expr: &Expr) -> Option<bool> {
    match expr {
        Expr::Bool(b) => Some(*b),
        Expr::Unary {
            op: UnaryOp::Not,
            expr,
        } => eval_const_bool(&expr.node).map(|b| !b),
        Expr::Binary { op, lhs, rhs } => match op {
            BinOp::And => match (eval_const_bool(&lhs.node), eval_const_bool(&rhs.node)) {
                (Some(false), _) | (_, Some(false)) => Some(false),
                (Some(a), Some(b)) => Some(a && b),
                _ => None,
            },
            BinOp::Or => match (eval_const_bool(&lhs.node), eval_const_bool(&rhs.node)) {
                (Some(true), _) | (_, Some(true)) => Some(true),
                (Some(a), Some(b)) => Some(a || b),
                _ => None,
            },
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let l = eval_const_int(&lhs.node)?;
                let r = eval_const_int(&rhs.node)?;
                Some(match op {
                    BinOp::Eq => l == r,
                    BinOp::Ne => l != r,
                    BinOp::Lt => l < r,
                    BinOp::Le => l <= r,
                    BinOp::Gt => l > r,
                    BinOp::Ge => l >= r,
                    _ => false,
                })
            }
            _ => None,
        },
        _ => None,
    }
}

fn static_for_trip_count(iter: &Expr) -> Option<usize> {
    match iter {
        Expr::Range {
            start,
            end,
            inclusive,
        } => {
            let s = eval_const_int(&start.node)?;
            let e = eval_const_int(&end.node)?;
            let diff = e.checked_sub(s)?;
            if *inclusive {
                if diff < 0 {
                    Some(0)
                } else {
                    usize::try_from(diff.checked_add(1)?).ok()
                }
            } else if diff <= 0 {
                Some(0)
            } else {
                usize::try_from(diff).ok()
            }
        }
        Expr::List(xs) | Expr::Tuple(xs) | Expr::Set(xs) => Some(xs.len()),
        Expr::Map(xs) => Some(xs.len()),
        _ => None,
    }
}

pub(super) fn merge_param_flows(dst: &mut [ParamFlow], branches: &[Vec<ParamFlow>]) {
    for (i, pf) in dst.iter_mut().enumerate() {
        let mut max_mask_cnt = pf.mask_use_count;
        let mut max_nonce_cnt = pf.nonce_use_count;
        for br in branches {
            if let Some(bp) = br.get(i) {
                pf.flows_to_output |= bp.flows_to_output;
                pf.used_in_mask |= bp.used_in_mask;
                pf.used_as_nonce |= bp.used_as_nonce;
                max_mask_cnt = max_mask_cnt.max(bp.mask_use_count);
                max_nonce_cnt = max_nonce_cnt.max(bp.nonce_use_count);
                merge_elem_uses(&mut pf.mask_elem_uses, &bp.mask_elem_uses);
                merge_elem_uses(&mut pf.nonce_elem_uses, &bp.nonce_elem_uses);
                if pf.policy_override.is_none() {
                    pf.policy_override = bp.policy_override;
                }
                if pf.mask_sink.is_none() {
                    pf.mask_sink = bp.mask_sink.clone();
                }
                if pf.nonce_sink.is_none() {
                    pf.nonce_sink = bp.nonce_sink.clone();
                }
            }
        }
        pf.mask_use_count = max_mask_cnt;
        pf.nonce_use_count = max_nonce_cnt;
    }
}

fn pattern_is_irrefutable_simple(pat: &Pattern, enum_variants: &BTreeSet<String>) -> bool {
    match pat {
        Pattern::Wildcard => true,
        Pattern::Ident(s) => {
            !enum_variants.contains(s) && !s.chars().next().is_some_and(|c| c.is_ascii_uppercase())
        }
        Pattern::Tuple(ps) => ps.iter().all(|p| pattern_is_irrefutable_simple(p, enum_variants)),
        _ => false,
    }
}

fn stmts_definitely_exit(stmts: &[Spanned<Stmt>], enum_variants: &BTreeSet<String>) -> bool {
    stmts.iter().any(|s| match &s.node {
        Stmt::Return(_) | Stmt::Abort(_) | Stmt::Break(_) | Stmt::Continue => true,
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => match eval_const_bool(&cond.node) {
            Some(true) => stmts_definitely_exit(then_branch, enum_variants),
            Some(false) => else_branch.as_deref().is_some_and(|b| stmts_definitely_exit(b, enum_variants)),
            None => {
                stmts_definitely_exit(then_branch, enum_variants)
                    && else_branch.as_deref().is_some_and(|b| stmts_definitely_exit(b, enum_variants))
            }
        },
        Stmt::Match { arms, .. } => {
            !arms.is_empty()
                && arms.iter().any(|(pat, _)| pattern_is_irrefutable_simple(pat, enum_variants))
                && arms.iter().all(|(_, body)| stmts_definitely_exit(body, enum_variants))
        }
        _ => false,
    })
}

#[allow(clippy::too_many_arguments)]
pub(super) fn eval_stmts(
    stmts: &[Spanned<Stmt>],
    env: &mut BTreeMap<String, FlowVal>,
    param_flows: &mut [ParamFlow],
    pads: &mut DomainPadTracker,
    output: &mut FlowVal,
    scope: &[String],
    summaries: &BTreeMap<String, FunctionFlowSummary>,
    suffix_index: &BTreeMap<String, Option<String>>,
    enum_variants: &BTreeSet<String>,
) {
    for idx in 0..stmts.len() {
        let s = &stmts[idx];
        if matches!(
            s.node,
            Stmt::Return(_) | Stmt::Abort(_) | Stmt::Break(_) | Stmt::Continue
        ) {
            eval_stmt(
                &s.node,
                s.span,
                env,
                param_flows,
                pads,
                output,
                scope,
                summaries,
                suffix_index,
                enum_variants,
            );
            break;
        }
        if let Stmt::If {
            cond,
            then_branch,
            else_branch,
        } = &s.node
        {
            if eval_const_bool(&cond.node).is_none() && idx + 1 < stmts.len() {
                let then_exits = stmts_definitely_exit(then_branch, enum_variants);
                let else_exits = else_branch.as_deref().is_some_and(|b| stmts_definitely_exit(b, enum_variants));
                if then_exits || else_exits {
                    let cv = eval_expr(
                        &cond.node,
                        env,
                        param_flows,
                        pads,
                        scope,
                        summaries,
                        suffix_index,
                        enum_variants,
                    );
                    pads.invalidate(&cv.deferred_pads);
                    let tail = &stmts[idx + 1..];

                    let mut then_env = env.clone();
                    let mut then_flows = param_flows.to_vec();
                    let mut then_pads = pads.clone();
                    eval_stmts(
                        then_branch,
                        &mut then_env,
                        &mut then_flows,
                        &mut then_pads,
                        output,
                        scope,
                        summaries,
                        suffix_index,
                        enum_variants,
                    );
                    if !then_exits {
                        eval_stmts(
                            tail,
                            &mut then_env,
                            &mut then_flows,
                            &mut then_pads,
                            output,
                            scope,
                            summaries,
                            suffix_index,
                            enum_variants,
                        );
                    }

                    let mut else_env = env.clone();
                    let mut else_flows = param_flows.to_vec();
                    let mut else_pads = pads.clone();
                    else_pads.next_id = then_pads.next_id;
                    if let Some(eb) = else_branch {
                        eval_stmts(
                            eb,
                            &mut else_env,
                            &mut else_flows,
                            &mut else_pads,
                            output,
                            scope,
                            summaries,
                            suffix_index,
                            enum_variants,
                        );
                    }
                    if !else_exits {
                        eval_stmts(
                            tail,
                            &mut else_env,
                            &mut else_flows,
                            &mut else_pads,
                            output,
                            scope,
                            summaries,
                            suffix_index,
                            enum_variants,
                        );
                    }

                    merge_param_flows(param_flows, &[then_flows, else_flows]);
                    pads.merge_branches(&[then_pads, else_pads]);
                    *env = merge_envs(&then_env, &else_env);
                    break;
                }
            }
        }
        eval_stmt(
            &s.node,
            s.span,
            env,
            param_flows,
            pads,
            output,
            scope,
            summaries,
            suffix_index,
            enum_variants,
        );
    }
}

fn bind_pattern(pat: &Pattern, val: &FlowVal, env: &mut BTreeMap<String, FlowVal>) {
    match pat {
        Pattern::Ident(name) if name != "_" => {
            env.insert(name.clone(), val.clone());
        }
        Pattern::Tuple(ps) => {
            let has_tuple_aliases = val.tuple_alias_params.len() == ps.len();
            for (i, p) in ps.iter().enumerate() {
                let mut elem_val = val.clone();
                if has_tuple_aliases {
                    elem_val.alias_params = val.tuple_alias_params[i].clone();
                    elem_val.mask_params.extend(elem_val.alias_params.iter().copied());
                    elem_val.tuple_alias_params.clear();
                    elem_val.elem_access = None;
                } else {
                    elem_val.alias_params.clear();
                    elem_val.tuple_alias_params.clear();
                    elem_val.elem_access = None;
                }
                bind_pattern(p, &elem_val, env);
            }
        }
        Pattern::Constructor { args: ps, .. } => {
            let elem_val = val.clone().without_aliases();
            for p in ps {
                bind_pattern(p, &elem_val, env);
            }
        }
        Pattern::Index { base, .. }
        | Pattern::Field { base, .. }
        | Pattern::Place { root: base, .. } => {
            // Assignment mutates a container; conservatively taint the base binding.
            if let Some(prev) = env.get(base).cloned() {
                env.insert(base.clone(), prev.union(val).without_aliases());
            } else {
                env.insert(base.clone(), val.clone().without_aliases());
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
    pads: &mut DomainPadTracker,
    output: &mut FlowVal,
    scope: &[String],
    summaries: &BTreeMap<String, FunctionFlowSummary>,
    suffix_index: &BTreeMap<String, Option<String>>,
    enum_variants: &BTreeSet<String>,
) {
    match stmt {
        Stmt::Assign { pattern, value, .. } => {
            let mut val = eval_expr(
                &value.node,
                env,
                param_flows,
                pads,
                scope,
                summaries,
                suffix_index,
                enum_variants,
            );
            if !matches!(pattern, Pattern::Ident(n) if n != "_") {
                pads.invalidate(&val.deferred_pads);
                val.deferred_pads.clear();
            }
            bind_pattern(pattern, &val, env);
        }
        Stmt::Sample { pattern, dist, .. } => {
            let mut val = eval_expr(
                &dist.node,
                env,
                param_flows,
                pads,
                scope,
                summaries,
                suffix_index,
                enum_variants,
            );
            pads.invalidate(&val.deferred_pads);
            val.deferred_pads.clear();
            val.random = true;
            bind_pattern(pattern, &val, env);
        }
        Stmt::Recv {
            pattern, source, ..
        } => {
            let mut val = eval_expr(
                &source.node,
                env,
                param_flows,
                pads,
                scope,
                summaries,
                suffix_index,
                enum_variants,
            );
            pads.invalidate(&val.deferred_pads);
            val.deferred_pads.clear();
            bind_pattern(pattern, &val, env);
        }
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            let v = eval_expr(
                &cond.node,
                env,
                param_flows,
                pads,
                scope,
                summaries,
                suffix_index,
                enum_variants,
            );
            pads.invalidate(&v.deferred_pads);
        }
        Stmt::Print(xs) | Stmt::Log(xs) => {
            for x in xs {
                let v = eval_expr(
                    &x.node,
                    env,
                    param_flows,
                    pads,
                    scope,
                    summaries,
                    suffix_index,
                    enum_variants,
                );
                pads.invalidate(&v.deferred_pads);
            }
        }
        Stmt::Output(e) | Stmt::Yield(e) => {
            let v = eval_expr(
                &e.node,
                env,
                param_flows,
                pads,
                scope,
                summaries,
                suffix_index,
                enum_variants,
            );
            pads.invalidate(&v.deferred_pads);
            output.union_assign(&v);
        }
        Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
            let v = eval_expr(
                &msg.node,
                env,
                param_flows,
                pads,
                scope,
                summaries,
                suffix_index,
                enum_variants,
            );
            pads.invalidate(&v.deferred_pads);
        }
        Stmt::Leak(args) | Stmt::Plot { args } => {
            for a in args {
                let v = eval_expr(
                    &a.value.node,
                    env,
                    param_flows,
                    pads,
                    scope,
                    summaries,
                    suffix_index,
                    enum_variants,
                );
                pads.invalidate(&v.deferred_pads);
            }
        }
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
            let v = eval_expr(
                &e.node,
                env,
                param_flows,
                pads,
                scope,
                summaries,
                suffix_index,
                enum_variants,
            );
            pads.invalidate(&v.deferred_pads);
            output.union_assign(&v);
        }
        Stmt::For {
            var, iter, body, ..
        } => {
            let mut it = eval_expr(
                &iter.node,
                env,
                param_flows,
                pads,
                scope,
                summaries,
                suffix_index,
                enum_variants,
            );
            pads.invalidate(&it.deferred_pads);
            it.deferred_pads.clear();
            let trips = static_for_trip_count(&iter.node);
            if trips == Some(0) {
                return;
            }
            bind_pattern(var, &it, env);
            let iters = if trips == Some(1) { 1 } else { 2 };
            for _ in 0..iters {
                eval_stmts(
                    body,
                    env,
                    param_flows,
                    pads,
                    output,
                    scope,
                    summaries,
                    suffix_index,
                    enum_variants,
                );
            }
        }
        Stmt::While {
            cond,
            expected_iters,
            body,
        } => {
            let cv = eval_expr(
                &cond.node,
                env,
                param_flows,
                pads,
                scope,
                summaries,
                suffix_index,
                enum_variants,
            );
            pads.invalidate(&cv.deferred_pads);
            if let Some(it) = expected_iters {
                let iv = eval_expr(
                    &it.node,
                    env,
                    param_flows,
                    pads,
                    scope,
                    summaries,
                    suffix_index,
                    enum_variants,
                );
                pads.invalidate(&iv.deferred_pads);
            }
            if eval_const_bool(&cond.node) == Some(false) {
                return;
            }
            for _ in 0..2 {
                eval_stmts(
                    body,
                    env,
                    param_flows,
                    pads,
                    output,
                    scope,
                    summaries,
                    suffix_index,
                    enum_variants,
                );
            }
        }
        Stmt::Loop { body } => {
            for _ in 0..2 {
                eval_stmts(
                    body,
                    env,
                    param_flows,
                    pads,
                    output,
                    scope,
                    summaries,
                    suffix_index,
                    enum_variants,
                );
            }
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let cv = eval_expr(
                &cond.node,
                env,
                param_flows,
                pads,
                scope,
                summaries,
                suffix_index,
                enum_variants,
            );
            pads.invalidate(&cv.deferred_pads);
            match eval_const_bool(&cond.node) {
                Some(true) => {
                    eval_stmts(
                        then_branch,
                        env,
                        param_flows,
                        pads,
                        output,
                        scope,
                        summaries,
                        suffix_index,
                        enum_variants,
                    );
                }
                Some(false) => {
                    if let Some(eb) = else_branch {
                        eval_stmts(
                            eb,
                            env,
                            param_flows,
                            pads,
                            output,
                            scope,
                            summaries,
                            suffix_index,
                            enum_variants,
                        );
                    }
                }
                None => {
                    let mut then_env = env.clone();
                    let mut then_flows = param_flows.to_vec();
                    let mut then_pads = pads.clone();
                    eval_stmts(
                        then_branch,
                        &mut then_env,
                        &mut then_flows,
                        &mut then_pads,
                        output,
                        scope,
                        summaries,
                        suffix_index,
                        enum_variants,
                    );
                    let mut else_env = env.clone();
                    let mut else_flows = param_flows.to_vec();
                    let mut else_pads = pads.clone();
                    else_pads.next_id = then_pads.next_id;
                    if let Some(eb) = else_branch {
                        eval_stmts(
                            eb,
                            &mut else_env,
                            &mut else_flows,
                            &mut else_pads,
                            output,
                            scope,
                            summaries,
                            suffix_index,
                            enum_variants,
                        );
                    }
                    merge_param_flows(param_flows, &[then_flows, else_flows]);
                    pads.merge_branches(&[then_pads, else_pads]);
                    *env = merge_envs(&then_env, &else_env);
                }
            }
        }
        Stmt::Match { scrutinee, arms } => {
            let mut sv = eval_expr(
                &scrutinee.node,
                env,
                param_flows,
                pads,
                scope,
                summaries,
                suffix_index,
                enum_variants,
            );
            pads.invalidate(&sv.deferred_pads);
            sv.deferred_pads.clear();
            let mut merged: Option<BTreeMap<String, FlowVal>> = None;
            let mut arm_flows = Vec::with_capacity(arms.len());
            let mut arm_pads = Vec::with_capacity(arms.len());
            let mut next_pad_id = pads.next_id;
            for (pat, body) in arms {
                let mut arm_env = env.clone();
                let mut af = param_flows.to_vec();
                let mut ap = pads.clone();
                ap.next_id = next_pad_id;
                bind_pattern(pat, &sv, &mut arm_env);
                eval_stmts(
                    body,
                    &mut arm_env,
                    &mut af,
                    &mut ap,
                    output,
                    scope,
                    summaries,
                    suffix_index,
                    enum_variants,
                );
                next_pad_id = ap.next_id;
                arm_flows.push(af);
                arm_pads.push(ap);
                merged = Some(match merged {
                    Some(prev) => merge_envs(&prev, &arm_env),
                    None => arm_env,
                });
            }
            if !arm_flows.is_empty() {
                merge_param_flows(param_flows, &arm_flows);
                pads.merge_branches(&arm_pads);
            }
            if let Some(m) = merged {
                *env = merge_envs(env, &m);
            }
        }
        Stmt::Expr(e) | Stmt::StepRound { round: e } => {
            let v = eval_expr(
                &e.node,
                env,
                param_flows,
                pads,
                scope,
                summaries,
                suffix_index,
                enum_variants,
            );
            pads.invalidate(&v.deferred_pads);
        }
        Stmt::Time { expr, iters, .. } => {
            let v = eval_expr(
                &expr.node,
                env,
                param_flows,
                pads,
                scope,
                summaries,
                suffix_index,
                enum_variants,
            );
            pads.invalidate(&v.deferred_pads);
            if let Some(it) = iters {
                let iv = eval_expr(
                    &it.node,
                    env,
                    param_flows,
                    pads,
                    scope,
                    summaries,
                    suffix_index,
                    enum_variants,
                );
                pads.invalidate(&iv.deferred_pads);
            }
        }
        Stmt::BigO { target, vary } => {
            let tv = eval_expr(
                &target.node,
                env,
                param_flows,
                pads,
                scope,
                summaries,
                suffix_index,
                enum_variants,
            );
            pads.invalidate(&tv.deferred_pads);
            for (_, e) in vary {
                let ev = eval_expr(
                    &e.node,
                    env,
                    param_flows,
                    pads,
                    scope,
                    summaries,
                    suffix_index,
                    enum_variants,
                );
                pads.invalidate(&ev.deferred_pads);
            }
        }
        _ => {
            let _ = span;
        }
    }
}

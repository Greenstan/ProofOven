//! Constraint expression classification, arithmetic/range collection, and dependency expansion.

use super::ast_utils::{callee_name, canonical_expr_key, collect_expr_refs};
use super::field_fp::{eval_const_bigint, fp_norm};
use super::fn_constraints::{
    user_fn_constrained_param_indices, user_fn_range_bounded_param_indices,
};
use super::fp_eval::substitute_expr_locals;
use super::range_helpers::{
    extract_upper_bound_expr, is_dof_reducing_equation, looks_like_range_fn,
};
use super::witness_synth::is_tautology_constraint;
use num_bigint::BigInt;
use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

/// Unwrap builtin assertion wrappers (`assert(...)`, `require(...)`, `verify(...)`).
/// NEVER unwrap a call whose callee is shadowed by a user-defined function (`Kimi:RT-1-43`).
pub(super) fn unwrap_constraint_call<'a>(
    expr: &'a Expr,
    user_fns: &BTreeMap<String, (Vec<String>, &[Spanned<Stmt>])>,
) -> &'a Expr {
    if let Expr::Call { callee, args, .. } = expr {
        let cname = callee_name(&callee.node).to_ascii_lowercase();
        if !user_fns.contains_key(&cname)
            && matches!(cname.as_str(), "assert" | "require" | "verify")
        {
            if let Some(first) = args.first() {
                return &first.value.node;
            }
        }
    }
    expr
}

pub(super) fn is_pure_range_constraint(expr: &Expr) -> bool {
    match expr {
        Expr::Binary { op, .. } => {
            matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::In)
        }
        Expr::Call { callee, .. } => {
            let cname = callee_name(&callee.node).to_ascii_lowercase();
            cname.contains("range")
                || cname.contains("nonneg")
                || cname.contains("non_neg")
                || cname.contains("check_bound")
        }
        _ => false,
    }
}

pub(super) fn collect_branch_non_taut_eqs(
    constraints: &[&Expr],
    local_exprs: &BTreeMap<String, Expr>,
    local_deps: &BTreeMap<String, BTreeSet<String>>,
    priv_set: &BTreeSet<&str>,
    user_fns: &BTreeMap<String, (Vec<String>, &[Spanned<Stmt>])>,
    prime: &BigInt,
) -> (BTreeSet<String>, BTreeSet<String>, usize) {
    let expanded_deps = expand_dependencies(local_deps);
    let mut eq_keys = BTreeSet::new();
    let mut refs_out = BTreeSet::new();
    let mut priv_eq_keys = BTreeSet::new();
    let mut raw = Vec::new();
    for ce in constraints {
        split_conjuncts(ce, &mut raw);
    }
    for raw_eq in raw {
        let unwrapped = unwrap_constraint_call(raw_eq, user_fns);
        let inlined = substitute_expr_locals(unwrapped, local_exprs, 16);
        if is_tautology_constraint(&inlined, prime) {
            continue;
        }
        if let Expr::Call { callee, args, .. } = &inlined {
            let cname = callee_name(&callee.node);
            if let Some((params, body)) = user_fns.get(&cname.to_ascii_lowercase()) {
                let constrained_idxs =
                    user_fn_constrained_param_indices(params, body, prime, user_fns);
                if constrained_idxs.is_empty() {
                    continue;
                }
                let key = canonical_expr_key(&inlined);
                eq_keys.insert(key.clone());
                let mut has_priv = false;
                for idx in constrained_idxs {
                    if let Some(arg) = args.get(idx) {
                        let mut arefs = BTreeSet::new();
                        collect_expr_refs(&arg.value.node, &mut arefs);
                        for r in arefs {
                            if priv_set.contains(r.as_str())
                                || expanded_deps
                                    .get(&r)
                                    .is_some_and(|ds| ds.iter().any(|d| priv_set.contains(d.as_str())))
                            {
                                has_priv = true;
                            }
                            refs_out.insert(r);
                        }
                    }
                }
                if has_priv && is_dof_reducing_equation(&inlined) && !is_pure_range_constraint(&inlined) {
                    priv_eq_keys.insert(key);
                }
                continue;
            }
        }
        let key = canonical_expr_key(&inlined);
        eq_keys.insert(key.clone());
        let mut erefs = BTreeSet::new();
        collect_expr_refs(raw_eq, &mut erefs);
        collect_expr_refs(&inlined, &mut erefs);
        let has_priv = erefs.iter().any(|r| {
            priv_set.contains(r.as_str())
                || expanded_deps
                    .get(r)
                    .is_some_and(|ds| ds.iter().any(|d| priv_set.contains(d.as_str())))
        });
        if has_priv && is_dof_reducing_equation(&inlined) && !is_pure_range_constraint(&inlined) {
            priv_eq_keys.insert(key);
        }
        refs_out.extend(erefs);
    }
    (eq_keys, refs_out, priv_eq_keys.len())
}

pub(super) fn match_pattern_const_value(pat: &Pattern, val: &BigInt, prime: &BigInt) -> Option<bool> {
    match pat {
        Pattern::Wildcard | Pattern::Ident(_) => Some(true),
        Pattern::Literal(e) => {
            let pv = eval_const_bigint(&e.node)?;
            Some(fp_norm(&pv, prime) == fp_norm(val, prime))
        }
        _ => None,
    }
}


pub(super) fn is_constraint_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Binary { op, .. } => matches!(
            op,
            BinOp::Eq
                | BinOp::Ne
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Gt
                | BinOp::Ge
                | BinOp::In
                | BinOp::And
                | BinOp::Or
                | BinOp::Implies
                | BinOp::Iff
        ),
        Expr::Call { .. } => true,
        Expr::Unary {
            op: UnaryOp::Not, ..
        } => true,
        _ => false,
    }
}

pub(super) fn split_conjuncts<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let Expr::Binary {
        op: BinOp::And,
        lhs,
        rhs,
    } = expr
    {
        split_conjuncts(&lhs.node, out);
        split_conjuncts(&rhs.node, out);
    } else {
        out.push(expr);
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn collect_arith_and_range(
    expr: &Expr,
    user_fns: &BTreeMap<String, (Vec<String>, &[Spanned<Stmt>])>,
    prime: &BigInt,
    explicit_prime: bool,
    in_conjunct_assert: bool,
    arith_vars: &mut BTreeSet<String>,
    add_sub_vars: &mut BTreeSet<String>,
    range_checked_vars: &mut BTreeSet<String>,
) {
    match expr {
        Expr::Binary { op, lhs, rhs } => {
            if matches!(op, BinOp::Add | BinOp::Sub) {
                collect_expr_refs(&lhs.node, add_sub_vars);
                collect_expr_refs(&rhs.node, add_sub_vars);
                collect_expr_refs(&lhs.node, arith_vars);
                collect_expr_refs(&rhs.node, arith_vars);
            } else if matches!(op, BinOp::Mul | BinOp::Div | BinOp::Mod) {
                collect_expr_refs(&lhs.node, arith_vars);
                collect_expr_refs(&rhs.node, arith_vars);
            }
            let child_conjunct = in_conjunct_assert && *op == BinOp::And;
            // Only record non-vacuous upper-bound range checks in unconditional assertion
            // conjuncts (`w < C`, `w <= C`, `w in S`); `extract_upper_bound_expr` enforces
            // explicit-prime `< p` and implicit-prime `<= 2^64` (excluding `p`, `p + 1`),
            // rejecting vacuous `w >= 0`, `w >= 1`, `w < p`, and `w < 10^80` (`DEEP-SLV-10`).
            if in_conjunct_assert
                && matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::In)
            {
                if let Some((var, _)) = extract_upper_bound_expr(expr, prime, explicit_prime) {
                    range_checked_vars.insert(var);
                }
            }
            collect_arith_and_range(
                &lhs.node,
                user_fns,
                prime,
                explicit_prime,
                child_conjunct,
                arith_vars,
                add_sub_vars,
                range_checked_vars,
            );
            collect_arith_and_range(
                &rhs.node,
                user_fns,
                prime,
                explicit_prime,
                child_conjunct,
                arith_vars,
                add_sub_vars,
                range_checked_vars,
            );
        }
        Expr::Unary { expr: inner, .. } => {
            collect_arith_and_range(
                &inner.node,
                user_fns,
                prime,
                explicit_prime,
                false,
                arith_vars,
                add_sub_vars,
                range_checked_vars,
            );
        }
        Expr::Call { callee, args, .. } => {
            let cname = callee_name(&callee.node);
            let lower = cname.to_ascii_lowercase();
            // Do NOT treat user-defined `fn require`/`assert`/`verify` as builtin assertion wrappers
            // (`Kimi:RT-1-43`).
            let is_user_defined = user_fns.contains_key(&lower);
            let is_assert_wrapper =
                !is_user_defined && matches!(lower.as_str(), "assert" | "require" | "verify");
            if in_conjunct_assert && !is_assert_wrapper {
                if let Some((params, body)) = user_fns.get(&lower) {
                    let bounded = user_fn_range_bounded_param_indices(
                        params,
                        body,
                        prime,
                        explicit_prime,
                        user_fns,
                    );
                    for idx in bounded.keys() {
                        if let Some(arg) = args.get(*idx) {
                            collect_expr_refs(&arg.value.node, range_checked_vars);
                        }
                    }
                } else if looks_like_range_fn(&cname) {
                    if let Some(first) = args.first() {
                        collect_expr_refs(&first.value.node, range_checked_vars);
                    }
                }
            }
            for (idx, arg) in args.iter().enumerate() {
                collect_arith_and_range(
                    &arg.value.node,
                    user_fns,
                    prime,
                    explicit_prime,
                    in_conjunct_assert && is_assert_wrapper && idx == 0,
                    arith_vars,
                    add_sub_vars,
                    range_checked_vars,
                );
            }
        }
        Expr::Tuple(es) | Expr::List(es) | Expr::Set(es) => {
            for e in es {
                collect_arith_and_range(
                    &e.node,
                    user_fns,
                    prime,
                    explicit_prime,
                    false,
                    arith_vars,
                    add_sub_vars,
                    range_checked_vars,
                );
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_arith_and_range(
                &cond.node,
                user_fns,
                prime,
                explicit_prime,
                false,
                arith_vars,
                add_sub_vars,
                range_checked_vars,
            );
            collect_arith_and_range(
                &then_expr.node,
                user_fns,
                prime,
                explicit_prime,
                false,
                arith_vars,
                add_sub_vars,
                range_checked_vars,
            );
            collect_arith_and_range(
                &else_expr.node,
                user_fns,
                prime,
                explicit_prime,
                false,
                arith_vars,
                add_sub_vars,
                range_checked_vars,
            );
        }
        _ => {}
    }
}

pub(super) fn expand_dependencies(
    direct: &BTreeMap<String, BTreeSet<String>>,
) -> BTreeMap<String, BTreeSet<String>> {
    let mut expanded = direct.clone();
    for _ in 0..8 {
        let mut changed = false;
        let keys: Vec<String> = expanded.keys().cloned().collect();
        for k in keys {
            let current = expanded.get(&k).cloned().unwrap_or_default();
            let mut next = current.clone();
            for dep in &current {
                if let Some(sub) = expanded.get(dep) {
                    next.extend(sub.iter().cloned());
                }
            }
            if next.len() != current.len() {
                expanded.insert(k, next);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    expanded
}

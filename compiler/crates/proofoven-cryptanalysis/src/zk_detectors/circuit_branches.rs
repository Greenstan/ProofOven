//! Branch-preserving `if`/`else` and `match` collectors for `collect_circuit_info`.

use super::ast_utils::collect_expr_refs;
use super::circuit_collect::collect_circuit_info;
use super::circuit_exprs::{
    collect_arith_and_range, collect_branch_non_taut_eqs, match_pattern_const_value,
    split_conjuncts,
};
use super::field_fp::eval_const_bigint;
use super::fp_eval::substitute_expr_locals;
use super::witness_synth::{eval_const_bool, is_tautology_constraint};
use num_bigint::BigInt;
use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

#[allow(clippy::too_many_arguments)]
pub(super) fn collect_if_stmt<'a>(
    cond: &'a Spanned<Expr>,
    then_branch: &'a [Spanned<Stmt>],
    else_branch: &'a Option<Vec<Spanned<Stmt>>>,
    priv_set: &BTreeSet<&str>,
    user_fns: &BTreeMap<String, (Vec<String>, &[Spanned<Stmt>])>,
    is_bool_return: bool,
    prime: &BigInt,
    explicit_prime: bool,
    local_deps: &mut BTreeMap<String, BTreeSet<String>>,
    local_exprs: &mut BTreeMap<String, Expr>,
    constraint_exprs: &mut Vec<&'a Expr>,
    arith_vars: &mut BTreeSet<String>,
    add_sub_vars: &mut BTreeSet<String>,
    range_checked_vars: &mut BTreeSet<String>,
    branch_constrained_vars: &mut BTreeSet<String>,
    has_branching: &mut bool,
    branch_constraint_groups: &mut Vec<Vec<&'a Expr>>,
    guaranteed_branch_eqs: &mut usize,
) {
    let inlined_cond = substitute_expr_locals(&cond.node, local_exprs, 8);
    // Constant-fold trivial `if true:` / `if false:` (and identically true/false
    // polynomial equalities) without setting `has_branching`.
    match eval_const_bool(&inlined_cond, prime) {
        Some(true) => {
            let mut ignored_range = BTreeSet::new();
            collect_arith_and_range(
                &cond.node,
                user_fns,
                prime,
                explicit_prime,
                false,
                arith_vars,
                add_sub_vars,
                &mut ignored_range,
            );
            collect_circuit_info(
                then_branch,
                priv_set,
                user_fns,
                is_bool_return,
                prime,
                explicit_prime,
                local_deps,
                local_exprs,
                constraint_exprs,
                arith_vars,
                add_sub_vars,
                range_checked_vars,
                branch_constrained_vars,
                has_branching,
                branch_constraint_groups,
                guaranteed_branch_eqs,
            );
            return;
        }
        Some(false) => {
            let mut ignored_range = BTreeSet::new();
            collect_arith_and_range(
                &cond.node,
                user_fns,
                prime,
                explicit_prime,
                false,
                arith_vars,
                add_sub_vars,
                &mut ignored_range,
            );
            if let Some(eb) = else_branch {
                collect_circuit_info(
                    eb,
                    priv_set,
                    user_fns,
                    is_bool_return,
                    prime,
                    explicit_prime,
                    local_deps,
                    local_exprs,
                    constraint_exprs,
                    arith_vars,
                    add_sub_vars,
                    range_checked_vars,
                    branch_constrained_vars,
                    has_branching,
                    branch_constraint_groups,
                    guaranteed_branch_eqs,
                );
            }
            return;
        }
        None => {}
    }

    // Keep mutually exclusive branches separate instead of flattening conjunctively (`AUD-CA-02`).
    *has_branching = true;
    let mut ignored_cond_range = BTreeSet::new();
    collect_arith_and_range(
        &cond.node,
        user_fns,
        prime,
        explicit_prime,
        false,
        arith_vars,
        add_sub_vars,
        &mut ignored_cond_range,
    );

    let mut then_deps = local_deps.clone();
    let mut then_exprs = local_exprs.clone();
    let mut then_constraints = Vec::new();
    let mut then_range = range_checked_vars.clone();
    let mut then_bvars = BTreeSet::new();
    let mut then_groups = Vec::new();
    let mut then_br = false;
    let mut then_guaranteed = 0usize;
    collect_circuit_info(
        then_branch,
        priv_set,
        user_fns,
        is_bool_return,
        prime,
        explicit_prime,
        &mut then_deps,
        &mut then_exprs,
        &mut then_constraints,
        arith_vars,
        add_sub_vars,
        &mut then_range,
        &mut then_bvars,
        &mut then_br,
        &mut then_groups,
        &mut then_guaranteed,
    );
    let (then_eq_keys, mut then_refs, then_priv_eqs) = collect_branch_non_taut_eqs(
        &then_constraints,
        &then_exprs,
        &then_deps,
        priv_set,
        user_fns,
        prime,
    );
    then_refs.extend(then_bvars);
    branch_constraint_groups.push(then_constraints);

    if let Some(eb) = else_branch {
        let mut else_deps = local_deps.clone();
        let mut else_exprs = local_exprs.clone();
        let mut else_constraints = Vec::new();
        let mut else_range = range_checked_vars.clone();
        let mut else_bvars = BTreeSet::new();
        let mut else_groups = Vec::new();
        let mut else_br = false;
        let mut else_guaranteed = 0usize;
        collect_circuit_info(
            eb,
            priv_set,
            user_fns,
            is_bool_return,
            prime,
            explicit_prime,
            &mut else_deps,
            &mut else_exprs,
            &mut else_constraints,
            arith_vars,
            add_sub_vars,
            &mut else_range,
            &mut else_bvars,
            &mut else_br,
            &mut else_groups,
            &mut else_guaranteed,
        );
        let (else_eq_keys, mut else_refs, else_priv_eqs) = collect_branch_non_taut_eqs(
            &else_constraints,
            &else_exprs,
            &else_deps,
            priv_set,
            user_fns,
            prime,
        );
        else_refs.extend(else_bvars);

        // Only condition variables in non-tautological conjuncts that select between
        // differing non-trivial branch constraints are actually constrained.
        if then_eq_keys != else_eq_keys
            && (!then_eq_keys.is_empty() || !else_eq_keys.is_empty())
        {
            let mut cond_conjuncts = Vec::new();
            split_conjuncts(&inlined_cond, &mut cond_conjuncts);
            for cc in cond_conjuncts {
                if !is_tautology_constraint(cc, prime) {
                    collect_expr_refs(cc, branch_constrained_vars);
                }
            }
        }

        // Only variables constrained/range-checked in BOTH branches hold on all paths.
        for v in then_refs.intersection(&else_refs) {
            branch_constrained_vars.insert(v.clone());
        }
        *range_checked_vars = then_range.intersection(&else_range).cloned().collect();
        *guaranteed_branch_eqs +=
            (then_priv_eqs + then_guaranteed).min(else_priv_eqs + else_guaranteed);
        branch_constraint_groups.push(else_constraints);
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn collect_match_stmt<'a>(
    scrutinee: &'a Spanned<Expr>,
    arms: &'a [(Pattern, Vec<Spanned<Stmt>>)],
    priv_set: &BTreeSet<&str>,
    user_fns: &BTreeMap<String, (Vec<String>, &[Spanned<Stmt>])>,
    is_bool_return: bool,
    prime: &BigInt,
    explicit_prime: bool,
    local_deps: &mut BTreeMap<String, BTreeSet<String>>,
    local_exprs: &mut BTreeMap<String, Expr>,
    constraint_exprs: &mut Vec<&'a Expr>,
    arith_vars: &mut BTreeSet<String>,
    add_sub_vars: &mut BTreeSet<String>,
    range_checked_vars: &mut BTreeSet<String>,
    branch_constrained_vars: &mut BTreeSet<String>,
    has_branching: &mut bool,
    branch_constraint_groups: &mut Vec<Vec<&'a Expr>>,
    guaranteed_branch_eqs: &mut usize,
) {
    // Constant-fold match scrutinee when possible without setting `has_branching`.
    let inlined_scrut = substitute_expr_locals(&scrutinee.node, local_exprs, 8);
    if let Some(sval) = eval_const_bigint(&inlined_scrut) {
        let mut matched_arm: Option<&[Spanned<Stmt>]> = None;
        let mut all_known = true;
        for (pat, arm_body) in arms {
            match match_pattern_const_value(pat, &sval, prime) {
                Some(true) => {
                    matched_arm = Some(arm_body.as_slice());
                    break;
                }
                Some(false) => {}
                None => {
                    all_known = false;
                    break;
                }
            }
        }
        if all_known {
            if let Some(arm_body) = matched_arm {
                collect_circuit_info(
                    arm_body,
                    priv_set,
                    user_fns,
                    is_bool_return,
                    prime,
                    explicit_prime,
                    local_deps,
                    local_exprs,
                    constraint_exprs,
                    arith_vars,
                    add_sub_vars,
                    range_checked_vars,
                    branch_constrained_vars,
                    has_branching,
                    branch_constraint_groups,
                    guaranteed_branch_eqs,
                );
            }
            return;
        }
    }

    // Collect constraints from match arms symmetrically with `if`/`else` (`DS:EXT-GW5-69`):
    // when exhaustive (has catch-all arm), intersect constrained refs and range checks
    // across ALL arms and mark the scrutinee bound when arms enforce differing constraints.
    *has_branching = true;
    let has_catch_all = arms
        .iter()
        .any(|(pat, _)| matches!(pat, Pattern::Wildcard | Pattern::Ident(_)));
    let mut intersected_range: Option<BTreeSet<String>> = None;
    let mut intersected_refs: Option<BTreeSet<String>> = None;
    let mut min_arm_eqs: Option<usize> = None;
    let mut distinct_arm_keys: BTreeSet<BTreeSet<String>> = BTreeSet::new();
    let mut any_non_empty_arm = false;
    for (_, arm_body) in arms {
        let mut arm_deps = local_deps.clone();
        let mut arm_exprs = local_exprs.clone();
        let mut arm_constraints = Vec::new();
        let mut arm_range = range_checked_vars.clone();
        let mut arm_bvars = BTreeSet::new();
        let mut arm_groups = Vec::new();
        let mut arm_br = false;
        let mut arm_guaranteed = 0usize;
        collect_circuit_info(
            arm_body,
            priv_set,
            user_fns,
            is_bool_return,
            prime,
            explicit_prime,
            &mut arm_deps,
            &mut arm_exprs,
            &mut arm_constraints,
            arith_vars,
            add_sub_vars,
            &mut arm_range,
            &mut arm_bvars,
            &mut arm_br,
            &mut arm_groups,
            &mut arm_guaranteed,
        );
        if has_catch_all {
            let (arm_eq_keys, mut arm_refs, arm_priv_eqs) = collect_branch_non_taut_eqs(
                &arm_constraints,
                &arm_exprs,
                &arm_deps,
                priv_set,
                user_fns,
                prime,
            );
            arm_refs.extend(arm_bvars);
            if !arm_eq_keys.is_empty() {
                any_non_empty_arm = true;
            }
            distinct_arm_keys.insert(arm_eq_keys);
            let arm_total = arm_priv_eqs + arm_guaranteed;
            min_arm_eqs = Some(min_arm_eqs.map_or(arm_total, |m| m.min(arm_total)));
            intersected_range = Some(match intersected_range {
                Some(prev) => prev.intersection(&arm_range).cloned().collect(),
                None => arm_range,
            });
            intersected_refs = Some(match intersected_refs {
                Some(prev) => prev.intersection(&arm_refs).cloned().collect(),
                None => arm_refs,
            });
        }
        branch_constraint_groups.push(arm_constraints);
    }
    if has_catch_all {
        if distinct_arm_keys.len() > 1 && any_non_empty_arm {
            collect_expr_refs(&inlined_scrut, branch_constrained_vars);
        }
        if let Some(irefs) = intersected_refs {
            branch_constrained_vars.extend(irefs);
        }
        if let Some(ir) = intersected_range {
            *range_checked_vars = ir;
        }
        if let Some(me) = min_arm_eqs {
            *guaranteed_branch_eqs += me;
        }
    }
}

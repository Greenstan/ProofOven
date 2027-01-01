//! Circuit analysis orchestrator and constraint equation preparation.

use super::analyze_checks::{
    check_missing_range_checks, check_opaque_dof, check_unbound_public_inputs,
    check_unconstrained_witnesses, run_tier3_boolean_gadget,
};
use super::analyze_tier1::run_tier1_linear_fp;
use super::analyze_tier2::{run_tier2_input_rank_drops, run_tier2_quadratic_multiroot};
use super::ast_utils::{callee_name, canonical_expr_key, collect_expr_refs};
use super::circuit_collect::collect_circuit_info;
use super::circuit_exprs::{expand_dependencies, split_conjuncts, unwrap_constraint_call};
use super::fn_constraints::user_fn_constrained_param_indices;
use super::fp_eval::substitute_expr_locals;
use super::linear_fp::{parse_linear_fp_equation, LinearForm};
use super::witness_synth::is_tautology_constraint;
use super::{ZkFinding, ZkUniquenessCertificate};
use num_bigint::BigInt;
use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

pub(super) struct PreparedCircuit {
    pub(super) equations: Vec<Expr>,
    pub(super) linear_forms: Vec<LinearForm>,
    pub(super) all_constraints_linear: bool,
    pub(super) constrained_vars: BTreeSet<String>,
    pub(super) expanded_deps: BTreeMap<String, BTreeSet<String>>,
    pub(super) expanded_arith: BTreeSet<String>,
    pub(super) expanded_add_sub: BTreeSet<String>,
    pub(super) expanded_range_checked: BTreeSet<String>,
    pub(super) guaranteed_branch_eqs: usize,
}

#[derive(Default)]
pub(super) struct Tier1State {
    pub(super) is_inconsistent: bool,
    pub(super) pub_env: Option<BTreeMap<String, BigInt>>,
    pub(super) priv_particular: Option<BTreeMap<String, BigInt>>,
    pub(super) linear_unique: bool,
    pub(super) reported_underdetermined: bool,
    pub(super) verified_dual_witness_cache: Option<(
        BTreeMap<String, BigInt>,
        BTreeMap<String, BigInt>,
        BTreeMap<String, BigInt>,
    )>,
}

#[allow(clippy::too_many_arguments)]
pub(super) fn analyze_circuit(
    target: &str,
    public_params: &[String],
    private_params: &[String],
    stmts: &[Spanned<Stmt>],
    is_bool_return: bool,
    prime: &BigInt,
    explicit_prime: bool,
    top_consts: &BTreeMap<String, Expr>,
    user_fns: &BTreeMap<String, (Vec<String>, &[Spanned<Stmt>])>,
    findings: &mut Vec<ZkFinding>,
    certificates: &mut Vec<ZkUniquenessCertificate>,
) {
    let priv_set: BTreeSet<&str> = private_params.iter().map(|s| s.as_str()).collect();
    let pub_set: BTreeSet<&str> = public_params.iter().map(|s| s.as_str()).collect();

    let prep = prepare_circuit_equations(
        public_params,
        private_params,
        &priv_set,
        stmts,
        is_bool_return,
        prime,
        explicit_prime,
        top_consts,
        user_fns,
    );

    let mut t1 = run_tier1_linear_fp(
        target,
        public_params,
        private_params,
        &prep,
        prime,
        user_fns,
        findings,
    );

    check_unconstrained_witnesses(
        target,
        public_params,
        private_params,
        &prep,
        &mut t1,
        prime,
        user_fns,
        findings,
    );

    let mut has_tier2_finding = false;
    if !t1.is_inconsistent && !t1.linear_unique {
        let found_rank_drop = run_tier2_input_rank_drops(
            target,
            public_params,
            private_params,
            &priv_set,
            &pub_set,
            &prep,
            &t1,
            prime,
            user_fns,
            findings,
        );
        let found_quad = run_tier2_quadratic_multiroot(
            target,
            public_params,
            private_params,
            &priv_set,
            &prep,
            prime,
            explicit_prime,
            user_fns,
            findings,
        );
        has_tier2_finding = found_rank_drop || found_quad;
    }

    let tier3_lrat_unique = run_tier3_boolean_gadget(
        target,
        public_params,
        private_params,
        &prep,
        &mut t1,
        prime,
        findings,
        certificates,
    );

    check_opaque_dof(
        target,
        private_params,
        &priv_set,
        &prep,
        &t1,
        has_tier2_finding,
        tier3_lrat_unique,
        prime,
        findings,
    );
    check_missing_range_checks(target, private_params, &priv_set, &prep, prime, findings);
    check_unbound_public_inputs(
        target,
        public_params,
        &prep,
        &t1,
        prime,
        user_fns,
        findings,
    );
}

#[allow(clippy::too_many_arguments)]
fn prepare_circuit_equations(
    public_params: &[String],
    private_params: &[String],
    priv_set: &BTreeSet<&str>,
    stmts: &[Spanned<Stmt>],
    is_bool_return: bool,
    prime: &BigInt,
    explicit_prime: bool,
    top_consts: &BTreeMap<String, Expr>,
    user_fns: &BTreeMap<String, (Vec<String>, &[Spanned<Stmt>])>,
) -> PreparedCircuit {
    // 1. Track local variable dependencies & expression definitions through assignments,
    //    seeded with top-level `const` bindings (shadowed by locals and parameters) and
    //    keeping mutually exclusive `if`/`else` branch constraints out of the conjunctive system (`AUD-CA-02`).
    let mut local_deps: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut local_exprs: BTreeMap<String, Expr> = top_consts.clone();
    let mut constraint_exprs: Vec<&Expr> = Vec::new();
    let mut arith_vars: BTreeSet<String> = BTreeSet::new();
    let mut add_sub_vars: BTreeSet<String> = BTreeSet::new();
    let mut range_checked_vars: BTreeSet<String> = BTreeSet::new();
    let mut branch_constrained_vars: BTreeSet<String> = BTreeSet::new();
    let mut has_branching = false;
    let mut branch_constraint_groups: Vec<Vec<&Expr>> = Vec::new();
    let mut guaranteed_branch_eqs = 0usize;

    collect_circuit_info(
        stmts,
        priv_set,
        user_fns,
        is_bool_return,
        prime,
        explicit_prime,
        &mut local_deps,
        &mut local_exprs,
        &mut constraint_exprs,
        &mut arith_vars,
        &mut add_sub_vars,
        &mut range_checked_vars,
        &mut branch_constrained_vars,
        &mut has_branching,
        &mut branch_constraint_groups,
        &mut guaranteed_branch_eqs,
    );

    // Avoid shadowing parameters with local definitions
    for p in public_params.iter().chain(private_params.iter()) {
        local_exprs.remove(p);
    }

    let expanded_deps = expand_dependencies(&local_deps);

    // Split top-level conjunctions (`and`) into individual constraint expressions, inline locals,
    // drop identically tautological / vacuous constraints (`DEEP-SLV-12`), and deduplicate.
    let mut raw_equations: Vec<&Expr> = Vec::new();
    for expr in &constraint_exprs {
        split_conjuncts(expr, &mut raw_equations);
    }

    let mut unique_eq_keys: BTreeSet<String> = BTreeSet::new();
    let mut equations: Vec<Expr> = Vec::new();
    let mut constrained_vars: BTreeSet<String> = branch_constrained_vars.clone();

    for raw_eq in &raw_equations {
        let unwrapped = unwrap_constraint_call(raw_eq, user_fns);
        let inlined = substitute_expr_locals(unwrapped, &local_exprs, 16);
        if is_tautology_constraint(&inlined, prime) {
            continue;
        }
        // Dummy or partial user-defined helper calls must only mark actual constrained formal
        // parameter indices (never unconstrained extra arguments like `range_check(0, w1)`).
        if let Expr::Call { callee, args, .. } = &inlined {
            let cname = callee_name(&callee.node);
            if let Some((params, body)) = user_fns.get(&cname.to_ascii_lowercase()) {
                let constrained_idxs =
                    user_fn_constrained_param_indices(params, body, prime, user_fns);
                if constrained_idxs.is_empty() {
                    continue;
                }
                let key = canonical_expr_key(&inlined);
                if unique_eq_keys.insert(key) {
                    equations.push(inlined.clone());
                }
                for idx in constrained_idxs {
                    if let Some(arg) = args.get(idx) {
                        let mut refs = BTreeSet::new();
                        collect_expr_refs(&arg.value.node, &mut refs);
                        for r in refs {
                            constrained_vars.insert(r.clone());
                            if let Some(deps) = expanded_deps.get(&r) {
                                constrained_vars.extend(deps.iter().cloned());
                            }
                        }
                    }
                }
                continue;
            }
        }
        let key = canonical_expr_key(&inlined);
        if unique_eq_keys.insert(key) {
            equations.push(inlined.clone());
        }
        let mut refs = BTreeSet::new();
        collect_expr_refs(raw_eq, &mut refs);
        collect_expr_refs(&inlined, &mut refs);
        for r in refs {
            constrained_vars.insert(r.clone());
            if let Some(deps) = expanded_deps.get(&r) {
                constrained_vars.extend(deps.iter().cloned());
            }
        }
    }

    // Expand arithmetic and range-checked sets through local dependencies too.
    let mut expanded_arith = arith_vars.clone();
    for v in &arith_vars {
        if let Some(deps) = expanded_deps.get(v) {
            expanded_arith.extend(deps.iter().cloned());
        }
    }
    let mut expanded_add_sub = add_sub_vars.clone();
    for v in &add_sub_vars {
        if let Some(deps) = expanded_deps.get(v) {
            expanded_add_sub.extend(deps.iter().cloned());
        }
    }
    let mut expanded_range_checked = range_checked_vars.clone();
    let range_seed = expanded_range_checked.clone();
    for v in &range_seed {
        if let Some(deps) = expanded_deps.get(v) {
            expanded_range_checked.extend(deps.iter().cloned());
        }
    }

    // Parse all linear equality constraints over F_p.
    let mut linear_forms: Vec<LinearForm> = Vec::new();
    let mut non_linear_eq_count = 0usize;
    for eq in &equations {
        if let Some(lf) = parse_linear_fp_equation(eq, prime) {
            linear_forms.push(lf);
        } else {
            non_linear_eq_count += 1;
        }
    }
    let all_constraints_linear =
        !has_branching && !equations.is_empty() && non_linear_eq_count == 0;

    // Check that if `has_branching` is true and unconditional equations alone were consistent,
    // we do NOT falsely declare inconsistency across mutually exclusive branches (`AUD-CA-02`).
    let _ = &branch_constraint_groups;

    PreparedCircuit {
        equations,
        linear_forms,
        all_constraints_linear,
        constrained_vars,
        expanded_deps,
        expanded_arith,
        expanded_add_sub,
        expanded_range_checked,
        guaranteed_branch_eqs,
    }
}

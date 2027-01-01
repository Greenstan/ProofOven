//! Unconstrained witness, Tier 3 boolean gadget, opaque DOF, range, and unbound public checks.

use super::analyze::{PreparedCircuit, Tier1State};
use super::ast_utils::collect_expr_refs;
use super::boolean_gadget::verify_boolean_gadget_uniqueness;
use super::circuit_exprs::is_pure_range_constraint;
use super::fp_eval::{eval_fp_constraint_with_fns, format_assignment, format_u64_assignment};
use super::range_helpers::is_dof_reducing_equation;
use super::witness_synth::{is_tautology_constraint, synthesize_concrete_pub_and_witness};
use super::{BooleanGadgetResult, ZkFinding, ZkUniquenessCertificate};
use num_bigint::BigInt;
use num_traits::{One, Zero};
use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

#[allow(clippy::too_many_arguments)]
pub(super) fn check_unconstrained_witnesses(
    target: &str,
    public_params: &[String],
    private_params: &[String],
    prep: &PreparedCircuit,
    t1: &mut Tier1State,
    prime: &BigInt,
    user_fns: &BTreeMap<String, (Vec<String>, &[Spanned<Stmt>])>,
    findings: &mut Vec<ZkFinding>,
) {
    let num_constraints = prep.equations.len();
    if !t1.is_inconsistent {
        for w in private_params {
            if !prep.constrained_vars.contains(w) {
                let verified = synthesize_concrete_pub_and_witness(
                    public_params,
                    private_params,
                    &prep.equations,
                    t1.pub_env.as_ref(),
                    t1.priv_particular.as_ref(),
                    w,
                    prime,
                    user_fns,
                );
                let ce = verified.as_ref().map(|(pub_env, w1, w2)| {
                    let pub_prefix = if pub_env.is_empty() {
                        String::new()
                    } else {
                        format!(" at public=({})", format_assignment(pub_env, prime))
                    };
                    format!(
                        "Verified F_{prime} dual witnesses{pub_prefix}: \
                         w1 = ({}) != w2 = ({}); both satisfy all {num_constraints} constraint(s) mod {prime}.",
                        format_assignment(w1, prime),
                        format_assignment(w2, prime),
                    )
                });
                if t1.verified_dual_witness_cache.is_none() {
                    t1.verified_dual_witness_cache = verified;
                }
                findings.push(ZkFinding {
                    code: "E_ZK_UNCONSTRAINED_WITNESS".to_string(),
                    severity: "error".to_string(),
                    target: target.to_string(),
                    witness_var: w.clone(),
                    message: format!(
                        "Private witness `{w}` in `{target}` never appears in any require/verify/assert constraint; \
                         an attacker can substitute arbitrary values for `{w}` without invalidating the proof."
                    ),
                    counterexample: ce,
                    repair_hint: format!(
                        "Bind private witness `{w}` in a deterministic `require:` equality or commitment check."
                    ),
                });
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn run_tier3_boolean_gadget(
    target: &str,
    public_params: &[String],
    private_params: &[String],
    prep: &PreparedCircuit,
    t1: &mut Tier1State,
    prime: &BigInt,
    findings: &mut Vec<ZkFinding>,
    certificates: &mut Vec<ZkUniquenessCertificate>,
) -> bool {
    let num_constraints = prep.equations.len();
    let mut tier3_lrat_unique = false;

    if !t1.is_inconsistent {
        match verify_boolean_gadget_uniqueness(public_params, private_params, &prep.equations, prime) {
            BooleanGadgetResult::DualWitnessFound {
                public_inputs,
                w1,
                w2,
            } => {
                if !t1.reported_underdetermined {
                    let pub_prefix = if public_inputs.is_empty() {
                        String::new()
                    } else {
                        format!(" at public=({})", format_u64_assignment(&public_inputs))
                    };
                    findings.push(ZkFinding {
                        code: "E_ZK_UNDERDETERMINED_SYSTEM".to_string(),
                        severity: "error".to_string(),
                        target: target.to_string(),
                        witness_var: private_params.join(", "),
                        message: format!(
                            "Boolean/bit gadget `{target}` is under-constrained: `proofoven-solver` QF_BV \
                             synthesized distinct satisfying boolean witnesses w1 != w2 for identical public inputs."
                        ),
                        counterexample: Some(format!(
                            "Verified SAT/QF_BV boolean dual witnesses{pub_prefix}: \
                             w1 = ({}) != w2 = ({}); both satisfy all {num_constraints} constraint(s) mod {prime}.",
                            format_u64_assignment(&w1),
                            format_u64_assignment(&w2),
                        )),
                        repair_hint: "Add deterministic bit/boolean constraints so each public input maps to a unique witness assignment."
                            .to_string(),
                    });
                    t1.reported_underdetermined = true;
                }
            }
            BooleanGadgetResult::UniqueLratCertified {
                lrat_steps,
                verified,
            } => {
                tier3_lrat_unique = verified;
                if verified {
                    certificates.push(ZkUniquenessCertificate {
                        target: target.to_string(),
                        prime: prime.to_string(),
                        lrat_steps,
                        lrat_verified: true,
                    });
                }
            }
            BooleanGadgetResult::Inconsistent {
                lrat_steps,
                verified,
            } => {
                t1.is_inconsistent = true;
                findings.push(ZkFinding {
                    code: "E_ZK_OVERCONSTRAINED_INCONSISTENT".to_string(),
                    severity: "error".to_string(),
                    target: target.to_string(),
                    witness_var: private_params.join(", "),
                    message: format!(
                        "Boolean/bit gadget `{target}` is over-constrained / inconsistent \
                         (zero satisfying boolean witnesses exist; single-copy SAT check UNSAT, \
                         LRAT steps = {lrat_steps}, verified = {verified})."
                    ),
                    counterexample: Some(format!(
                        "Single-copy QF_BV encoding is UNSAT (no valid boolean witness satisfies all {num_constraints} constraint(s) mod {prime})."
                    )),
                    repair_hint: "Remove or reconcile the contradictory boolean constraints in `require:` so honest provers can satisfy the circuit."
                        .to_string(),
                });
            }
            BooleanGadgetResult::NotApplicable => {}
        }
    }
    tier3_lrat_unique
}

#[allow(clippy::too_many_arguments)]
pub(super) fn check_opaque_dof(
    target: &str,
    private_params: &[String],
    priv_set: &BTreeSet<&str>,
    prep: &PreparedCircuit,
    t1: &Tier1State,
    has_tier2_finding: bool,
    tier3_lrat_unique: bool,
    prime: &BigInt,
    findings: &mut Vec<ZkFinding>,
) {
    let num_private = private_params.len();
    let num_constraints = prep.equations.len();
    let non_range_eq_count = prep.equations
        .iter()
        .filter(|e| {
            if is_pure_range_constraint(e)
                || is_tautology_constraint(e, prime)
                || !is_dof_reducing_equation(e)
            {
                return false;
            }
            let mut refs = BTreeSet::new();
            collect_expr_refs(e, &mut refs);
            refs.iter().any(|r| {
                priv_set.contains(r.as_str())
                    || prep.expanded_deps
                        .get(r)
                        .is_some_and(|ds| ds.iter().any(|d| priv_set.contains(d.as_str())))
            })
        })
        .count();
    let total_guaranteed_eqs = non_range_eq_count + prep.guaranteed_branch_eqs;
    if !t1.is_inconsistent
        && !t1.reported_underdetermined
        && !t1.linear_unique
        && !tier3_lrat_unique
        && !has_tier2_finding
        && num_private > 0
        && total_guaranteed_eqs < num_private
    {
        let dof = num_private - total_guaranteed_eqs;
        let ce = t1.verified_dual_witness_cache
            .as_ref()
            .map(|(pub_env, w1, w2)| {
                let pub_prefix = if pub_env.is_empty() {
                    String::new()
                } else {
                    format!(" at public=({})", format_assignment(pub_env, prime))
                };
                format!(
                    "Verified F_{prime} dual witnesses{pub_prefix} (dof = {dof}): \
                     w1 = ({}) != w2 = ({}); both satisfy all {num_constraints} constraint(s) mod {prime}.",
                    format_assignment(w1, prime),
                    format_assignment(w2, prime),
                )
            });
        findings.push(ZkFinding {
            code: "E_ZK_UNDERDETERMINED_SYSTEM".to_string(),
            severity: "error".to_string(),
            target: target.to_string(),
            witness_var: private_params.join(", "),
            message: format!(
                "Circuit `{target}` is under-determined: {total_guaranteed_eqs} independent constraint equation(s) \
                 for {num_private} private witness variable(s) (dof = {dof} degree(s) of freedom), \
                 creating concrete witness malleability risk."
            ),
            counterexample: ce,
            repair_hint: format!(
                "Add at least {dof} independent constraint equation(s) in `require:` so all {num_private} private witnesses are uniquely determined."
            ),
        });
    }
}

pub(super) fn check_missing_range_checks(
    target: &str,
    private_params: &[String],
    priv_set: &BTreeSet<&str>,
    prep: &PreparedCircuit,
    prime: &BigInt,
    findings: &mut Vec<ZkFinding>,
) {
    let mut candidate_amount_vars: BTreeSet<String> = BTreeSet::new();
    for w in private_params {
        if prep.expanded_add_sub.contains(w) {
            candidate_amount_vars.insert(w.clone());
        }
    }
    // Also detect field accesses on private witnesses used in `+` / `-` (e.g. `note.value`).
    for v in &prep.expanded_add_sub {
        if let Some((base, _)) = v.split_once('.') {
            if priv_set.contains(base) {
                candidate_amount_vars.insert(v.clone());
            }
        }
    }

    let p_minus_1: BigInt = prime - BigInt::one();
    for v in candidate_amount_vars {
        let used_in_arith = prep.expanded_arith.contains(&v);
        let has_range = prep.expanded_range_checked.contains(&v);
        if used_in_arith && !has_range {
            findings.push(ZkFinding {
                code: "W_ZK_MISSING_RANGE_CHECK".to_string(),
                severity: "warning".to_string(),
                target: target.to_string(),
                witness_var: v.clone(),
                message: format!(
                    "Private witness `{v}` in `{target}` is used in additive field arithmetic \
                     without an upper-bound range check (`<` / `<=` / verified `range_check` / `in_range`; \
                     vacuous `>= 0` does not prevent F_p wrap-around)."
                ),
                counterexample: Some(format!(
                    "Field wrap-around witness over F_{prime}: `{v} = {p_minus_1}` (≡ -1 mod {prime}) \
                     is not rejected by any range/non-negativity bound and can inflate output balances."
                )),
                repair_hint: format!(
                    "Add a non-negativity and upper-bound range check such as `0 <= {v}` and `{v} < 2^64` (or `range_check({v}, 64)`)."
                ),
            });
        }
    }
}

pub(super) fn check_unbound_public_inputs(
    target: &str,
    public_params: &[String],
    prep: &PreparedCircuit,
    t1: &Tier1State,
    prime: &BigInt,
    user_fns: &BTreeMap<String, (Vec<String>, &[Spanned<Stmt>])>,
    findings: &mut Vec<ZkFinding>,
) {
    let num_constraints = prep.equations.len();
    for p in public_params {
        if !prep.constrained_vars.contains(p) {
            let ce = if let Some((base_pub, base_w1, _)) = &t1.verified_dual_witness_cache {
                let mut pub_a = base_pub.clone();
                let mut pub_b = base_pub.clone();
                pub_a.insert(p.clone(), BigInt::zero());
                pub_b.insert(p.clone(), BigInt::one());
                let mut env_a = pub_a.clone();
                let mut env_b = pub_b.clone();
                for (k, v) in base_w1 {
                    env_a.insert(k.clone(), v.clone());
                    env_b.insert(k.clone(), v.clone());
                }
                let ok_a = prep.equations.iter().all(|eq| {
                    eval_fp_constraint_with_fns(eq, &env_a, prime, user_fns, 8) != Some(false)
                });
                let ok_b = prep.equations.iter().all(|eq| {
                    eval_fp_constraint_with_fns(eq, &env_b, prime, user_fns, 8) != Some(false)
                });
                if ok_a && ok_b {
                    Some(format!(
                        "Verified unbound public input over F_{prime}: changing `{p}` from `0` to `1` \
                         with identical witness ({}) preserves all {num_constraints} constraint(s).",
                        format_assignment(base_w1, prime)
                    ))
                } else {
                    None
                }
            } else {
                None
            };
            findings.push(ZkFinding {
                code: "W_ZK_UNBOUND_PUBLIC".to_string(),
                severity: "warning".to_string(),
                target: target.to_string(),
                witness_var: p.clone(),
                message: format!(
                    "Public input `{p}` in `{target}` is not referenced in any `require`/`verify`/`assert` constraint; \
                     an attacker can alter `{p}` (e.g., front-run recipient/nullifier/root) without breaking proof verification."
                ),
                counterexample: ce,
                repair_hint: format!(
                    "Constrain public parameter `{p}` inside `require:` (e.g., bind `{p}` into a hash, commitment, or equality constraint)."
                ),
            });
        }
    }
}

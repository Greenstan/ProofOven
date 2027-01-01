//! Tier 3 boolean/bit-decomposition dual-witness verifier backed by `proofoven-solver`.

use super::boolean_bv::{
    eval_bool_expr_exact, extract_boolean_constraint_var, translate_eq_to_bv1,
    translate_eq_to_bv_wide_pair,
};
use super::field_fp::fp_norm;
use super::fp_eval::verify_dual_witnesses;
use super::BooleanGadgetResult;
use num_bigint::BigInt;
use num_traits::ToPrimitive;
use proofoven_solver::bv::{BvConstraint, BvExpr, BvResult};
use proofoven_solver::{bitblast, is_prime_bigint, solve_bv, verify_lrat};
use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

/// Tier 3: Boolean / bit-decomposition dual-witness verifier backed by `proofoven-solver`.
///
/// Encodes $\exists w_1 \neq w_2.\; C(x, w_1) \wedge C(x, w_2)$ into `BvConstraint` (1-bit private
/// witness variables), runs `proofoven_solver::solve_bv`:
/// - `Sat(model)` -> verifies concrete `(w1, w2)` against all original AST constraints mod `prime`.
/// - `Unsat(lrat_proof)` -> independently verifies `lrat_proof` with `proofoven_solver::verify_lrat`
///   and returns `BooleanGadgetResult::UniqueLratCertified`.
pub fn verify_boolean_gadget_uniqueness(
    public_params: &[String],
    private_params: &[String],
    equations: &[Expr],
    prime: &BigInt,
) -> BooleanGadgetResult {
    if private_params.is_empty() || private_params.len() > 16 || !is_prime_bigint(prime) {
        return BooleanGadgetResult::NotApplicable;
    }

    let priv_set: BTreeSet<&str> = private_params.iter().map(|s| s.as_str()).collect();
    let pub_set: BTreeSet<&str> = public_params.iter().map(|s| s.as_str()).collect();
    let mut bool_vars: BTreeSet<String> = BTreeSet::new();
    let mut other_eqs: Vec<&Expr> = Vec::new();

    for eq in equations {
        if let Some(bvar) = extract_boolean_constraint_var(eq) {
            bool_vars.insert(bvar);
        } else {
            other_eqs.push(eq);
        }
    }

    // Require at least one boolean constraint AND that every private witness is boolean-constrained.
    if bool_vars.is_empty() || !private_params.iter().all(|w| bool_vars.contains(w)) {
        return BooleanGadgetResult::NotApplicable;
    }

    // Try pure 1-bit mode first (ideal for `a xor b == pub`, `a == pub`, `a & b == pub`, etc.).
    let mut single_copy_constraints: Vec<BvConstraint> = Vec::new();
    let mut bv_constraints: Vec<BvConstraint> = Vec::new();
    let mut pub_recover: Vec<(String, Expr)> = Vec::new();
    let mut pure_1bit_ok = true;
    for eq in &other_eqs {
        if let (Some(c1), Some(c2)) = (
            translate_eq_to_bv1(eq, &priv_set, "w1"),
            translate_eq_to_bv1(eq, &priv_set, "w2"),
        ) {
            single_copy_constraints.push(c1.clone());
            bv_constraints.push(c1);
            bv_constraints.push(c2);
        } else {
            pure_1bit_ok = false;
            break;
        }
    }

    // Fallback to exact non-wrapping signed two's-complement BV mode (`b0 + 2*b1 == pub`, etc.):
    // every intermediate interval must fit strictly in two's complement and span `< prime` (`DEEP-SLV-04`).
    if !pure_1bit_ok {
        single_copy_constraints.clear();
        bv_constraints.clear();
        pub_recover.clear();
        for eq in &other_eqs {
            if let Some((c1, c2, maybe_pub)) =
                translate_eq_to_bv_wide_pair(eq, &priv_set, &pub_set, prime)
            {
                single_copy_constraints.push(c1.clone());
                bv_constraints.push(c1);
                bv_constraints.push(c2);
                if let Some(pr) = maybe_pub {
                    pub_recover.push(pr);
                }
            } else {
                return BooleanGadgetResult::NotApplicable;
            }
        }
        // Reject conflicting widths for the same public variable across equations.
        let mut pub_widths: BTreeMap<&str, u8> = BTreeMap::new();
        for c in &bv_constraints {
            if let BvConstraint::Eq(_, BvExpr::Var(name, w)) = c {
                if let Some(&prev_w) = pub_widths.get(name.as_str()) {
                    if prev_w != *w {
                        return BooleanGadgetResult::NotApplicable;
                    }
                } else {
                    pub_widths.insert(name.as_str(), *w);
                }
            }
        }
    }

    // Distinct witness clause: w1 != w2
    let diff_clauses: Vec<BvConstraint> = private_params
        .iter()
        .map(|w| {
            BvConstraint::Ne(
                BvExpr::Var(format!("{w}__w1"), 1),
                BvExpr::Var(format!("{w}__w2"), 1),
            )
        })
        .collect();
    bv_constraints.push(BvConstraint::Or(diff_clauses));

    match solve_bv(&bv_constraints) {
        BvResult::Sat(model) => {
            let mut w1 = BTreeMap::new();
            let mut w2 = BTreeMap::new();
            let mut w1_big = BTreeMap::new();
            let mut w2_big = BTreeMap::new();
            for w in private_params {
                let v1 = model.get(&format!("{w}__w1")).copied().unwrap_or(0);
                let v2 = model.get(&format!("{w}__w2")).copied().unwrap_or(0);
                w1.insert(w.clone(), v1);
                w2.insert(w.clone(), v2);
                w1_big.insert(w.clone(), BigInt::from(v1));
                w2_big.insert(w.clone(), BigInt::from(v2));
            }
            let mut public_inputs = BTreeMap::new();
            let mut pub_big = BTreeMap::new();
            for p in public_params {
                if let Some((_, expr)) = pub_recover.iter().find(|(n, _)| n == p) {
                    if let Some(exact_val) = eval_bool_expr_exact(expr, &w1) {
                        let norm = fp_norm(&exact_val, prime);
                        if let Some(u) = norm.to_u64() {
                            public_inputs.insert(p.clone(), u);
                        }
                        pub_big.insert(p.clone(), norm);
                        continue;
                    }
                }
                let val = model.get(p).copied().unwrap_or(0);
                public_inputs.insert(p.clone(), val);
                pub_big.insert(p.clone(), BigInt::from(val));
            }
            // Concretely verify against the original AST equations over F_p
            let empty_fns = BTreeMap::new();
            if verify_dual_witnesses(
                equations,
                private_params,
                &pub_big,
                &w1_big,
                &w2_big,
                prime,
                &empty_fns,
            ) {
                BooleanGadgetResult::DualWitnessFound {
                    public_inputs,
                    w1,
                    w2,
                }
            } else {
                BooleanGadgetResult::NotApplicable
            }
        }
        BvResult::Unsat(lrat_proof) => {
            // An UNSAT single-copy circuit has a vacuously UNSAT dual-witness collision CNF,
            // so verify single-copy satisfiability before certifying uniqueness.
            match solve_bv(&single_copy_constraints) {
                BvResult::Sat(_) => {
                    if let Ok((cnf, _)) = bitblast(&bv_constraints) {
                        if verify_lrat(&cnf, &lrat_proof).is_ok() {
                            return BooleanGadgetResult::UniqueLratCertified {
                                lrat_steps: lrat_proof.steps.len(),
                                verified: true,
                            };
                        }
                    }
                    BooleanGadgetResult::NotApplicable
                }
                BvResult::Unsat(single_lrat) => {
                    let verified = bitblast(&single_copy_constraints)
                        .ok()
                        .is_some_and(|(cnf, _)| verify_lrat(&cnf, &single_lrat).is_ok());
                    BooleanGadgetResult::Inconsistent {
                        lrat_steps: single_lrat.steps.len(),
                        verified,
                    }
                }
                BvResult::Unknown => BooleanGadgetResult::NotApplicable,
            }
        }
        BvResult::Unknown => BooleanGadgetResult::NotApplicable,
    }
}

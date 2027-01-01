//! Tier 1 circuit analysis: exact sparse Gauss-Jordan RREF over F_p.

use super::analyze::{PreparedCircuit, Tier1State};
use super::field_fp::{fp_add, fp_mul, fp_neg};
use super::fp_eval::{format_assignment, verify_dual_witnesses};
use super::linear_fp::solve_linear_fp_system;
use super::{LinearFpResult, ZkFinding};
use num_bigint::BigInt;
use num_traits::One;
use proofoven_syntax::*;
use std::collections::BTreeMap;

pub(super) fn run_tier1_linear_fp(
    target: &str,
    public_params: &[String],
    private_params: &[String],
    prep: &PreparedCircuit,
    prime: &BigInt,
    user_fns: &BTreeMap<String, (Vec<String>, &[Spanned<Stmt>])>,
    findings: &mut Vec<ZkFinding>,
) -> Tier1State {
    let num_private = private_params.len();
    let num_constraints = prep.equations.len();
    let mut state = Tier1State::default();
    if !prep.linear_forms.is_empty() {
        // Step 1a: Joint RREF over `[private_params..., public_params...]` to detect unconditional
        // inconsistency and synthesize a valid public test point `pub_env`.
        let joint_vars: Vec<String> = private_params
            .iter()
            .chain(public_params.iter())
            .cloned()
            .collect();
        let joint_idx: BTreeMap<&str, usize> = joint_vars
            .iter()
            .enumerate()
            .map(|(i, s)| (s.as_str(), i))
            .collect();

        let mut joint_rows: Vec<(Vec<(usize, BigInt)>, BigInt)> = Vec::new();
        for lf in &prep.linear_forms {
            let mut row = Vec::new();
            let mut row_ok = true;
            for (v, c) in &lf.coeffs {
                if let Some(&idx) = joint_idx.get(v.as_str()) {
                    row.push((idx, c.clone()));
                } else {
                    row_ok = false;
                    break;
                }
            }
            if row_ok {
                joint_rows.push((row, fp_neg(&lf.constant, prime)));
            }
        }

        if !joint_rows.is_empty() {
            match solve_linear_fp_system(joint_vars.len(), &joint_rows, prime) {
                LinearFpResult::Inconsistent {
                    rank,
                    contradiction_rhs,
                } => {
                    state.is_inconsistent = true;
                    findings.push(ZkFinding {
                        code: "E_ZK_OVERCONSTRAINED_INCONSISTENT".to_string(),
                        severity: "error".to_string(),
                        target: target.to_string(),
                        witness_var: private_params.join(", "),
                        message: format!(
                            "Circuit `{target}` is over-constrained / inconsistent over F_{prime} \
                             (DoS completeness bug): sparse Gauss-Jordan RREF (rank = {rank}) derived \
                             contradiction 0 == {contradiction_rhs} (mod {prime}); no valid witness exists."
                        ),
                        counterexample: Some(format!(
                            "RREF over F_{prime} produced contradiction row [0 ... 0 | {contradiction_rhs}] \
                             (0 == {contradiction_rhs} mod {prime}); solution set is empty."
                        )),
                        repair_hint: "Remove or reconcile the contradictory equality constraints in `require:` so honest provers can satisfy the circuit."
                            .to_string(),
                    });
                }
                LinearFpResult::Unique { solution, .. } => {
                    let mut pub_env = BTreeMap::new();
                    for (offset, pvar) in public_params.iter().enumerate() {
                        pub_env.insert(pvar.clone(), solution[num_private + offset].clone());
                    }
                    state.pub_env = Some(pub_env);
                }
                LinearFpResult::UnderDetermined {
                    particular,
                    nullspace_basis,
                    ..
                } => {
                    // Start from particular solution and shift free public variables to 1 for a clean test point.
                    let mut joint_pt = particular;
                    for basis_vec in &nullspace_basis {
                        let is_free_pub = (num_private..joint_vars.len())
                            .any(|idx| basis_vec[idx] == BigInt::one());
                        if is_free_pub {
                            for (slot, delta) in joint_pt.iter_mut().zip(basis_vec.iter()) {
                                *slot = fp_add(slot, delta, prime);
                            }
                        }
                    }
                    let mut pub_env = BTreeMap::new();
                    for (offset, pvar) in public_params.iter().enumerate() {
                        pub_env.insert(pvar.clone(), joint_pt[num_private + offset].clone());
                    }
                    state.pub_env = Some(pub_env);
                }
            }
        }

        // Step 1b: Fix public inputs to `pub_env` and run exact private-only RREF over F_p.
        if !state.is_inconsistent && num_private > 0 {
            let pub_env = state.pub_env.clone().unwrap_or_else(|| {
                public_params
                    .iter()
                    .map(|p| (p.clone(), BigInt::one()))
                    .collect()
            });
            let priv_idx: BTreeMap<&str, usize> = private_params
                .iter()
                .enumerate()
                .map(|(i, s)| (s.as_str(), i))
                .collect();

            let mut priv_rows: Vec<(Vec<(usize, BigInt)>, BigInt)> = Vec::new();
            for lf in &prep.linear_forms {
                let mut row = Vec::new();
                let mut known_const = lf.constant.clone();
                let mut ok = true;
                for (v, c) in &lf.coeffs {
                    if let Some(&idx) = priv_idx.get(v.as_str()) {
                        row.push((idx, c.clone()));
                    } else if let Some(pval) = pub_env.get(v) {
                        known_const = fp_add(&known_const, &fp_mul(c, pval, prime), prime);
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    priv_rows.push((row, fp_neg(&known_const, prime)));
                }
            }

            match solve_linear_fp_system(num_private, &priv_rows, prime) {
                LinearFpResult::Inconsistent {
                    rank,
                    contradiction_rhs,
                } => {
                    state.is_inconsistent = true;
                    findings.push(ZkFinding {
                        code: "E_ZK_OVERCONSTRAINED_INCONSISTENT".to_string(),
                        severity: "error".to_string(),
                        target: target.to_string(),
                        witness_var: private_params.join(", "),
                        message: format!(
                            "Circuit `{target}` is over-constrained / inconsistent over F_{prime} \
                             (rank = {rank}, contradiction 0 == {contradiction_rhs} mod {prime})."
                        ),
                        counterexample: Some(format!(
                            "RREF over F_{prime} produced contradiction row [0 ... 0 | {contradiction_rhs}]."
                        )),
                        repair_hint: "Reconcile the conflicting linear constraints in `require:`."
                            .to_string(),
                    });
                }
                LinearFpResult::Unique { solution, .. } => {
                    let mut pmap = BTreeMap::new();
                    for (w, val) in private_params.iter().zip(solution) {
                        pmap.insert(w.clone(), val);
                    }
                    state.priv_particular = Some(pmap);
                    if prep.all_constraints_linear {
                        state.linear_unique = true;
                    }
                }
                LinearFpResult::UnderDetermined {
                    rank,
                    dof,
                    particular,
                    nullspace_basis,
                } => {
                    let mut w1_map = BTreeMap::new();
                    for (w, val) in private_params.iter().zip(&particular) {
                        w1_map.insert(w.clone(), val.clone());
                    }
                    state.priv_particular = Some(w1_map.clone());

                    // Try each nullspace basis vector and concretely verify against ALL equations.
                    for basis_vec in &nullspace_basis {
                        let mut w2_map = BTreeMap::new();
                        for (i, w) in private_params.iter().enumerate() {
                            w2_map.insert(w.clone(), fp_add(&particular[i], &basis_vec[i], prime));
                        }
                        if verify_dual_witnesses(
                            &prep.equations,
                            private_params,
                            &pub_env,
                            &w1_map,
                            &w2_map,
                            prime,
                            user_fns,
                        ) {
                            state.verified_dual_witness_cache =
                                Some((pub_env.clone(), w1_map.clone(), w2_map.clone()));
                            let pub_prefix = if pub_env.is_empty() {
                                String::new()
                            } else {
                                format!(" at public=({})", format_assignment(&pub_env, prime))
                            };
                            findings.push(ZkFinding {
                                code: "E_ZK_UNDERDETERMINED_SYSTEM".to_string(),
                                severity: "error".to_string(),
                                target: target.to_string(),
                                witness_var: private_params.join(", "),
                                message: format!(
                                    "Circuit `{target}` is rank-deficient over F_{prime}: \
                                     exact linear rank = {rank} < {num_private} private witness(es) \
                                     (dof = {dof} degree(s) of freedom), yielding verified witness malleability."
                                ),
                                counterexample: Some(format!(
                                    "Verified F_{prime} dual witnesses{pub_prefix} (rank = {rank} < {num_private}, dof = {dof}): \
                                     w1 = ({}) != w2 = ({}); both satisfy all {num_constraints} constraint(s) mod {prime}.",
                                    format_assignment(&w1_map, prime),
                                    format_assignment(&w2_map, prime),
                                )),
                                repair_hint: format!(
                                    "Add at least {dof} linearly independent constraint(s) in `require:` so the F_{prime} constraint matrix reaches full rank {num_private}."
                                ),
                            });
                            state.reported_underdetermined = true;
                            break;
                        }
                    }
                }
            }
        }
    }
    state
}

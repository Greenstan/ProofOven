use std::collections::{BTreeMap, BTreeSet};

use num_bigint::BigInt;
use num_traits::Zero;

use crate::SolverBudget;

use super::ac4_point::solve_ac4_at_point;
use super::ac4_sparse::verify_full_witness;
use super::ac4_universal::{UniversalCheck, verify_universal_uniqueness};
use super::ac4_universal_probe::probe_universal_counterexample;
use super::field::{is_prime_bigint, mod_norm};
use super::poly::FpPoly;

// ============================================================================
// Pillar 6.4b: Degree-Stratified Linear-First `AC4` Sparse F_p Gaussian Elimination
// ============================================================================

/// Outcome of the degree-stratified linear-first `AC4` sparse `F_p` Gaussian elimination
/// ZK constraint verifier.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Ac4Result {
    /// Linear contradiction (`0 == c` for `c != 0`) or nonlinear inconsistency over `F_p`.
    OverConstrainedUnsat {
        unsat_row_indices: Vec<usize>,
        proof_summary: String,
    },
    /// Under-constrained circuit with two concretely verified distinct witnesses
    /// (`witness_1 != witness_2` mod `p`) both satisfying 100% of original constraints.
    UnderConstrained {
        free_vars: Vec<String>,
        witness_1: BTreeMap<String, BigInt>,
        witness_2: BTreeMap<String, BigInt>,
    },
    /// Every witness variable is uniquely fixed by the public inputs.
    UniquelyDetermined {
        solved_vars: BTreeMap<String, BigInt>,
        linear_eliminated_count: usize,
        nonlinear_core_size: usize,
    },
    /// Remaining nonlinear core exceeded solver budget after linear-first elimination.
    Unknown {
        reason: String,
        linear_eliminated_count: usize,
        nonlinear_core_size: usize,
    },
}

/// Degree-stratified linear-first `AC4` sparse `F_p` Gaussian elimination verifier for
/// R1CS / polynomial ZK constraint systems over arbitrary prime fields `F_p` (including
/// `GF(2)`, 254-bit BN254, and 255-bit BLS12-381 scalar primes).
///
/// Soundness contract:
/// - Rejects non-prime moduli cleanly with `Ac4Result::Unknown` (zero panics).
/// - Never certifies `UniquelyDetermined` from a single `public_assign` point alone:
///   when `public_assign` is non-empty, requires a symbolic proof of universal
///   uniqueness across all public inputs (constant-coefficient linear elimination,
///   bijective power elimination `gcd(k, p-1) == 1`, or exhaustive finite-domain
///   injectivity), failing closed to `Unknown` otherwise.
/// - Never certifies `OverConstrainedUnsat` solely because a single `public_assign`
///   point lies outside the valid public domain (e.g. QNR `pub = 3` mod `65537` or
///   boolean public input `x*(x-1) == 0`): checks the joint `(public, private)`
///   system before certifying unsatisfiability.
/// - Uses algebraic degeneracy root extraction and multi-point probing to refute
///   under-constrained circuits with concretely verified dual witnesses `w1 != w2`.
pub fn solve_ac4_linear_first(
    polys: &[FpPoly],
    public_assign: &BTreeMap<String, BigInt>,
    private_vars: &[String],
    prime: &BigInt,
    budget: SolverBudget,
) -> Ac4Result {
    if !is_prime_bigint(prime) {
        return Ac4Result::Unknown {
            reason: format!("modulus {prime} is not a prime >= 2"),
            linear_eliminated_count: 0,
            nonlinear_core_size: polys.len(),
        };
    }
    if polys.iter().any(|p| p.prime != *prime) {
        return Ac4Result::Unknown {
            reason: "constraint polynomial prime mismatch".to_string(),
            linear_eliminated_count: 0,
            nonlinear_core_size: polys.len(),
        };
    }

    let norm_public: BTreeMap<String, BigInt> = public_assign
        .iter()
        .map(|(k, v)| (k.clone(), mod_norm(v, prime)))
        .collect();

    if norm_public.is_empty() {
        return solve_ac4_at_point(polys, &norm_public, private_vars, prime, budget);
    }

    let public_vars: BTreeSet<String> = norm_public.keys().cloned().collect();
    let mut all_witness_vars: BTreeSet<String> = private_vars.iter().cloned().collect();
    for p in polys {
        for v in p.vars() {
            if !public_vars.contains(&v) {
                all_witness_vars.insert(v);
            }
        }
    }

    let point_res = solve_ac4_at_point(polys, &norm_public, private_vars, prime, budget);
    match point_res {
        Ac4Result::UnderConstrained { .. } => {
            // Two concretely verified distinct witnesses at `norm_public` rigorously
            // refute uniqueness universally.
            point_res
        }
        Ac4Result::UniquelyDetermined {
            solved_vars,
            linear_eliminated_count,
            nonlinear_core_size,
        } => {
            match verify_universal_uniqueness(
                polys,
                &public_vars,
                &all_witness_vars,
                Some(&norm_public),
                private_vars,
                prime,
                budget,
            ) {
                UniversalCheck::ProvedUnique => Ac4Result::UniquelyDetermined {
                    solved_vars,
                    linear_eliminated_count,
                    nonlinear_core_size,
                },
                UniversalCheck::CounterExample(res) => res,
                UniversalCheck::Inconclusive(reason) => Ac4Result::Unknown {
                    reason,
                    linear_eliminated_count,
                    nonlinear_core_size,
                },
            }
        }
        Ac4Result::OverConstrainedUnsat { .. } => {
            // Single-point UNSAT (e.g. `pub = 3` is a QNR mod 65537 or violates `pub*(pub-1)==0`)
            // does NOT prove the circuit is globally over-constrained! Check the joint system.
            let mut joint_vars: BTreeSet<String> = public_vars.clone();
            joint_vars.extend(all_witness_vars.iter().cloned());
            let joint_vars_vec: Vec<String> = joint_vars.into_iter().collect();

            let joint_res =
                solve_ac4_at_point(polys, &BTreeMap::new(), &joint_vars_vec, prime, budget);
            let sample_joint: Option<BTreeMap<String, BigInt>> = match joint_res {
                Ac4Result::OverConstrainedUnsat {
                    unsat_row_indices,
                    proof_summary,
                } => {
                    return Ac4Result::OverConstrainedUnsat {
                        unsat_row_indices,
                        proof_summary: format!("joint (public, witness) system: {proof_summary}"),
                    };
                }
                Ac4Result::UniquelyDetermined { solved_vars, .. } => Some(solved_vars),
                Ac4Result::UnderConstrained { witness_1, .. } => Some(witness_1),
                Ac4Result::Unknown { .. } => None,
            };

            if let Some(joint_model) = sample_joint {
                let mut sample_pub = BTreeMap::new();
                for pv in &public_vars {
                    sample_pub.insert(
                        pv.clone(),
                        joint_model
                            .get(pv)
                            .map(|x| mod_norm(x, prime))
                            .unwrap_or_else(BigInt::zero),
                    );
                }
                let mut sample_wit = BTreeMap::new();
                for wv in &all_witness_vars {
                    sample_wit.insert(
                        wv.clone(),
                        joint_model
                            .get(wv)
                            .map(|x| mod_norm(x, prime))
                            .unwrap_or_else(BigInt::zero),
                    );
                }
                if verify_full_witness(polys, &sample_pub, &sample_wit, prime) {
                    match verify_universal_uniqueness(
                        polys,
                        &public_vars,
                        &all_witness_vars,
                        Some(&sample_pub),
                        private_vars,
                        prime,
                        budget,
                    ) {
                        UniversalCheck::ProvedUnique => {
                            return Ac4Result::UniquelyDetermined {
                                solved_vars: sample_wit,
                                linear_eliminated_count: 0,
                                nonlinear_core_size: polys.len(),
                            };
                        }
                        UniversalCheck::CounterExample(res) => return res,
                        UniversalCheck::Inconclusive(reason) => {
                            return Ac4Result::Unknown {
                                reason: format!(
                                    "circuit is satisfiable at another public input (not globally UNSAT); universal uniqueness inconclusive: {reason}"
                                ),
                                linear_eliminated_count: 0,
                                nonlinear_core_size: polys.len(),
                            };
                        }
                    }
                }
            }

            // Even when joint QF_FF solving timed out, try cheap multi-point counterexample
            // probing so satisfiable under-constrained circuits are caught cleanly; otherwise
            // fail closed to Unknown (never false OverConstrainedUnsat).
            if let Some(res) = probe_universal_counterexample(
                polys,
                &public_vars,
                &all_witness_vars,
                Some(&norm_public),
                private_vars,
                prime,
                budget,
            ) {
                return res;
            }
            Ac4Result::Unknown {
                reason: "single public point was unsatisfiable, but joint (public, witness) unsatisfiability could not be proved within budget".to_string(),
                linear_eliminated_count: 0,
                nonlinear_core_size: polys.len(),
            }
        }
        Ac4Result::Unknown {
            reason,
            linear_eliminated_count,
            nonlinear_core_size,
        } => {
            if let Some(res) = probe_universal_counterexample(
                polys,
                &public_vars,
                &all_witness_vars,
                Some(&norm_public),
                private_vars,
                prime,
                budget,
            ) {
                return res;
            }
            Ac4Result::Unknown {
                reason,
                linear_eliminated_count,
                nonlinear_core_size,
            }
        }
    }
}

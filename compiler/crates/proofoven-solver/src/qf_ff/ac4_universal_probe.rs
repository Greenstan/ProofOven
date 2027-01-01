use std::collections::{BTreeMap, BTreeSet};

use num_bigint::BigInt;
use num_traits::{One, Zero};

use crate::SolverBudget;

use super::ac4::Ac4Result;
use super::ac4_point::solve_ac4_at_point;
use super::ac4_sparse::verify_full_witness;
use super::ac4_universal::poly_as_univariate_coeffs;
use super::field::{mod_add, mod_norm};
use super::monomial::Monomial;
use super::poly::FpPoly;
use super::univariate::univariate_roots;

/// Directed counterexample probe over public inputs (algebraic degeneracy roots of
/// private-variable coefficients + deterministic multi-point grid).
///
/// SOUNDNESS: This function can ONLY refute uniqueness by producing two concretely
/// verified distinct witnesses for a shared public assignment; it NEVER certifies
/// uniqueness or unsatisfiability.
pub(super) fn probe_universal_counterexample(
    polys: &[FpPoly],
    public_vars: &BTreeSet<String>,
    all_witness_vars: &BTreeSet<String>,
    base_pub: Option<&BTreeMap<String, BigInt>>,
    private_vars: &[String],
    prime: &BigInt,
    budget: SolverBudget,
) -> Option<Ac4Result> {
    if public_vars.is_empty() {
        return None;
    }
    let pub_list: Vec<String> = public_vars.iter().cloned().collect();
    let mut candidates: Vec<BTreeMap<String, BigInt>> = Vec::new();
    let mut push_cand = |cand: BTreeMap<String, BigInt>| {
        if candidates.len() < 24 && !candidates.contains(&cand) {
            candidates.push(cand);
        }
    };

    // Group A: roots of univariate public-variable coefficient polynomials multiplying
    // private-variable monomials (catches IsZero `x=0`, QuadRankDrop `x=±5`, arbitrary traps).
    let mut roots_found = 0usize;
    'outer: for p in polys {
        let mut by_priv: BTreeMap<Monomial, Vec<(Monomial, BigInt)>> = BTreeMap::new();
        for (m, c) in &p.terms {
            let mut priv_map = BTreeMap::new();
            let mut pub_map = BTreeMap::new();
            for (v, &e) in &m.0 {
                if public_vars.contains(v) {
                    pub_map.insert(v.clone(), e);
                } else {
                    priv_map.insert(v.clone(), e);
                }
            }
            if !priv_map.is_empty() {
                by_priv
                    .entry(Monomial(priv_map))
                    .or_default()
                    .push((Monomial(pub_map), c.clone()));
            }
        }
        for terms in by_priv.into_values() {
            let coeff_poly = FpPoly::from_terms(terms, prime.clone());
            let cvars = coeff_poly.vars();
            if cvars.len() != 1 || coeff_poly.total_degree() == 0 {
                continue;
            }
            let Some(pv) = cvars.into_iter().next() else {
                continue;
            };
            if let Some(coeffs) = poly_as_univariate_coeffs(&coeff_poly, &pv)
                && let Some(roots) = univariate_roots(&coeffs, prime, budget.max_steps.min(1_000))
            {
                for r in roots.into_iter().take(4) {
                    let mut c = base_pub.cloned().unwrap_or_else(|| {
                        pub_list
                            .iter()
                            .map(|k| (k.clone(), BigInt::zero()))
                            .collect()
                    });
                    c.insert(pv.clone(), r.clone());
                    push_cand(c);
                    if pub_list.len() > 1 {
                        let mut c2 = BTreeMap::new();
                        for k in &pub_list {
                            c2.insert(k.clone(), BigInt::one());
                        }
                        c2.insert(pv.clone(), r);
                        push_cand(c2);
                    }
                    roots_found += 1;
                    if roots_found >= 12 {
                        break 'outer;
                    }
                }
            }
        }
    }

    // Group B: small shifts around `base_pub` (catches traps like `w^2 - (pub - 3) == 0`).
    if let Some(bp) = base_pub {
        for pv in &pub_list {
            let cur = bp.get(pv).cloned().unwrap_or_else(BigInt::zero);
            for delta in [BigInt::one(), -BigInt::one()] {
                let mut shifted = bp.clone();
                shifted.insert(pv.clone(), mod_add(&cur, &delta, prime));
                push_cand(shifted);
            }
        }
    }

    // Group C: diverse multi-point grid (includes 0, squares 1/4/9, cube 8, p-1, p-2).
    let p_minus_1 = prime - BigInt::one();
    let p_minus_2 = if *prime > BigInt::from(2) {
        prime - BigInt::from(2)
    } else {
        BigInt::zero()
    };
    for v in [
        BigInt::zero(),
        BigInt::one(),
        BigInt::from(2),
        BigInt::from(4),
        BigInt::from(5),
        BigInt::from(8),
        BigInt::from(9),
        p_minus_1,
        p_minus_2,
    ] {
        let nv = mod_norm(&v, prime);
        let mut c = BTreeMap::new();
        for pv in &pub_list {
            c.insert(pv.clone(), nv.clone());
        }
        push_cand(c);
    }
    for offset in [1u64, 2, 4] {
        let mut c = BTreeMap::new();
        for (idx, pv) in pub_list.iter().enumerate() {
            c.insert(pv.clone(), mod_norm(&BigInt::from(idx as u64 + offset), prime));
        }
        push_cand(c);
    }

    let probe_budget = SolverBudget::new(
        budget.max_steps.min(2_000),
        budget.max_nodes.min(256),
        budget.max_degree,
        budget.max_basis_size,
    );

    for cand in candidates {
        if base_pub == Some(&cand) {
            continue;
        }
        if let Ac4Result::UnderConstrained {
            free_vars,
            mut witness_1,
            mut witness_2,
        } = solve_ac4_at_point(polys, &cand, private_vars, prime, probe_budget)
        {
            for (k, v) in &cand {
                witness_1.insert(k.clone(), v.clone());
                witness_2.insert(k.clone(), v.clone());
            }
            let priv_diff = all_witness_vars
                .iter()
                .any(|v| witness_1.get(v) != witness_2.get(v));
            if priv_diff
                && verify_full_witness(polys, &BTreeMap::new(), &witness_1, prime)
                && verify_full_witness(polys, &BTreeMap::new(), &witness_2, prime)
            {
                return Some(Ac4Result::UnderConstrained {
                    free_vars,
                    witness_1,
                    witness_2,
                });
            }
        }
    }
    None
}

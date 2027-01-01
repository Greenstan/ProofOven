use std::collections::{BTreeMap, BTreeSet};

use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Zero};

use crate::SolverBudget;

use super::ac4::Ac4Result;
use super::ac4_sparse::{ProvenanceGraph, SparseLinRow, sparse_rref_fp};
use super::ac4_universal_fd::check_finite_domain_uniqueness;
use super::ac4_universal_probe::probe_universal_counterexample;
use super::field::{mod_add, mod_inv, mod_norm};
use super::poly::FpPoly;
use super::univariate::univariate_roots;

pub(super) enum UniversalCheck {
    ProvedUnique,
    CounterExample(Ac4Result),
    Inconclusive(String),
}

/// Extract a univariate coefficient list `coeffs[d]` of `var^d` if `poly` involves only `var`.
pub(super) fn poly_as_univariate_coeffs(poly: &FpPoly, var: &str) -> Option<Vec<BigInt>> {
    let mut deg = 0usize;
    for m in poly.terms.keys() {
        for (v, &e) in &m.0 {
            if v != var {
                return None;
            }
            deg = deg.max(e as usize);
        }
    }
    let mut coeffs = vec![BigInt::zero(); deg + 1];
    for (m, c) in &poly.terms {
        let e = m.0.get(var).copied().unwrap_or(0) as usize;
        coeffs[e] = mod_add(&coeffs[e], c, &poly.prime);
    }
    Some(coeffs)
}

/// Check if `poly` determines `var` uniquely as a function of `known` via:
/// - linear `c * var + R(known) == 0` with non-zero constant `c` in `F_p`, OR
/// - bijective power `c * var^k + R(known) == 0` with non-zero constant `c` and `gcd(k, p-1) == 1`.
pub(super) fn poly_uniquely_defines_var(
    poly: &FpPoly,
    var: &str,
    known: &BTreeSet<String>,
    prime: &BigInt,
) -> Option<(u32, BigInt)> {
    let mut nonzero_exps: BTreeMap<u32, Option<BigInt>> = BTreeMap::new();
    for (m, c) in &poly.terms {
        let exp = m.0.get(var).copied().unwrap_or(0);
        if exp == 0 {
            if m.0.keys().any(|v| !known.contains(v)) {
                return None;
            }
            continue;
        }
        // Any monomial containing `var` must have constant coefficient (no other vars).
        if m.0.len() > 1 {
            return None;
        }
        let slot = nonzero_exps.entry(exp).or_insert_with(|| Some(BigInt::zero()));
        if let Some(prev) = slot {
            *prev = mod_add(prev, c, prime);
        }
    }
    nonzero_exps.retain(|_, v| v.as_ref().is_some_and(|x| !x.is_zero()));
    if nonzero_exps.len() != 1 {
        return None;
    }
    let (&exp, coeff_opt) = nonzero_exps.iter().next()?;
    let coeff = coeff_opt.clone()?;
    if mod_inv(&coeff, prime).is_none() {
        return None;
    }
    let p_minus_1 = prime - BigInt::one();
    if exp == 1 || BigInt::from(exp).gcd(&p_minus_1).is_one() {
        Some((exp, coeff))
    } else {
        None
    }
}

/// Compute the symbolic functional-determination closure starting from `initial_known`
/// using an O(nnz) worklist for single-variable elimination (constant-coefficient linear,
/// bijective powers `gcd(k, p-1) == 1`, and unique-root purely univariate equations),
/// coupled with sparse constant-coefficient RREF for simultaneous linear subsystems.
pub(super) fn compute_determined_closure(
    polys: &[FpPoly],
    initial_known: &BTreeSet<String>,
    target_vars: &BTreeSet<String>,
    prime: &BigInt,
    budget: SolverBudget,
) -> BTreeSet<String> {
    use std::collections::VecDeque;

    let mut determined = initial_known.clone();
    let mut var_to_polys: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    let mut und_vars_of_poly: Vec<BTreeSet<String>> = vec![BTreeSet::new(); polys.len()];
    let mut queue: VecDeque<usize> = VecDeque::new();
    let mut in_queue: Vec<bool> = vec![false; polys.len()];

    for (idx, p) in polys.iter().enumerate() {
        if p.is_zero() {
            continue;
        }
        for m in p.terms.keys() {
            for v in m.0.keys() {
                if !determined.contains(v) && und_vars_of_poly[idx].insert(v.clone()) {
                    var_to_polys.entry(v.clone()).or_default().push(idx);
                }
            }
        }
        if und_vars_of_poly[idx].len() == 1 {
            queue.push_back(idx);
            in_queue[idx] = true;
        }
    }

    let mark_determined = |v: String,
                           determined: &mut BTreeSet<String>,
                           var_to_polys: &BTreeMap<String, Vec<usize>>,
                           und_vars_of_poly: &mut [BTreeSet<String>],
                           queue: &mut VecDeque<usize>,
                           in_queue: &mut [bool]| {
        if !determined.insert(v.clone()) {
            return;
        }
        if let Some(adj) = var_to_polys.get(&v) {
            for &pidx in adj {
                und_vars_of_poly[pidx].remove(&v);
                if und_vars_of_poly[pidx].len() == 1 && !in_queue[pidx] {
                    queue.push_back(pidx);
                    in_queue[pidx] = true;
                }
            }
        }
    };

    let mut prov = ProvenanceGraph::default();
    let mut checked_uni: BTreeSet<usize> = BTreeSet::new();

    loop {
        // Rule 1a: O(nnz) worklist propagation for polynomials with 1 undetermined var.
        while let Some(idx) = queue.pop_front() {
            in_queue[idx] = false;
            if target_vars.is_subset(&determined) {
                return determined;
            }
            if und_vars_of_poly[idx].len() != 1 {
                continue;
            }
            let Some(v) = und_vars_of_poly[idx].iter().next().cloned() else {
                continue;
            };
            let p = &polys[idx];
            if poly_uniquely_defines_var(p, &v, &determined, prime).is_some() {
                mark_determined(
                    v,
                    &mut determined,
                    &var_to_polys,
                    &mut und_vars_of_poly,
                    &mut queue,
                    &mut in_queue,
                );
                continue;
            }
            if checked_uni.insert(idx)
                && let Some(coeffs) = poly_as_univariate_coeffs(p, &v)
                && let Some(roots) = univariate_roots(&coeffs, prime, budget.max_steps.min(2_000))
                && roots.len() == 1
            {
                mark_determined(
                    v,
                    &mut determined,
                    &var_to_polys,
                    &mut und_vars_of_poly,
                    &mut queue,
                    &mut in_queue,
                );
            }
        }

        if target_vars.is_subset(&determined) {
            break;
        }

        // Rule 1b: Coupled constant-coefficient linear system in undetermined variables
        // (RHS may be arbitrary polynomials over `determined`).
        let mut col_to_var: Vec<String> = Vec::new();
        let mut var_to_col: BTreeMap<String, usize> = BTreeMap::new();
        let mut lin_rows: Vec<SparseLinRow> = Vec::new();

        for (idx, p) in polys.iter().enumerate() {
            if und_vars_of_poly[idx].is_empty() {
                continue;
            }
            let mut row_coeffs: BTreeMap<String, BigInt> = BTreeMap::new();
            let mut ok = true;
            for (m, c) in &p.terms {
                let mut und_var: Option<&str> = None;
                let mut und_deg = 0u32;
                let mut has_det = false;
                for (v, &e) in &m.0 {
                    if !determined.contains(v) {
                        und_deg += e;
                        und_var = Some(v.as_str());
                    } else {
                        has_det = true;
                    }
                }
                if und_deg == 0 {
                    continue;
                }
                if und_deg == 1 && !has_det {
                    let Some(vn) = und_var else {
                        ok = false;
                        break;
                    };
                    let updated = match row_coeffs.get(vn) {
                        Some(prev) => mod_add(prev, c, prime),
                        None => mod_norm(c, prime),
                    };
                    if updated.is_zero() {
                        row_coeffs.remove(vn);
                    } else {
                        row_coeffs.insert(vn.to_string(), updated);
                    }
                } else {
                    ok = false;
                    break;
                }
            }
            if ok && !row_coeffs.is_empty() {
                let mut id_coeffs = BTreeMap::new();
                for (vn, c) in row_coeffs {
                    let col = *var_to_col.entry(vn.clone()).or_insert_with(|| {
                        let id = col_to_var.len();
                        col_to_var.push(vn);
                        id
                    });
                    id_coeffs.insert(col, c);
                }
                let pid = prov.new_leaf(idx);
                lin_rows.push(SparseLinRow {
                    coeffs: id_coeffs,
                    rhs: BigInt::zero(),
                    prov_id: pid,
                });
            }
        }

        if lin_rows.is_empty() || col_to_var.is_empty() {
            break;
        }
        let nl_freq = vec![0usize; col_to_var.len()];
        let mut newly_added: Vec<String> = Vec::new();
        if let Ok((solved_consts, _)) =
            sparse_rref_fp(lin_rows, col_to_var.len(), &nl_freq, &mut prov, prime)
        {
            for (col, _) in solved_consts {
                newly_added.push(col_to_var[col].clone());
            }
        }
        if newly_added.is_empty() {
            break;
        }
        for v in newly_added {
            mark_determined(
                v,
                &mut determined,
                &var_to_polys,
                &mut und_vars_of_poly,
                &mut queue,
                &mut in_queue,
            );
        }
    }

    determined
}

pub(super) fn verify_universal_uniqueness(
    polys: &[FpPoly],
    public_vars: &BTreeSet<String>,
    all_witness_vars: &BTreeSet<String>,
    base_pub: Option<&BTreeMap<String, BigInt>>,
    private_vars: &[String],
    prime: &BigInt,
    budget: SolverBudget,
) -> UniversalCheck {
    // 1. Symbolic universal uniqueness proof (fast linear/bijective/univariate closure).
    let determined = compute_determined_closure(polys, public_vars, all_witness_vars, prime, budget);
    if all_witness_vars.is_subset(&determined) {
        return UniversalCheck::ProvedUnique;
    }

    // 2. Exact finite-domain injectivity check (handles boolean bit-decompositions like
    //    FieldToBits over small primes vs Circuit A over F_97).
    if let Some(res) = check_finite_domain_uniqueness(
        polys,
        public_vars,
        all_witness_vars,
        &determined,
        base_pub,
        private_vars,
        prime,
        budget,
    ) {
        return res;
    }

    // 3. Directed multi-point / degeneracy-root counterexample probing.
    if let Some(cex) = probe_universal_counterexample(
        polys,
        public_vars,
        all_witness_vars,
        base_pub,
        private_vars,
        prime,
        budget,
    ) {
        return UniversalCheck::CounterExample(cex);
    }

    // 4. Fail closed: never certify UniquelyDetermined from a single public point.
    let mut rem: Vec<String> = all_witness_vars
        .difference(&determined)
        .cloned()
        .collect();
    rem.sort();
    UniversalCheck::Inconclusive(format!(
        "universal uniqueness over all public inputs could not be symbolically proved for witness variable(s): [{}]",
        rem.join(", ")
    ))
}

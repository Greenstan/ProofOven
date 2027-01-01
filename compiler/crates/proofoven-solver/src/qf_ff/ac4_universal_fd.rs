use std::collections::{BTreeMap, BTreeSet};

use num_bigint::BigInt;
use num_traits::{One, Zero};

use crate::SolverBudget;

use super::ac4::Ac4Result;
use super::ac4_point::solve_ac4_at_point;
use super::ac4_sparse::verify_full_witness;
use super::ac4_universal::{
    UniversalCheck, compute_determined_closure, poly_as_univariate_coeffs,
    poly_uniquely_defines_var,
};
use super::field::{mod_add, mod_inv, mod_mul, mod_neg, mod_norm};
use super::poly::FpPoly;
use super::solver::eval_poly_checked;
use super::univariate::univariate_roots;

/// Evaluate a uniquely defining equation `c * target^exp + rest(known) == 0`
/// for `target` mod `prime`, where `exp == 1` or `gcd(exp, p - 1) == 1`.
/// Returns `None` if any variable in `rest` is missing from `known` or the
/// equation does not match the expected single-power form.
fn solve_defining_var_value(
    poly: &FpPoly,
    target: &str,
    exp: u32,
    known: &BTreeMap<String, BigInt>,
    prime: &BigInt,
) -> Option<BigInt> {
    if exp == 0 {
        return None;
    }
    let mut target_coeff = BigInt::zero();
    let mut rest_val = BigInt::zero();
    for (m, c) in &poly.terms {
        if let Some(&e) = m.0.get(target) {
            if e != exp || m.0.len() != 1 {
                return None;
            }
            target_coeff = mod_add(&target_coeff, c, prime);
        } else {
            let mut tv = c.clone();
            for (v, &e) in &m.0 {
                let val = mod_norm(known.get(v)?, prime);
                let pwr = val.modpow(&BigInt::from(e), prime);
                tv = mod_mul(&tv, &pwr, prime);
            }
            rest_val = mod_add(&rest_val, &tv, prime);
        }
    }
    let inv = mod_inv(&target_coeff, prime)?;
    let rhs = mod_mul(&mod_neg(&rest_val, prime), &inv, prime);
    if exp == 1 || *prime == BigInt::from(2) {
        return Some(rhs);
    }
    let p_minus_1 = prime - BigInt::one();
    let exp_inv = mod_inv(&BigInt::from(exp), &p_minus_1)?;
    Some(rhs.modpow(&exp_inv, prime))
}

/// Exact exhaustive injectivity check when all remaining undetermined witness variables
/// belong to small univariate finite domains (e.g. boolean bits `b_i*(b_i - 1) == 0`) with
/// Cartesian product `<= 1024`, and every variable referenced by `rem_polys` (including
/// any already-`determined` witness variables and public variables) can be uniquely
/// derived from `fd_domains` via an exact deterministic evaluation plan over `polys`.
pub(super) fn check_finite_domain_uniqueness(
    polys: &[FpPoly],
    public_vars: &BTreeSet<String>,
    all_witness_vars: &BTreeSet<String>,
    determined: &BTreeSet<String>,
    base_pub: Option<&BTreeMap<String, BigInt>>,
    private_vars: &[String],
    prime: &BigInt,
    budget: SolverBudget,
) -> Option<UniversalCheck> {
    use std::collections::VecDeque;

    let rem_polys: Vec<&FpPoly> = polys
        .iter()
        .filter(|p| {
            !p.is_zero()
                && p.terms
                    .keys()
                    .any(|m| m.0.keys().any(|v| !determined.contains(v)))
        })
        .collect();
    if rem_polys.is_empty() {
        return None;
    }

    // Collect univariate domains of size <= 2 on undetermined witness variables.
    let mut fd_domains: BTreeMap<String, Vec<BigInt>> = BTreeMap::new();
    for p in &rem_polys {
        let vars = p.vars();
        if vars.len() != 1 {
            continue;
        }
        let v = vars.into_iter().next()?;
        if !all_witness_vars.contains(&v) || determined.contains(&v) {
            continue;
        }
        if let Some(coeffs) = poly_as_univariate_coeffs(p, &v)
            && let Some(roots) = univariate_roots(&coeffs, prime, budget.max_steps.min(2_000))
            && roots.len() <= 2
        {
            fd_domains
                .entry(v)
                .and_modify(|cur| cur.retain(|r| roots.contains(r)))
                .or_insert(roots);
        }
    }
    if fd_domains.is_empty() {
        return None;
    }
    let mut prod: usize = 1;
    for dom in fd_domains.values() {
        if dom.is_empty() {
            return None;
        }
        prod = prod.checked_mul(dom.len())?;
        if prod > 1_024 {
            return None;
        }
    }

    // Confirm that fixing (public_vars ∪ fd_domains) uniquely determines every witness var.
    let mut with_fd = determined.clone();
    for v in fd_domains.keys() {
        with_fd.insert(v.clone());
    }
    let covered = compute_determined_closure(polys, &with_fd, all_witness_vars, prime, budget);
    if !all_witness_vars.is_subset(&covered) {
        return None;
    }

    // Collect all variables referenced by `rem_polys` (public, already-determined witness,
    // and any remaining undetermined witness variables). Every one must be present in
    // `assign` before evaluating `rem_polys`.
    let mut pub_in_rem: BTreeSet<String> = BTreeSet::new();
    let mut det_in_rem: BTreeSet<String> = BTreeSet::new();
    let mut all_rem_vars: BTreeSet<String> = BTreeSet::new();
    for p in &rem_polys {
        for v in p.vars() {
            if public_vars.contains(&v) {
                pub_in_rem.insert(v.clone());
            } else if determined.contains(&v) {
                det_in_rem.insert(v.clone());
            }
            all_rem_vars.insert(v);
        }
    }
    let needed: BTreeSet<String> = pub_in_rem
        .iter()
        .cloned()
        .chain(det_in_rem.iter().cloned())
        .chain(
            all_witness_vars
                .iter()
                .filter(|v| !fd_domains.contains_key(*v) && !determined.contains(*v))
                .cloned(),
        )
        .collect();

    // Build an exact forward deterministic evaluation plan over ALL non-zero `polys`
    // starting from `fd_domains`, covering both `needed` (incl. `determined` witness
    // variables like `d = p0^2` referenced by `rem_polys`) and all vars in `rem_polys`.
    let mut known_vars: BTreeSet<String> = fd_domains.keys().cloned().collect();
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
                if !known_vars.contains(v) && und_vars_of_poly[idx].insert(v.clone()) {
                    var_to_polys.entry(v.clone()).or_default().push(idx);
                }
            }
        }
        if und_vars_of_poly[idx].len() == 1 {
            queue.push_back(idx);
            in_queue[idx] = true;
        }
    }

    let mut raw_plan: Vec<(String, usize, u32)> = Vec::new();
    while !needed.is_subset(&known_vars) || !all_rem_vars.is_subset(&known_vars) {
        let Some(idx) = queue.pop_front() else {
            return None;
        };
        in_queue[idx] = false;
        if und_vars_of_poly[idx].len() != 1 {
            continue;
        }
        let Some(target) = und_vars_of_poly[idx].iter().next().cloned() else {
            continue;
        };
        if let Some((exp, _)) = poly_uniquely_defines_var(&polys[idx], &target, &known_vars, prime)
            && known_vars.insert(target.clone())
        {
            raw_plan.push((target.clone(), idx, exp));
            if let Some(adj) = var_to_polys.get(&target) {
                for &pidx in adj {
                    und_vars_of_poly[pidx].remove(&target);
                    if und_vars_of_poly[pidx].len() == 1 && !in_queue[pidx] {
                        queue.push_back(pidx);
                        in_queue[pidx] = true;
                    }
                }
            }
        }
    }

    // Backward-slice `raw_plan` so only equations actually needed for `needed ∪ all_rem_vars`
    // are executed during enumeration.
    let mut required: BTreeSet<String> = needed
        .union(&all_rem_vars)
        .filter(|v| !fd_domains.contains_key(*v))
        .cloned()
        .collect();
    let mut solve_plan: Vec<(String, usize, u32)> = Vec::new();
    for (target, pidx, exp) in raw_plan.into_iter().rev() {
        if required.contains(&target) {
            for v in polys[pidx].vars() {
                if v != target && !fd_domains.contains_key(&v) {
                    required.insert(v);
                }
            }
            solve_plan.push((target, pidx, exp));
        }
    }
    solve_plan.reverse();

    // Every public variable participating in `rem_polys` or in any step of `solve_plan`
    // must be included in the collision key so distinct public inputs never alias.
    let mut key_pub_set: BTreeSet<String> = pub_in_rem;
    for (target, pidx, _) in &solve_plan {
        if public_vars.contains(target) {
            key_pub_set.insert(target.clone());
        }
        for v in polys[*pidx].vars() {
            if public_vars.contains(&v) {
                key_pub_set.insert(v);
            }
        }
    }
    let key_pub_vars: Vec<String> = key_pub_set.into_iter().collect();

    let fd_vars: Vec<(String, Vec<BigInt>)> = fd_domains.into_iter().collect();
    let mut seen_pub: BTreeMap<Vec<BigInt>, BTreeMap<String, BigInt>> = BTreeMap::new();
    let mut tuple_idx = vec![0usize; fd_vars.len()];

    loop {
        let mut assign: BTreeMap<String, BigInt> = BTreeMap::new();
        for (i, (v, dom)) in fd_vars.iter().enumerate() {
            assign.insert(v.clone(), dom[tuple_idx[i]].clone());
        }
        let mut ok = true;
        for (target, pidx, exp) in &solve_plan {
            let Some(val) = solve_defining_var_value(&polys[*pidx], target, *exp, &assign, prime)
            else {
                ok = false;
                break;
            };
            assign.insert(target.clone(), val);
        }
        let mut rem_satisfied = ok;
        if rem_satisfied {
            for p in &rem_polys {
                // Fail closed if any variable in `rem_polys` is ever missing from `assign`.
                let Some(val) = eval_poly_checked(p, &assign) else {
                    return None;
                };
                if !val.is_zero() {
                    rem_satisfied = false;
                    break;
                }
            }
        }
        if rem_satisfied {
            let mut pub_key = Vec::with_capacity(key_pub_vars.len());
            for pv in &key_pub_vars {
                let Some(val) = assign.get(pv) else {
                    return None;
                };
                pub_key.push(val.clone());
            }
            if let Some(prev_assign) = seen_pub.get(&pub_key) {
                let differs = fd_vars
                    .iter()
                    .any(|(v, _)| prev_assign.get(v) != assign.get(v));
                if differs {
                    // Build complete verified counterexample public assignment.
                    let mut cex_pub = BTreeMap::new();
                    for pv in public_vars {
                        let val = assign
                            .get(pv)
                            .or_else(|| base_pub.and_then(|bp| bp.get(pv)))
                            .cloned()
                            .unwrap_or_else(BigInt::zero);
                        cex_pub.insert(pv.clone(), val);
                    }
                    // Prefer full solve_ac4_at_point verification so all `determined` vars match.
                    if let Ac4Result::UnderConstrained {
                        free_vars,
                        mut witness_1,
                        mut witness_2,
                    } = solve_ac4_at_point(polys, &cex_pub, private_vars, prime, budget)
                    {
                        if base_pub != Some(&cex_pub) {
                            for (k, v) in &cex_pub {
                                witness_1.insert(k.clone(), v.clone());
                                witness_2.insert(k.clone(), v.clone());
                            }
                        }
                        if verify_full_witness(polys, &cex_pub, &witness_1, prime)
                            && verify_full_witness(polys, &cex_pub, &witness_2, prime)
                            && witness_1 != witness_2
                        {
                            return Some(UniversalCheck::CounterExample(
                                Ac4Result::UnderConstrained {
                                    free_vars,
                                    witness_1,
                                    witness_2,
                                },
                            ));
                        }
                    }
                    // Fallback: directly verify the two colliding assignments if all polys hold
                    // with every variable explicitly assigned (no silent-zero defaults).
                    let mut w1 = prev_assign.clone();
                    let mut w2 = assign.clone();
                    for (k, v) in &cex_pub {
                        w1.entry(k.clone()).or_insert_with(|| v.clone());
                        w2.entry(k.clone()).or_insert_with(|| v.clone());
                    }
                    if verify_full_witness(polys, &cex_pub, &w1, prime)
                        && verify_full_witness(polys, &cex_pub, &w2, prime)
                        && w1 != w2
                    {
                        let free_vars: Vec<String> = all_witness_vars
                            .iter()
                            .filter(|v| w1.get(*v) != w2.get(*v))
                            .cloned()
                            .collect();
                        if !free_vars.is_empty() {
                            return Some(UniversalCheck::CounterExample(
                                Ac4Result::UnderConstrained {
                                    free_vars,
                                    witness_1: w1,
                                    witness_2: w2,
                                },
                            ));
                        }
                    }
                    return Some(UniversalCheck::Inconclusive(
                        "detected finite-domain witness collision across public inputs".to_string(),
                    ));
                }
            } else {
                seen_pub.insert(pub_key, assign);
            }
        }

        // Advance odometer.
        let mut carry = true;
        for i in 0..fd_vars.len() {
            if carry {
                tuple_idx[i] += 1;
                if tuple_idx[i] < fd_vars[i].1.len() {
                    carry = false;
                } else {
                    tuple_idx[i] = 0;
                }
            }
        }
        if carry {
            break;
        }
    }

    if !seen_pub.is_empty() {
        Some(UniversalCheck::ProvedUnique)
    } else {
        None
    }
}

use std::collections::{BTreeMap, BTreeSet};

use num_bigint::BigInt;
use num_traits::{One, Zero};

use crate::SolverBudget;

use super::field::{is_prime_bigint, mod_add, mod_inv, mod_mul, mod_neg, mod_norm};
use super::groebner::{GroebnerResult, groebner_basis};
use super::monomial::Monomial;
use super::poly::FpPoly;
use super::univariate::univariate_roots;

// ============================================================================
// Multivariate `QF_FF` Solver & Witness Uniqueness Checker
// ============================================================================

/// Result of `solve_qfff`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum QfFfResult {
    Sat(BTreeMap<String, BigInt>),
    Unsat,
    Unknown,
}

/// Result of `check_qfff_uniqueness`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum UniquenessResult {
    /// No valid witness exists for the given public assignment.
    Unsat,
    /// Exactly one witness exists for `private_vars`.
    Unique(BTreeMap<String, BigInt>),
    /// Two concretely verified distinct witnesses exist (`witness1 != witness2` mod p).
    NonUnique {
        witness1: BTreeMap<String, BigInt>,
        witness2: BTreeMap<String, BigInt>,
    },
    /// Budget exceeded or indeterminate.
    Unknown,
}

/// Evaluate a polynomial mod `p`, returning `None` if any variable occurring in
/// `poly` is absent from `assignment` (never silently defaults missing vars to `0`).
pub(super) fn eval_poly_checked(poly: &FpPoly, assignment: &BTreeMap<String, BigInt>) -> Option<BigInt> {
    let mut acc = BigInt::zero();
    for (m, c) in &poly.terms {
        let mut term_val = c.clone();
        for (v, &e) in &m.0 {
            let raw = assignment.get(v)?;
            let v_val = mod_norm(raw, &poly.prime);
            let pwr = if e == 1 {
                v_val
            } else if e == 2 {
                mod_mul(&v_val, &v_val, &poly.prime)
            } else {
                v_val.modpow(&BigInt::from(e), &poly.prime)
            };
            term_val = mod_mul(&term_val, &pwr, &poly.prime);
        }
        acc = mod_add(&acc, &term_val, &poly.prime);
    }
    Some(acc)
}

fn verify_qfff_model(
    polys: &[FpPoly],
    model: &BTreeMap<String, BigInt>,
    prime: &BigInt,
) -> bool {
    let norm_model: BTreeMap<String, BigInt> = model
        .iter()
        .map(|(k, v)| (k.clone(), mod_norm(v, prime)))
        .collect();
    polys
        .iter()
        .all(|p| eval_poly_checked(p, &norm_model).is_some_and(|v| v.is_zero()))
}

/// Find a linear equation `c * var + rest = 0` where `var` does not appear in `rest`,
/// returning `(var, -c^{-1} * rest)`.
fn find_linear_elimination(basis: &[FpPoly]) -> Option<(String, FpPoly)> {
    for p in basis {
        if p.terms.len() < 2 {
            continue;
        }
        // Check variables appearing in `p` with maximum degree 1 and alone in a single term.
        let vars = p.vars();
        for v in vars {
            let mut v_coeff: Option<BigInt> = None;
            let mut linear_ok = true;
            for (m, c) in &p.terms {
                if let Some(&e) = m.0.get(&v) {
                    if e == 1 && m.0.len() == 1 {
                        v_coeff = Some(c.clone());
                    } else {
                        linear_ok = false;
                        break;
                    }
                }
            }
            if linear_ok && let Some(vc) = v_coeff {
                let Some(inv) = mod_inv(&vc, &p.prime) else {
                    continue;
                };
                let neg_inv = mod_neg(&inv, &p.prime);
                let mut rest_terms = Vec::new();
                for (m, c) in &p.terms {
                    if !m.0.contains_key(&v) {
                        rest_terms.push((m.clone(), mod_mul(c, &neg_inv, &p.prime)));
                    }
                }
                let rhs = FpPoly::from_terms(rest_terms, p.prime.clone());
                return Some((v, rhs));
            }
        }
    }
    None
}

/// Substitute `var = expr` into `poly`, returning `None` if intermediate degree
/// exceeds `max_degree`.
pub(super) fn substitute_poly(poly: &FpPoly, var: &str, expr: &FpPoly, max_degree: u32) -> Option<FpPoly> {
    let mut acc = FpPoly::zero(poly.prime.clone());
    for (m, c) in &poly.terms {
        if let Some(&e) = m.0.get(var) {
            let mut rem_map = m.0.clone();
            rem_map.remove(var);
            let rem_mono = Monomial(rem_map);
            let mut term = FpPoly::from_terms(
                std::iter::once((rem_mono, c.clone())),
                poly.prime.clone(),
            );
            if term
                .total_degree()
                .saturating_add(expr.total_degree().saturating_mul(e))
                > max_degree
            {
                return None;
            }
            let expr_pow = expr.pow(e);
            if term.total_degree().saturating_add(expr_pow.total_degree()) > max_degree {
                return None;
            }
            term = term.mul(&expr_pow);
            acc = acc.add(&term);
        } else {
            let term = FpPoly::from_terms(
                std::iter::once((m.clone(), c.clone())),
                poly.prime.clone(),
            );
            acc = acc.add(&term);
        }
    }
    Some(acc)
}

fn solve_qfff_inner(
    polys: &[FpPoly],
    all_vars: &BTreeSet<String>,
    prime: &BigInt,
    budget: SolverBudget,
    nodes_left: &mut usize,
) -> QfFfResult {
    if *nodes_left == 0 {
        return QfFfResult::Unknown;
    }
    *nodes_left -= 1;

    let basis = match groebner_basis(polys, prime, budget) {
        GroebnerResult::Basis(b) => b,
        GroebnerResult::BudgetExceeded => return QfFfResult::Unknown,
    };

    // 1. Exact Hilbert Nullstellensatz certificate: `1 in G` => UNSAT.
    if basis.iter().any(FpPoly::is_nonzero_constant) {
        return QfFfResult::Unsat;
    }

    // 2. Empty basis => every assignment is valid (assign remaining vars to 0).
    if basis.is_empty() {
        let mut model = BTreeMap::new();
        for v in all_vars {
            model.insert(v.clone(), BigInt::zero());
        }
        return QfFfResult::Sat(model);
    }

    // 3. Look for the lowest-degree univariate polynomial in `basis`.
    let mut best_uni: Option<(u32, String, Vec<BigInt>)> = None;
    for g in &basis {
        if let Some((var, coeffs)) = g.as_univariate() {
            let deg = g.total_degree();
            if best_uni.as_ref().is_none_or(|(bd, _, _)| deg < *bd) {
                best_uni = Some((deg, var, coeffs));
            }
        }
    }

    if let Some((_, var, coeffs)) = best_uni {
        let Some(roots) = univariate_roots(&coeffs, prime, budget.max_steps) else {
            return QfFfResult::Unknown;
        };
        if roots.is_empty() {
            return QfFfResult::Unsat;
        }
        let mut any_unknown = false;
        let mut rem_vars = all_vars.clone();
        rem_vars.remove(&var);
        for r in roots {
            let next_polys: Vec<FpPoly> = basis.iter().map(|g| g.substitute(&var, &r)).collect();
            match solve_qfff_inner(&next_polys, &rem_vars, prime, budget, nodes_left) {
                QfFfResult::Sat(mut sub_model) => {
                    sub_model.insert(var, r);
                    return QfFfResult::Sat(sub_model);
                }
                QfFfResult::Unsat => {}
                QfFfResult::Unknown => {
                    any_unknown = true;
                }
            }
        }
        return if any_unknown {
            QfFfResult::Unknown
        } else {
            QfFfResult::Unsat
        };
    }

    // 4. Try linear elimination `v = rhs(other vars)` when no univariate poly is present.
    if let Some((var, rhs)) = find_linear_elimination(&basis) {
        let mut next_polys = Vec::with_capacity(basis.len());
        let mut ok = true;
        for g in &basis {
            match substitute_poly(g, &var, &rhs, budget.max_degree) {
                Some(sub) => {
                    if !sub.is_zero() {
                        next_polys.push(sub);
                    }
                }
                None => {
                    ok = false;
                    break;
                }
            }
        }
        if ok {
            let mut rem_vars = all_vars.clone();
            rem_vars.remove(&var);
            match solve_qfff_inner(&next_polys, &rem_vars, prime, budget, nodes_left) {
                QfFfResult::Sat(mut sub_model) => {
                    let Some(val) = eval_poly_checked(&rhs, &sub_model) else {
                        return QfFfResult::Unknown;
                    };
                    sub_model.insert(var, val);
                    return QfFfResult::Sat(sub_model);
                }
                QfFfResult::Unsat => return QfFfResult::Unsat,
                QfFfResult::Unknown => return QfFfResult::Unknown,
            }
        }
    }

    // 5. Underdetermined / coupled fallback: probe a small set of values for a
    //    variable to find a concrete `Sat` witness (never falsely claims `Unsat`!).
    let Some(pick_var) = basis
        .iter()
        .flat_map(FpPoly::vars)
        .next()
    else {
        return QfFfResult::Unknown;
    };
    let mut rem_vars = all_vars.clone();
    rem_vars.remove(&pick_var);

    let max_probes = 8usize.min(budget.max_nodes);
    let mut tested_all_field = true;
    for probe_i in 0..max_probes {
        let val = BigInt::from(probe_i);
        if &val >= prime {
            break;
        }
        let next_polys: Vec<FpPoly> = basis.iter().map(|g| g.substitute(&pick_var, &val)).collect();
        match solve_qfff_inner(&next_polys, &rem_vars, prime, budget, nodes_left) {
            QfFfResult::Sat(mut sub_model) => {
                sub_model.insert(pick_var, val);
                return QfFfResult::Sat(sub_model);
            }
            QfFfResult::Unsat => {}
            QfFfResult::Unknown => {
                tested_all_field = false;
            }
        }
    }
    if tested_all_field && BigInt::from(max_probes) >= *prime {
        QfFfResult::Unsat
    } else {
        QfFfResult::Unknown
    }
}

/// Solve a system of polynomial equations `p_i(x_1, ..., x_n) == 0 (mod prime)`.
///
/// Every returned `Sat(model)` is independently verified against all input
/// polynomials before returning.
pub fn solve_qfff(polys: &[FpPoly], prime: &BigInt, budget: SolverBudget) -> QfFfResult {
    if !is_prime_bigint(prime) || polys.iter().any(|p| p.prime != *prime) {
        return QfFfResult::Unknown;
    }
    let mut all_vars = BTreeSet::new();
    for p in polys {
        for v in p.vars() {
            all_vars.insert(v);
        }
    }
    let mut nodes_left = budget.max_nodes.max(1);
    match solve_qfff_inner(polys, &all_vars, prime, budget, &mut nodes_left) {
        QfFfResult::Sat(model) => {
            if verify_qfff_model(polys, &model, prime) {
                QfFfResult::Sat(model)
            } else {
                QfFfResult::Unknown
            }
        }
        other => other,
    }
}

/// Check whether a nonlinear finite-field constraint system has a unique
/// witness for `private_vars` given `public_assign`, or produce two concretely
/// verified distinct witnesses `w1 != w2 (mod prime)`.
///
/// Uses the algebraic Rabinovitch disequality encoding `t * (v - w1[v]) - 1 == 0`
/// over `F_p` for each private variable `v`.
pub fn check_qfff_uniqueness(
    polys: &[FpPoly],
    public_assign: &BTreeMap<String, BigInt>,
    private_vars: &[String],
    prime: &BigInt,
    budget: SolverBudget,
) -> UniquenessResult {
    if !is_prime_bigint(prime) || polys.iter().any(|p| p.prime != *prime) {
        return UniquenessResult::Unknown;
    }

    // 1. Substitute public inputs into the constraint system.
    let reduced_polys: Vec<FpPoly> = polys
        .iter()
        .map(|p| p.substitute_many(public_assign))
        .collect();

    // 2. Find a first witness `w1`.
    let w1_raw = match solve_qfff(&reduced_polys, prime, budget) {
        QfFfResult::Sat(m) => m,
        QfFfResult::Unsat => return UniquenessResult::Unsat,
        QfFfResult::Unknown => return UniquenessResult::Unknown,
    };

    let mut w1: BTreeMap<String, BigInt> = BTreeMap::new();
    for v in private_vars {
        let val = w1_raw
            .get(v)
            .map(|x| mod_norm(x, prime))
            .unwrap_or_else(BigInt::zero);
        w1.insert(v.clone(), val);
    }

    // Verify `w1` together with `public_assign` satisfies all original polynomials.
    let mut full_w1 = public_assign.clone();
    for (k, v) in &w1 {
        full_w1.insert(k.clone(), v.clone());
    }
    if !verify_qfff_model(polys, &full_w1, prime) {
        return UniquenessResult::Unknown;
    }

    // Choose a fresh auxiliary variable name not colliding with any existing variable.
    let mut aux_var = "__qf_ff_neq_inv".to_string();
    let mut existing_vars: BTreeSet<String> = private_vars.iter().cloned().collect();
    for p in polys {
        for v in p.vars() {
            existing_vars.insert(v);
        }
    }
    while existing_vars.contains(&aux_var) {
        aux_var.push('_');
    }

    // 3. For each private variable `v`, test whether `v != w1[v] (mod prime)` is satisfiable
    //    via the exact field encoding `aux_var * (v - w1[v]) - 1 == 0`.
    let mut any_unknown = false;
    for v in private_vars {
        let v_poly = FpPoly::var(v.clone(), prime.clone());
        let w1_val = FpPoly::constant(w1[v].clone(), prime.clone());
        let aux_poly = FpPoly::var(aux_var.clone(), prime.clone());
        let one_poly = FpPoly::constant(BigInt::one(), prime.clone());
        let neq_poly = aux_poly.mul(&v_poly.sub(&w1_val)).sub(&one_poly);

        let mut query = reduced_polys.clone();
        query.push(neq_poly);

        match solve_qfff(&query, prime, budget) {
            QfFfResult::Sat(sol) => {
                let mut w2: BTreeMap<String, BigInt> = BTreeMap::new();
                for pv in private_vars {
                    let val = sol
                        .get(pv)
                        .map(|x| mod_norm(x, prime))
                        .unwrap_or_else(BigInt::zero);
                    w2.insert(pv.clone(), val);
                }
                let mut full_w2 = public_assign.clone();
                for (k, val) in &w2 {
                    full_w2.insert(k.clone(), val.clone());
                }
                let distinct = private_vars
                    .iter()
                    .any(|pv| mod_norm(&w1[pv], prime) != mod_norm(&w2[pv], prime));
                if distinct && verify_qfff_model(polys, &full_w2, prime) {
                    return UniquenessResult::NonUnique {
                        witness1: w1,
                        witness2: w2,
                    };
                }
                any_unknown = true;
            }
            QfFfResult::Unsat => {}
            QfFfResult::Unknown => {
                any_unknown = true;
            }
        }
    }

    if any_unknown {
        UniquenessResult::Unknown
    } else {
        UniquenessResult::Unique(w1)
    }
}

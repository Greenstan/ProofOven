use num_bigint::BigInt;
use num_traits::One;

use crate::SolverBudget;

use super::field::{is_prime_bigint, mod_inv};
use super::poly::FpPoly;

// ============================================================================
// Bounded Buchberger Gröbner Basis
// ============================================================================

/// Result of bounded Gröbner basis computation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GroebnerResult {
    Basis(Vec<FpPoly>),
    BudgetExceeded,
}

fn s_polynomial(f: &FpPoly, g: &FpPoly) -> Option<FpPoly> {
    let Some((lm_f, lc_f)) = f.leading_term() else {
        return Some(FpPoly::zero(f.prime.clone()));
    };
    let Some((lm_g, lc_g)) = g.leading_term() else {
        return Some(FpPoly::zero(f.prime.clone()));
    };
    let lcm = lm_f.lcm(lm_g);
    let mf = lcm.div_exact(lm_f)?;
    let mg = lcm.div_exact(lm_g)?;
    let inv_f = mod_inv(lc_f, &f.prime)?;
    let inv_g = mod_inv(lc_g, &f.prime)?;
    let tf = f.mul_term(&mf, &inv_f);
    let tg = g.mul_term(&mg, &inv_g);
    Some(tf.sub(&tg))
}

/// Compute a reduced Gröbner basis for `polys` over `F_p` using Buchberger's
/// algorithm with Buchberger's first criterion (skipping coprime leading
/// monomials) and strict step, degree, and basis-size budgets.
///
/// If `1 in G` is detected at any point, immediately returns `Basis(vec![1])`
/// (an exact Hilbert Nullstellensatz certificate of unsatisfiability).
pub fn groebner_basis(
    polys: &[FpPoly],
    prime: &BigInt,
    budget: SolverBudget,
) -> GroebnerResult {
    if !is_prime_bigint(prime) || polys.iter().any(|p| p.prime != *prime) {
        return GroebnerResult::BudgetExceeded;
    }

    let mut basis: Vec<FpPoly> = Vec::new();
    for p in polys {
        if p.is_zero() {
            continue;
        }
        let m = p.make_monic();
        if m.leading_term().is_some_and(|(_, lc)| mod_inv(lc, prime).is_none()) {
            return GroebnerResult::BudgetExceeded;
        }
        if m.is_nonzero_constant() {
            return GroebnerResult::Basis(vec![FpPoly::constant(BigInt::one(), prime.clone())]);
        }
        if m.total_degree() > budget.max_degree {
            return GroebnerResult::BudgetExceeded;
        }
        basis.push(m);
    }

    if basis.len() > budget.max_basis_size {
        return GroebnerResult::BudgetExceeded;
    }

    // Critical pairs `(lcm_degree, i, j)` with `i < j`.
    let mut pairs: Vec<(u32, usize, usize)> = Vec::new();
    for i in 0..basis.len() {
        for j in (i + 1)..basis.len() {
            let (Some((lm_i, _)), Some((lm_j, _))) =
                (basis[i].leading_term(), basis[j].leading_term())
            else {
                continue;
            };
            if !lm_i.is_coprime(lm_j) {
                pairs.push((lm_i.lcm(lm_j).total_degree(), i, j));
            }
        }
    }

    let mut steps = 0usize;
    let mut skipped_by_degree = false;

    while !pairs.is_empty() {
        if steps >= budget.max_steps {
            return GroebnerResult::BudgetExceeded;
        }

        // Normal selection strategy: pick pair with smallest LCM total degree.
        let Some(best_idx) = pairs
            .iter()
            .enumerate()
            .min_by_key(|&(_, &(deg, i, j))| (deg, i, j))
            .map(|(idx, _)| idx)
        else {
            break;
        };
        let (lcm_deg, i, j) = pairs.swap_remove(best_idx);

        if lcm_deg > budget.max_degree {
            skipped_by_degree = true;
            continue;
        }

        steps += 1;
        let Some(sp) = s_polynomial(&basis[i], &basis[j]) else {
            return GroebnerResult::BudgetExceeded;
        };
        if sp.is_zero() {
            continue;
        }
        let (_, rem) = sp.div_rem(&basis);
        if rem.is_zero() {
            continue;
        }

        let rem_monic = rem.make_monic();
        if rem_monic
            .leading_term()
            .is_some_and(|(_, lc)| mod_inv(lc, prime).is_none())
        {
            return GroebnerResult::BudgetExceeded;
        }
        if rem_monic.is_nonzero_constant() {
            return GroebnerResult::Basis(vec![FpPoly::constant(BigInt::one(), prime.clone())]);
        }
        if rem_monic.total_degree() > budget.max_degree {
            return GroebnerResult::BudgetExceeded;
        }
        if basis.len() >= budget.max_basis_size {
            return GroebnerResult::BudgetExceeded;
        }

        let new_idx = basis.len();
        let Some((lm_new, _)) = rem_monic.leading_term() else {
            continue;
        };
        for (k, gk) in basis.iter().enumerate() {
            let Some((lm_k, _)) = gk.leading_term() else {
                continue;
            };
            if !lm_k.is_coprime(lm_new) {
                pairs.push((lm_k.lcm(lm_new).total_degree(), k, new_idx));
            }
        }
        basis.push(rem_monic);
    }

    if skipped_by_degree {
        return GroebnerResult::BudgetExceeded;
    }

    // Minimalize: remove generators whose leading monomial is divisible by another's.
    let mut minimal: Vec<FpPoly> = Vec::new();
    for i in 0..basis.len() {
        let Some((lm_i, _)) = basis[i].leading_term() else {
            continue;
        };
        let redundant = basis.iter().enumerate().any(|(j, gj)| {
            if i == j {
                return false;
            }
            let Some((lm_j, _)) = gj.leading_term() else {
                return false;
            };
            if lm_j == lm_i {
                j < i
            } else {
                lm_j.divides(lm_i)
            }
        });
        if !redundant {
            minimal.push(basis[i].clone());
        }
    }

    // Auto-reduce each generator modulo all other generators.
    let mut reduced: Vec<FpPoly> = minimal;
    for i in 0..reduced.len() {
        let others: Vec<FpPoly> = reduced
            .iter()
            .enumerate()
            .filter_map(|(j, g)| if j != i { Some(g.clone()) } else { None })
            .collect();
        let (_, r) = reduced[i].div_rem(&others);
        reduced[i] = r.make_monic();
    }
    reduced.retain(|g| !g.is_zero());

    GroebnerResult::Basis(reduced)
}

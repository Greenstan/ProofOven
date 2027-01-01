use std::collections::{BTreeMap, BTreeSet};

use num_bigint::BigInt;
use num_traits::{One, Zero};

use super::ac4::Ac4Result;
use super::field::{mod_add, mod_inv, mod_mul, mod_neg, mod_norm, mod_sub};
use super::monomial::Monomial;
use super::poly::FpPoly;
use super::solver::eval_poly_checked;

#[derive(Debug, Clone)]
pub(super) struct SparseLinRow {
    /// Non-zero coefficients `col_id -> coeff in [1, p)`.
    pub(super) coeffs: BTreeMap<usize, BigInt>,
    /// Right-hand side in `[0, p)` representing `sum(coeffs[c] * x_c) == rhs (mod p)`.
    pub(super) rhs: BigInt,
    /// Provenance node ID for O(1) dependency tracking during Gaussian elimination.
    pub(super) prov_id: usize,
}

#[derive(Debug, Default)]
pub(super) struct ProvenanceGraph {
    orig_row: Vec<Option<usize>>,
    parents: Vec<Vec<usize>>,
}

impl ProvenanceGraph {
    pub(super) fn new_leaf(&mut self, orig_idx: usize) -> usize {
        let id = self.orig_row.len();
        self.orig_row.push(Some(orig_idx));
        self.parents.push(Vec::new());
        id
    }

    fn link(&mut self, target_prov: usize, pivot_prov: usize) {
        self.parents[target_prov].push(pivot_prov);
    }

    fn collect_orig_rows(&self, root_prov: usize) -> Vec<usize> {
        let mut visited = BTreeSet::new();
        let mut origs = BTreeSet::new();
        let mut stack = vec![root_prov];
        while let Some(u) = stack.pop() {
            if !visited.insert(u) {
                continue;
            }
            if let Some(o) = self.orig_row[u] {
                origs.insert(o);
            }
            for &p in &self.parents[u] {
                if !visited.contains(&p) {
                    stack.push(p);
                }
            }
        }
        origs.into_iter().collect()
    }
}

pub(super) fn poly_to_sparse_linear(
    poly: &FpPoly,
    var_to_col: &BTreeMap<String, usize>,
    prov_id: usize,
    prime: &BigInt,
) -> Option<SparseLinRow> {
    let mut coeffs = BTreeMap::new();
    let mut const_term = BigInt::zero();
    for (m, c) in &poly.terms {
        let deg = m.total_degree();
        if deg == 0 {
            const_term = mod_add(&const_term, c, prime);
        } else if deg == 1 {
            let (var_name, _) = m.0.iter().next()?;
            let &col = var_to_col.get(var_name)?;
            let updated = match coeffs.get(&col) {
                Some(prev) => mod_add(prev, c, prime),
                None => mod_norm(c, prime),
            };
            if updated.is_zero() {
                coeffs.remove(&col);
            } else {
                coeffs.insert(col, updated);
            }
        } else {
            return None;
        }
    }
    let rhs = mod_neg(&const_term, prime);
    Some(SparseLinRow {
        coeffs,
        rhs,
        prov_id,
    })
}

pub(super) fn sparse_pivot_to_rhs_poly(
    pcol: usize,
    row: &SparseLinRow,
    col_to_var: &[String],
    prime: &BigInt,
) -> FpPoly {
    let mut raw = Vec::with_capacity(row.coeffs.len());
    if !row.rhs.is_zero() {
        raw.push((Monomial::one(), row.rhs.clone()));
    }
    for (&c, coeff) in &row.coeffs {
        if c != pcol {
            raw.push((Monomial::var(col_to_var[c].clone()), mod_neg(coeff, prime)));
        }
    }
    FpPoly::from_terms(raw, prime.clone())
}

pub(super) fn sparse_row_to_poly(row: &SparseLinRow, col_to_var: &[String], prime: &BigInt) -> FpPoly {
    let mut raw = Vec::with_capacity(row.coeffs.len() + 1);
    for (&c, coeff) in &row.coeffs {
        raw.push((Monomial::var(col_to_var[c].clone()), coeff.clone()));
    }
    if !row.rhs.is_zero() {
        raw.push((Monomial::one(), mod_neg(&row.rhs, prime)));
    }
    FpPoly::from_terms(raw, prime.clone())
}

/// Evaluate all RREF parametric pivot rows and fixed variables to lift a partial assignment
/// (covering free / nonlinear-core variables) to a complete witness map over all witness vars.
pub(super) fn lift_witness(
    base_assign: &BTreeMap<String, BigInt>,
    fixed_vars: &BTreeMap<String, BigInt>,
    parametric_pivots: &[(usize, SparseLinRow)],
    col_to_var: &[String],
    all_witness_vars: &BTreeSet<String>,
    prime: &BigInt,
) -> BTreeMap<String, BigInt> {
    let mut out = BTreeMap::new();
    for v in all_witness_vars {
        if let Some(val) = fixed_vars.get(v) {
            out.insert(v.clone(), mod_norm(val, prime));
        } else if let Some(val) = base_assign.get(v) {
            out.insert(v.clone(), mod_norm(val, prime));
        } else {
            out.insert(v.clone(), BigInt::zero());
        }
    }
    // Evaluate every RREF pivot variable from the free variables.
    for (pcol, row) in parametric_pivots {
        let mut acc = row.rhs.clone();
        for (&c, coeff) in &row.coeffs {
            if c == *pcol {
                continue;
            }
            let v_val = out
                .get(&col_to_var[c])
                .cloned()
                .unwrap_or_else(BigInt::zero);
            if !v_val.is_zero() {
                let prod = mod_mul(coeff, &v_val, prime);
                acc = mod_sub(&acc, &prod, prime);
            }
        }
        out.insert(col_to_var[*pcol].clone(), acc);
    }
    out
}

pub(super) fn verify_full_witness(
    polys: &[FpPoly],
    public_assign: &BTreeMap<String, BigInt>,
    witness: &BTreeMap<String, BigInt>,
    prime: &BigInt,
) -> bool {
    let mut full = BTreeMap::new();
    for (k, v) in witness {
        full.insert(k.clone(), mod_norm(v, prime));
    }
    for (k, v) in public_assign {
        full.insert(k.clone(), mod_norm(v, prime));
    }
    polys
        .iter()
        .all(|p| eval_poly_checked(p, &full).is_some_and(|v| v.is_zero()))
}

/// Sparse Gauss-Jordan RREF over `F_p` using minimum-nnz row selection and Markowitz /
/// nonlinear-decoupling column selection (`(nl_freq, col_degree, col_id)`).
pub(super) fn sparse_rref_fp(
    linear_rows: Vec<SparseLinRow>,
    num_cols: usize,
    nl_var_freq: &[usize],
    prov: &mut ProvenanceGraph,
    prime: &BigInt,
) -> Result<(Vec<(usize, BigInt)>, Vec<(usize, SparseLinRow)>), Ac4Result> {
    let mut rows: Vec<Option<SparseLinRow>> = linear_rows.into_iter().map(Some).collect();
    let mut col_rows: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); num_cols];
    let mut unpivoted: BTreeSet<usize> = BTreeSet::new();
    let mut row_queue: BTreeSet<(usize, usize)> = BTreeSet::new();

    for (rid, opt_r) in rows.iter().enumerate() {
        if let Some(r) = opt_r {
            for &c in r.coeffs.keys() {
                col_rows[c].insert(rid);
            }
            unpivoted.insert(rid);
            row_queue.insert((r.coeffs.len(), rid));
        }
    }

    let mut pivots: Vec<(usize, usize)> = Vec::new();

    while let Some((_nnz, rid)) = row_queue.pop_first() {
        if !unpivoted.remove(&rid) {
            continue;
        }
        let Some(row_ref) = rows[rid].as_ref() else {
            continue;
        };
        if row_ref.coeffs.is_empty() {
            if !row_ref.rhs.is_zero() {
                let unsat_row_indices = prov.collect_orig_rows(row_ref.prov_id);
                return Err(Ac4Result::OverConstrainedUnsat {
                    unsat_row_indices,
                    proof_summary: format!(
                        "sparse F_p Gaussian elimination derived linear contradiction 0 == {} (mod p)",
                        row_ref.rhs
                    ),
                });
            }
            rows[rid] = None;
            continue;
        }

        // Choose pivot column minimizing (nonlinear_frequency, column_fill_degree, col_id).
        let Some(&pcol) = row_ref
            .coeffs
            .keys()
            .min_by_key(|&&c| (nl_var_freq[c], col_rows[c].len(), c))
        else {
            return Err(Ac4Result::Unknown {
                reason: "internal error: empty pivot row during F_p elimination".to_string(),
                linear_eliminated_count: 0,
                nonlinear_core_size: 0,
            });
        };

        // Scale pivot row so `coeffs[pcol] == 1`.
        let lead = row_ref.coeffs[&pcol].clone();
        if !lead.is_one() {
            let Some(inv) = mod_inv(&lead, prime) else {
                return Err(Ac4Result::Unknown {
                    reason: format!("non-invertible pivot coefficient {lead} mod {prime}"),
                    linear_eliminated_count: 0,
                    nonlinear_core_size: 0,
                });
            };
            let Some(r_mut) = rows[rid].as_mut() else {
                return Err(Ac4Result::Unknown {
                    reason: "internal error: missing pivot row during F_p elimination".to_string(),
                    linear_eliminated_count: 0,
                    nonlinear_core_size: 0,
                });
            };
            for val in r_mut.coeffs.values_mut() {
                *val = mod_mul(val, &inv, prime);
            }
            r_mut.rhs = mod_mul(&r_mut.rhs, &inv, prime);
        }

        let (pivot_non_pivot, pivot_rhs, pivot_prov_id) = {
            let Some(pr) = rows[rid].as_ref() else {
                return Err(Ac4Result::Unknown {
                    reason: "internal error: missing pivot row during F_p elimination".to_string(),
                    linear_eliminated_count: 0,
                    nonlinear_core_size: 0,
                });
            };
            let non_piv: Vec<(usize, BigInt)> = pr
                .coeffs
                .iter()
                .filter(|&(&c, _)| c != pcol)
                .map(|(&c, v)| (c, v.clone()))
                .collect();
            (non_piv, pr.rhs.clone(), pr.prov_id)
        };

        // Eliminate `pcol` from ALL other active rows (Gauss-Jordan single-pass RREF).
        let targets: Vec<usize> = col_rows[pcol]
            .iter()
            .copied()
            .filter(|&other| other != rid)
            .collect();

        for other in targets {
            col_rows[pcol].remove(&other);
            let is_unpiv = unpivoted.contains(&other);
            let Some(other_row) = rows[other].as_mut() else {
                continue;
            };
            let old_nnz = other_row.coeffs.len();
            if is_unpiv {
                row_queue.remove(&(old_nnz, other));
            }
            let Some(factor) = other_row.coeffs.remove(&pcol) else {
                if is_unpiv {
                    row_queue.insert((other_row.coeffs.len(), other));
                }
                continue;
            };

            for (c, pv) in &pivot_non_pivot {
                let sub_val = mod_mul(&factor, pv, prime);
                let new_val = match other_row.coeffs.get(c) {
                    Some(cur) => mod_sub(cur, &sub_val, prime),
                    None => mod_neg(&sub_val, prime),
                };
                if new_val.is_zero() {
                    other_row.coeffs.remove(c);
                    col_rows[*c].remove(&other);
                } else {
                    other_row.coeffs.insert(*c, new_val);
                    col_rows[*c].insert(other);
                }
            }

            if !pivot_rhs.is_zero() {
                let rhs_sub = mod_mul(&factor, &pivot_rhs, prime);
                other_row.rhs = mod_sub(&other_row.rhs, &rhs_sub, prime);
            }
            prov.link(other_row.prov_id, pivot_prov_id);

            if is_unpiv {
                if other_row.coeffs.is_empty() {
                    if !other_row.rhs.is_zero() {
                        let unsat_row_indices = prov.collect_orig_rows(other_row.prov_id);
                        return Err(Ac4Result::OverConstrainedUnsat {
                            unsat_row_indices,
                            proof_summary: format!(
                                "sparse F_p Gaussian elimination derived linear contradiction 0 == {} (mod p)",
                                other_row.rhs
                            ),
                        });
                    }
                    unpivoted.remove(&other);
                    rows[other] = None;
                } else {
                    row_queue.insert((other_row.coeffs.len(), other));
                }
            }
        }

        pivots.push((pcol, rid));
    }

    let mut solved_consts: Vec<(usize, BigInt)> = Vec::new();
    let mut parametric_pivots: Vec<(usize, SparseLinRow)> = Vec::new();
    for (pcol, rid) in pivots {
        let Some(row) = rows[rid].take() else {
            continue;
        };
        if row.coeffs.len() == 1 {
            solved_consts.push((pcol, row.rhs));
        } else {
            parametric_pivots.push((pcol, row));
        }
    }

    Ok((solved_consts, parametric_pivots))
}

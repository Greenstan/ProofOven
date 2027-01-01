use std::collections::{BTreeMap, BTreeSet};

use num_bigint::BigInt;
use num_traits::{One, Zero};

use crate::SolverBudget;

use super::ac4::Ac4Result;
use super::ac4_sparse::{
    ProvenanceGraph, SparseLinRow, lift_witness, poly_to_sparse_linear, sparse_pivot_to_rhs_poly,
    sparse_row_to_poly, sparse_rref_fp, verify_full_witness,
};
use super::field::{is_prime_bigint, mod_norm};
use super::poly::FpPoly;
use super::solver::{UniquenessResult, check_qfff_uniqueness, substitute_poly};

pub(super) fn solve_ac4_at_point(
    polys: &[FpPoly],
    public_assign: &BTreeMap<String, BigInt>,
    private_vars: &[String],
    prime: &BigInt,
    budget: SolverBudget,
) -> Ac4Result {
    if !is_prime_bigint(prime) {
        return Ac4Result::Unknown {
            reason: format!("modulus {prime} must be a prime >= 2"),
            linear_eliminated_count: 0,
            nonlinear_core_size: polys.len(),
        };
    }

    let norm_public: BTreeMap<String, BigInt> = public_assign
        .iter()
        .map(|(k, v)| (k.clone(), mod_norm(v, prime)))
        .collect();

    // Collect all witness variables deterministically.
    let mut all_witness_vars: BTreeSet<String> = private_vars.iter().cloned().collect();
    for p in polys {
        for v in p.vars() {
            if !norm_public.contains_key(&v) {
                all_witness_vars.insert(v);
            }
        }
    }

    let col_to_var: Vec<String> = all_witness_vars.iter().cloned().collect();
    let var_to_col: BTreeMap<String, usize> = col_to_var
        .iter()
        .enumerate()
        .map(|(i, name)| (name.clone(), i))
        .collect();
    let num_cols = col_to_var.len();

    let mut prov = ProvenanceGraph::default();
    let mut linear_rows: Vec<SparseLinRow> = Vec::new();
    let mut nonlinear_core: Vec<(usize, FpPoly)> = Vec::new();

    // Step 1: Substitute public inputs and partition linear (`deg <= 1`) vs. nonlinear (`deg >= 2`).
    for (idx, poly) in polys.iter().enumerate() {
        let sub = poly.substitute_map(&norm_public);
        if sub.is_zero() {
            continue;
        }
        if sub.is_nonzero_constant() {
            return Ac4Result::OverConstrainedUnsat {
                unsat_row_indices: vec![idx],
                proof_summary: format!(
                    "constraint row {idx} reduces to non-zero constant under public inputs"
                ),
            };
        }
        if sub.total_degree() <= 1 {
            let pid = prov.new_leaf(idx);
            if let Some(row) = poly_to_sparse_linear(&sub, &var_to_col, pid, prime) {
                linear_rows.push(row);
            }
        } else {
            nonlinear_core.push((idx, sub));
        }
    }

    // Step 2: Iterative linear-first fixpoint loop.
    let mut fixed_vars: BTreeMap<String, BigInt> = BTreeMap::new();
    let mut parametric_pivots: Vec<(usize, SparseLinRow)> = Vec::new();
    let mut linear_eliminated_count = 0usize;

    loop {
        // Compute variable frequency in current nonlinear core so RREF prioritizes decoupling
        // purely linear variables from the nonlinear core.
        let mut nl_var_freq = vec![0usize; num_cols];
        for (_, p) in &nonlinear_core {
            for v in p.vars() {
                if let Some(&c) = var_to_col.get(&v) {
                    nl_var_freq[c] += 1;
                }
            }
        }

        // Combine any carried parametric pivots with newly linearized rows.
        let mut combined_linear = Vec::with_capacity(parametric_pivots.len() + linear_rows.len());
        for (_, row) in parametric_pivots.drain(..) {
            combined_linear.push(row);
        }
        combined_linear.append(&mut linear_rows);

        let (solved_consts, new_parametric) =
            match sparse_rref_fp(combined_linear, num_cols, &nl_var_freq, &mut prov, prime) {
                Ok(res) => res,
                Err(early) => return early,
            };
        parametric_pivots = new_parametric;

        let mut newly_solved: BTreeMap<String, BigInt> = BTreeMap::new();
        for (col, val) in solved_consts {
            let name = col_to_var[col].clone();
            if let Some(prev) = fixed_vars.get(&name) {
                if *prev != val {
                    return Ac4Result::OverConstrainedUnsat {
                        unsat_row_indices: Vec::new(),
                        proof_summary: format!(
                            "variable '{name}' over-constrained to conflicting values {prev} vs {val} mod p"
                        ),
                    };
                }
            } else {
                fixed_vars.insert(name.clone(), val.clone());
                newly_solved.insert(name, val);
                linear_eliminated_count += 1;
            }
        }

        let mut made_progress = false;

        // Substitute newly solved linear constants into the nonlinear core (only touching
        // polynomials whose variables intersect `newly_solved`).
        if !newly_solved.is_empty() && !nonlinear_core.is_empty() {
            let mut next_nl = Vec::with_capacity(nonlinear_core.len());
            for (orig_idx, poly) in nonlinear_core.drain(..) {
                let touches = poly
                    .terms
                    .keys()
                    .any(|m| m.0.keys().any(|v| newly_solved.contains_key(v)));
                let updated = if touches {
                    poly.substitute_map(&newly_solved)
                } else {
                    poly
                };
                if updated.is_zero() {
                    made_progress = true;
                    continue;
                }
                if updated.is_nonzero_constant() {
                    return Ac4Result::OverConstrainedUnsat {
                        unsat_row_indices: vec![orig_idx],
                        proof_summary: format!(
                            "nonlinear constraint row {orig_idx} became non-zero constant after linear elimination"
                        ),
                    };
                }
                if updated.total_degree() <= 1 {
                    let pid = prov.new_leaf(orig_idx);
                    if let Some(row) = poly_to_sparse_linear(&updated, &var_to_col, pid, prime) {
                        linear_rows.push(row);
                        made_progress = true;
                    }
                } else {
                    next_nl.push((orig_idx, updated));
                }
            }
            nonlinear_core = next_nl;
        }

        // If no new constants emerged, try small-support affine substitution (`x_p = rhs - sum c_f * x_f`
        // with <= 2 free variables) for any pivot variable appearing in `nonlinear_core`.
        if !made_progress && !nonlinear_core.is_empty() && !parametric_pivots.is_empty() {
            let mut nl_vars = BTreeSet::new();
            for (_, p) in &nonlinear_core {
                for v in p.vars() {
                    nl_vars.insert(v);
                }
            }
            let sub_candidate = parametric_pivots
                .iter()
                .find(|(pcol, row)| row.coeffs.len() <= 3 && nl_vars.contains(&col_to_var[*pcol]))
                .map(|(pcol, row)| {
                    (
                        col_to_var[*pcol].clone(),
                        sparse_pivot_to_rhs_poly(*pcol, row, &col_to_var, prime),
                    )
                });

            if let Some((pvar, rhs_poly)) = sub_candidate {
                let mut next_nl = Vec::with_capacity(nonlinear_core.len());
                let mut all_ok = true;
                let mut temp_lin = Vec::new();
                for (orig_idx, poly) in &nonlinear_core {
                    let touches = poly.terms.keys().any(|m| m.0.contains_key(&pvar));
                    if !touches {
                        next_nl.push((*orig_idx, poly.clone()));
                        continue;
                    }
                    let Some(updated) = substitute_poly(poly, &pvar, &rhs_poly, budget.max_degree)
                    else {
                        all_ok = false;
                        break;
                    };
                    if updated.is_zero() {
                        continue;
                    }
                    if updated.is_nonzero_constant() {
                        return Ac4Result::OverConstrainedUnsat {
                            unsat_row_indices: vec![*orig_idx],
                            proof_summary: format!(
                                "nonlinear constraint row {orig_idx} became non-zero constant after affine pivot substitution"
                            ),
                        };
                    }
                    if updated.total_degree() <= 1 {
                        let pid = prov.new_leaf(*orig_idx);
                        if let Some(row) = poly_to_sparse_linear(&updated, &var_to_col, pid, prime)
                        {
                            temp_lin.push(row);
                        }
                    } else {
                        next_nl.push((*orig_idx, updated));
                    }
                }
                if all_ok {
                    nonlinear_core = next_nl;
                    linear_rows.extend(temp_lin);
                    made_progress = true;
                }
            }
        }

        if !made_progress {
            break;
        }
    }

    // Step 3: Classify and certify residual system after linear-first fixpoint.
    let pivot_cols: BTreeSet<usize> = parametric_pivots.iter().map(|(c, _)| *c).collect();

    if nonlinear_core.is_empty() {
        // Purely linear residual system in RREF.
        let free_vars: Vec<String> = col_to_var
            .iter()
            .enumerate()
            .filter(|(c, name)| !fixed_vars.contains_key(*name) && !pivot_cols.contains(c))
            .map(|(_, name)| name.clone())
            .collect();

        if free_vars.is_empty() {
            let solved_vars = lift_witness(
                &BTreeMap::new(),
                &fixed_vars,
                &parametric_pivots,
                &col_to_var,
                &all_witness_vars,
                prime,
            );
            if verify_full_witness(polys, &norm_public, &solved_vars, prime) {
                return Ac4Result::UniquelyDetermined {
                    solved_vars,
                    linear_eliminated_count,
                    nonlinear_core_size: 0,
                };
            }
            return Ac4Result::Unknown {
                reason: "internal verification mismatch on linear solution".to_string(),
                linear_eliminated_count,
                nonlinear_core_size: 0,
            };
        }

        // Synthesize two distinct concrete witnesses in O(N) by setting `free_vars[0] = 0` vs `1`.
        let base_1: BTreeMap<String, BigInt> = BTreeMap::new();
        let mut base_2: BTreeMap<String, BigInt> = BTreeMap::new();
        base_2.insert(free_vars[0].clone(), BigInt::one());

        let witness_1 = lift_witness(
            &base_1,
            &fixed_vars,
            &parametric_pivots,
            &col_to_var,
            &all_witness_vars,
            prime,
        );
        let witness_2 = lift_witness(
            &base_2,
            &fixed_vars,
            &parametric_pivots,
            &col_to_var,
            &all_witness_vars,
            prime,
        );

        if witness_1 != witness_2
            && verify_full_witness(polys, &norm_public, &witness_1, prime)
            && verify_full_witness(polys, &norm_public, &witness_2, prime)
        {
            return Ac4Result::UnderConstrained {
                free_vars,
                witness_1,
                witness_2,
            };
        }

        return Ac4Result::Unknown {
            reason: "failed to verify synthesized linear witnesses".to_string(),
            linear_eliminated_count,
            nonlinear_core_size: 0,
        };
    }

    // Nonlinear core is non-empty: include any remaining parametric pivot row whose pivot
    // variable still appears inside `nonlinear_core` so coupled constraints are preserved.
    let nonlinear_core_size = nonlinear_core.len();
    let mut core_polys: Vec<FpPoly> = nonlinear_core.iter().map(|(_, p)| p.clone()).collect();
    let mut core_vars: BTreeSet<String> = BTreeSet::new();
    for p in &core_polys {
        for v in p.vars() {
            core_vars.insert(v);
        }
    }
    let mut decoupled_pivots: Vec<(usize, SparseLinRow)> = Vec::new();
    for (pcol, row) in parametric_pivots {
        if core_vars.contains(&col_to_var[pcol]) {
            let lin_poly = sparse_row_to_poly(&row, &col_to_var, prime);
            for v in lin_poly.vars() {
                core_vars.insert(v);
            }
            core_polys.push(lin_poly);
        } else {
            decoupled_pivots.push((pcol, row));
        }
    }
    let decoupled_pivot_cols: BTreeSet<usize> =
        decoupled_pivots.iter().map(|(c, _)| *c).collect();

    let core_vars_vec: Vec<String> = core_vars.iter().cloned().collect();
    let unconstrained_free_vars: Vec<String> = col_to_var
        .iter()
        .enumerate()
        .filter(|(c, name)| {
            !fixed_vars.contains_key(*name)
                && !core_vars.contains(*name)
                && !decoupled_pivot_cols.contains(c)
        })
        .map(|(_, name)| name.clone())
        .collect();

    match check_qfff_uniqueness(&core_polys, &BTreeMap::new(), &core_vars_vec, prime, budget) {
        UniquenessResult::Unsat => Ac4Result::OverConstrainedUnsat {
            unsat_row_indices: nonlinear_core.iter().map(|(idx, _)| *idx).collect(),
            proof_summary:
                "nonlinear core after sparse F_p Gaussian elimination is unsatisfiable over F_p"
                    .to_string(),
        },
        UniquenessResult::NonUnique { witness1, witness2 } => {
            let full_w1 = lift_witness(
                &witness1,
                &fixed_vars,
                &decoupled_pivots,
                &col_to_var,
                &all_witness_vars,
                prime,
            );
            let full_w2 = lift_witness(
                &witness2,
                &fixed_vars,
                &decoupled_pivots,
                &col_to_var,
                &all_witness_vars,
                prime,
            );
            let mut free_set: BTreeSet<String> = unconstrained_free_vars.into_iter().collect();
            for v in &all_witness_vars {
                if full_w1.get(v) != full_w2.get(v) {
                    free_set.insert(v.clone());
                }
            }
            if full_w1 != full_w2
                && verify_full_witness(polys, &norm_public, &full_w1, prime)
                && verify_full_witness(polys, &norm_public, &full_w2, prime)
            {
                Ac4Result::UnderConstrained {
                    free_vars: free_set.into_iter().collect(),
                    witness_1: full_w1,
                    witness_2: full_w2,
                }
            } else {
                Ac4Result::Unknown {
                    reason: "nonlinear witnesses failed full-circuit verification".to_string(),
                    linear_eliminated_count,
                    nonlinear_core_size,
                }
            }
        }
        UniquenessResult::Unique(core_sol) => {
            if !unconstrained_free_vars.is_empty() {
                let mut b1 = core_sol.clone();
                b1.insert(unconstrained_free_vars[0].clone(), BigInt::zero());
                let mut b2 = core_sol;
                b2.insert(unconstrained_free_vars[0].clone(), BigInt::one());

                let full_w1 = lift_witness(
                    &b1,
                    &fixed_vars,
                    &decoupled_pivots,
                    &col_to_var,
                    &all_witness_vars,
                    prime,
                );
                let full_w2 = lift_witness(
                    &b2,
                    &fixed_vars,
                    &decoupled_pivots,
                    &col_to_var,
                    &all_witness_vars,
                    prime,
                );
                if full_w1 != full_w2
                    && verify_full_witness(polys, &norm_public, &full_w1, prime)
                    && verify_full_witness(polys, &norm_public, &full_w2, prime)
                {
                    return Ac4Result::UnderConstrained {
                        free_vars: unconstrained_free_vars,
                        witness_1: full_w1,
                        witness_2: full_w2,
                    };
                }
                return Ac4Result::Unknown {
                    reason: "failed to verify unconstrained-variable witness pair".to_string(),
                    linear_eliminated_count,
                    nonlinear_core_size,
                };
            }

            let solved_vars = lift_witness(
                &core_sol,
                &fixed_vars,
                &decoupled_pivots,
                &col_to_var,
                &all_witness_vars,
                prime,
            );
            if verify_full_witness(polys, &norm_public, &solved_vars, prime) {
                Ac4Result::UniquelyDetermined {
                    solved_vars,
                    linear_eliminated_count,
                    nonlinear_core_size,
                }
            } else {
                Ac4Result::Unknown {
                    reason: "solved core assignment failed full-circuit verification".to_string(),
                    linear_eliminated_count,
                    nonlinear_core_size,
                }
            }
        }
        UniquenessResult::Unknown => Ac4Result::Unknown {
            reason: "nonlinear core exceeded QF_FF Gröbner/root-finding budget".to_string(),
            linear_eliminated_count,
            nonlinear_core_size,
        },
    }
}

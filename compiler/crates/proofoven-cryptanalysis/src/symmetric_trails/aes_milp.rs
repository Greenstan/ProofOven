use proofoven_solver::{
    CnfFormula, Lit, MilpModel, MilpSense, MilpStatus, SatResult, has_bundled_highs,
    solve_cnf_best, solve_milp, verify_lrat,
};
use serde::{Deserialize, Serialize};

use super::sbox::render_active_sbox_heatmap;

// ============================================================================
// 1. AES Multi-Round Word-Level MILP + LRAT Active S-Box Certification
// ============================================================================

/// MILP-backed and LRAT-certified active S-box lower bound for reduced-round AES.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AesMilpTrailCert {
    pub cipher: String,
    pub rounds: usize,
    pub min_active_sboxes: usize,
    pub branch_number: usize,
    pub milp_backend: String,
    pub active_grid: Vec<Vec<bool>>,
    pub heatmap: String,
    pub lrat_verified: bool,
    pub lrat_proof_steps: usize,
    pub lrat_proof_text: String,
    pub max_diff_prob_log2: i32,
    pub summary: String,
}

/// Build the full byte-level AES MixColumns branch-number-5 MILP (Mouha et al., 2011).
///
/// Variables:
/// - `x[r][c][row]` (indices `r * 16 + c * 4 + row`, binary, objective coeff `1.0`)
/// - `d[r][c]` (binary dummy MixColumns indicators, objective coeff `0.0`)
pub fn build_aes_word_milp(rounds: usize) -> MilpModel {
    assert!(rounds >= 1, "AES MILP requires at least 1 round");
    let mut model = MilpModel::new(MilpSense::Minimize);

    let mut x = vec![vec![vec![0usize; 4]; 4]; rounds];
    for (r, round_cols) in x.iter_mut().enumerate() {
        for (c, col_rows) in round_cols.iter_mut().enumerate() {
            for (row, slot) in col_rows.iter_mut().enumerate() {
                *slot = model.add_binary_var(format!("x_{r}_{c}_{row}"), 1.0);
            }
        }
    }

    // Non-trivial trail: at least one active S-box in round 0.
    let mut non_trivial = Vec::with_capacity(16);
    for col_rows in &x[0] {
        for &v in col_rows {
            non_trivial.push((v, 1.0));
        }
    }
    model.add_ge(non_trivial, 1.0);

    // ShiftRows + MixColumns MDS branch number 5 between rounds r and r + 1.
    for r in 0..(rounds - 1) {
        for c in 0..4 {
            let d = model.add_binary_var(format!("d_{r}_{c}"), 0.0);
            let mut branch_terms = Vec::with_capacity(9);
            for row in 0..4 {
                let in_var = x[r][(c + row) % 4][row];
                let out_var = x[r + 1][c][row];
                branch_terms.push((in_var, 1.0));
                branch_terms.push((out_var, 1.0));
                model.add_ge(vec![(d, 1.0), (in_var, -1.0)], 0.0);
                model.add_ge(vec![(d, 1.0), (out_var, -1.0)], 0.0);
            }
            branch_terms.push((d, -5.0));
            model.add_ge(branch_terms, 0.0);
        }
    }

    model
}

/// Build the linearized column-level Wide Trail AES MILP (equivalent optimum,
/// solvable in < 1 ms even by the pure-Rust branch-and-bound fallback).
pub fn build_aes_column_milp(rounds: usize) -> MilpModel {
    assert!(rounds >= 2, "AES column MILP requires at least 2 rounds");
    let mut model = MilpModel::new(MilpSense::Minimize);

    let a: Vec<usize> = (0..rounds)
        .map(|r| model.add_integer_var(format!("a_{r}"), 1.0, 16.0, 1.0))
        .collect();

    let mut k = Vec::with_capacity(rounds - 1);
    let mut u = Vec::with_capacity(rounds - 1);
    for r in 0..(rounds - 1) {
        let kr = model.add_integer_var(format!("k_{r}"), 1.0, 4.0, 0.0);
        let mut ur = Vec::with_capacity(4);
        let mut sum_one = Vec::with_capacity(4);
        let mut k_def = vec![(kr, -1.0)];
        for m in 1..=4 {
            let um = model.add_binary_var(format!("u_{r}_{m}"), 0.0);
            ur.push(um);
            sum_one.push((um, 1.0));
            k_def.push((um, m as f64));
        }
        model.add_eq(sum_one, 1.0);
        model.add_eq(k_def, 0.0);

        model.add_ge(vec![(a[r], 1.0), (a[r + 1], 1.0), (kr, -5.0)], 0.0);
        model.add_ge(vec![(a[r], 1.0), (kr, -1.0)], 0.0);
        model.add_le(vec![(a[r], 1.0), (kr, -4.0)], 0.0);
        model.add_ge(vec![(a[r + 1], 1.0), (kr, -1.0)], 0.0);
        model.add_le(vec![(a[r + 1], 1.0), (kr, -4.0)], 0.0);

        k.push(kr);
        u.push(ur);
    }

    for r in 1..(rounds - 1) {
        for m in 1..=4 {
            model.add_le(
                vec![(a[r], 1.0), (k[r], -(m as f64)), (u[r - 1][m - 1], 16.0)],
                16.0,
            );
            model.add_le(
                vec![(a[r], 1.0), (k[r - 1], -(m as f64)), (u[r][m - 1], 16.0)],
                16.0,
            );
        }
    }

    for r in 0..rounds.saturating_sub(3) {
        model.add_ge(vec![(k[r], 1.0), (k[r + 2], 1.0)], 5.0);
    }

    model
}

/// Encode the exact byte-level AES ShiftRows + MixColumns MDS branch-number-5
/// active-S-box model (Mouha et al., 2011) combined with a Sinz sequential counter
/// asserting `sum_{r,c,row} x[r][c][row] <= min_active - 1`.
///
/// The resulting formula is UNSAT iff no non-trivial `rounds`-round AES trail has
/// strictly fewer than `min_active` active S-boxes (and SAT when a trail with
/// `<= min_active - 1` active S-boxes exists).
pub(super) fn build_aes_wide_trail_refutation_cnf(rounds: usize, min_active: usize) -> CnfFormula {
    let mut clauses: Vec<Vec<Lit>> = Vec::new();
    let mut next_var: Lit = 1;
    let mut alloc = || {
        let v = next_var;
        next_var += 1;
        v
    };

    // Active-byte boolean variables x[r][c][row].
    let mut x = vec![vec![vec![0 as Lit; 4]; 4]; rounds];
    let mut all_x = Vec::with_capacity(rounds * 16);
    for round_cols in &mut x {
        for col_rows in round_cols {
            for slot in col_rows {
                let v = alloc();
                *slot = v;
                all_x.push(v);
            }
        }
    }

    if rounds == 0 || min_active == 0 {
        clauses.push(vec![]);
        return CnfFormula {
            num_vars: (next_var - 1) as usize,
            clauses,
        };
    }

    // Non-trivial trail: at least one active byte in round 0.
    let mut non_trivial = Vec::with_capacity(16);
    for col_rows in &x[0] {
        non_trivial.extend_from_slice(col_rows);
    }
    clauses.push(non_trivial);

    // ShiftRows + MixColumns MDS branch number 5 between rounds r and r + 1.
    for r in 0..rounds.saturating_sub(1) {
        for c in 0..4 {
            let d = alloc();
            let mut cols8 = [0 as Lit; 8];
            for row in 0..4 {
                let in_var = x[r][(c + row) % 4][row];
                let out_var = x[r + 1][c][row];
                cols8[row] = in_var;
                cols8[4 + row] = out_var;
                // d == 0 => all 8 input/output bytes are 0.
                clauses.push(vec![-in_var, d]);
                clauses.push(vec![-out_var, d]);
            }
            // d == 1 => at least 5 of 8 bytes active <=> no 4-subset is all zero.
            for a in 0..8 {
                for b in (a + 1)..8 {
                    for e in (b + 1)..8 {
                        for f in (e + 1)..8 {
                            clauses.push(vec![-d, cols8[a], cols8[b], cols8[e], cols8[f]]);
                        }
                    }
                }
            }
        }
    }

    // Sinz sequential counter cardinality constraint: sum(all_x) <= min_active - 1.
    let k = min_active - 1;
    let n = all_x.len();
    if k == 0 {
        for &v in &all_x {
            clauses.push(vec![-v]);
        }
    } else if k < n {
        let mut s = vec![vec![0 as Lit; k]; n - 1];
        for row in &mut s {
            for slot in row {
                *slot = alloc();
            }
        }
        clauses.push(vec![-all_x[0], s[0][0]]);
        for j in 1..k {
            clauses.push(vec![-s[0][j]]);
        }
        for i in 1..(n - 1) {
            clauses.push(vec![-all_x[i], s[i][0]]);
            clauses.push(vec![-s[i - 1][0], s[i][0]]);
            for j in 1..k {
                clauses.push(vec![-all_x[i], -s[i - 1][j - 1], s[i][j]]);
                clauses.push(vec![-s[i - 1][j], s[i][j]]);
            }
            clauses.push(vec![-all_x[i], -s[i - 1][k - 1]]);
        }
        clauses.push(vec![-all_x[n - 1], -s[n - 2][k - 1]]);
    }

    CnfFormula {
        num_vars: (next_var - 1) as usize,
        clauses,
    }
}

/// Certify the exact active S-box lower bound for `rounds`-round AES (e.g. `4 -> 25`,
/// `6 -> 30`) using `proofoven-solver`'s MILP backend (`HiGHS` on the full byte-level
/// MixColumns branch-5 MILP when bundled, or pure-Rust B&B on the equivalent column-level
/// MILP when `--no-default-features`) AND an independently RUP-verified LRAT certificate.
pub fn certify_aes_rounds_milp_and_lrat(rounds: usize) -> Result<AesMilpTrailCert, String> {
    if rounds < 2 {
        return Err("AES multi-round MILP certification requires rounds >= 2".to_string());
    }

    let (min_active_sboxes, milp_backend, active_grid) = if has_bundled_highs() {
        let model = build_aes_word_milp(rounds);
        let sol = solve_milp(&model)?;
        if sol.status != MilpStatus::Optimal {
            return Err(format!(
                "AES {rounds}-round byte-level MILP did not reach optimality: {:?}",
                sol.status
            ));
        }
        let opt = sol.objective_value.round() as usize;
        let mut grid = vec![vec![false; 16]; rounds];
        for (r, row_grid) in grid.iter_mut().enumerate() {
            for c in 0..4 {
                for row in 0..4 {
                    let var_idx = r * 16 + c * 4 + row;
                    row_grid[c * 4 + row] = sol.value(var_idx) > 0.5;
                }
            }
        }
        (opt, sol.backend, grid)
    } else {
        let model = build_aes_column_milp(rounds);
        let sol = solve_milp(&model)?;
        if sol.status != MilpStatus::Optimal {
            return Err(format!(
                "AES {rounds}-round column-level MILP did not reach optimality: {:?}",
                sol.status
            ));
        }
        let opt = sol.objective_value.round() as usize;
        let mut grid = vec![vec![false; 16]; rounds];
        for (r, row_grid) in grid.iter_mut().enumerate() {
            let count = (sol.rounded_int(r).clamp(0, 16)) as usize;
            for slot in row_grid.iter_mut().take(count) {
                *slot = true;
            }
        }
        (opt, sol.backend, grid)
    };

    let cnf = build_aes_wide_trail_refutation_cnf(rounds, min_active_sboxes);
    let (lrat_verified, lrat_proof_steps, lrat_proof_text) = match solve_cnf_best(&cnf) {
        SatResult::Unsat(proof) => {
            verify_lrat(&cnf, &proof)
                .map_err(|e| format!("AES {rounds}-round LRAT verification failed: {e}"))?;
            (true, proof.steps.len(), proof.to_lrat_text())
        }
        other => {
            return Err(format!(
                "AES {rounds}-round CNF refutation unexpectedly returned {other:?}"
            ));
        }
    };

    let heatmap = render_active_sbox_heatmap(&active_grid);
    let max_diff_prob_log2 = -6 * (min_active_sboxes as i32);
    let summary = format!(
        "AES {rounds}-round MILP ({milp_backend}) + LRAT: min_active_sboxes={min_active_sboxes} \
         (branch_number=5, max differential characteristic prob <= 2^{max_diff_prob_log2}, \
         LRAT verified={lrat_verified} in {lrat_proof_steps} steps)"
    );

    Ok(AesMilpTrailCert {
        cipher: "AES-128/192/256".to_string(),
        rounds,
        min_active_sboxes,
        branch_number: 5,
        milp_backend,
        active_grid,
        heatmap,
        lrat_verified,
        lrat_proof_steps,
        lrat_proof_text,
        max_diff_prob_log2,
        summary,
    })
}


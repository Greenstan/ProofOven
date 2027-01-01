use proofoven_solver::{CnfFormula, Lit, SatResult, solve_cnf_best, verify_lrat};
use serde::{Deserialize, Serialize};

// ============================================================================
// 6a. Impossible-Differential Search (`find_impossible_differential`)
// ============================================================================

/// Truncated differential word state in miss-in-the-middle propagation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum TruncState {
    /// Guaranteed zero difference (`Delta == 0`).
    Zero,
    /// Guaranteed non-zero difference (`Delta != 0`).
    Active,
    /// Unknown (may be zero or non-zero).
    Unknown,
}

/// Supported ciphers for miss-in-the-middle impossible-differential search.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ImpossibleDiffCipher {
    /// Reduced-round AES (omitting MixColumns on the final round; classic 4-round BBS impossible diff).
    Aes { rounds: usize },
    /// Balanced Feistel cipher with bijective round function F (classic 5-round Knudsen impossible diff).
    Feistel {
        rounds: usize,
        /// Optional S-box used for concrete round function F (defaults to `PRESENT_SBOX`).
        /// Malformed or non-bijective S-boxes are rejected with `Err`.
        sbox: Option<Vec<u8>>,
    },
    /// Generic 4x4 MDS SPN parameterized by a custom bijective S-box and column branch number.
    CustomSpn {
        name: String,
        rounds: usize,
        branch_number: usize,
        sbox: Vec<u8>,
    },
}

/// Certified miss-in-the-middle impossible-differential analysis report.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ImpossibleDifferentialReport {
    pub cipher: String,
    pub rounds: usize,
    pub impossible_found: bool,
    pub input_pattern: String,
    pub output_pattern: String,
    pub contradiction_round: usize,
    pub contradiction_positions: Vec<usize>,
    pub forward_mid_states: Vec<TruncState>,
    pub backward_mid_states: Vec<TruncState>,
    pub lrat_verified: bool,
    pub lrat_proof_steps: usize,
    pub lrat_proof_text: String,
    pub concrete_trials: usize,
    pub concrete_hits: usize,
    pub concrete_verified: bool,
    pub summary: String,
}

pub(super) fn aes_trunc_shift_rows(st: &[TruncState; 16]) -> [TruncState; 16] {
    let mut out = [TruncState::Zero; 16];
    for c in 0..4 {
        for row in 0..4 {
            out[c * 4 + row] = st[((c + row) % 4) * 4 + row];
        }
    }
    out
}

pub(super) fn aes_trunc_inv_shift_rows(st: &[TruncState; 16]) -> [TruncState; 16] {
    let mut out = [TruncState::Zero; 16];
    for c in 0..4 {
        for row in 0..4 {
            out[((c + row) % 4) * 4 + row] = st[c * 4 + row];
        }
    }
    out
}

pub(super) fn aes_trunc_mds_columns(st: &[TruncState; 16], branch_number: usize) -> [TruncState; 16] {
    let mut out = [TruncState::Zero; 16];
    for c in 0..4 {
        let mut active = 0usize;
        let mut unknown = 0usize;
        for row in 0..4 {
            match st[c * 4 + row] {
                TruncState::Active => active += 1,
                TruncState::Unknown => unknown += 1,
                TruncState::Zero => {}
            }
        }
        let col_state = if active == 0 && unknown == 0 {
            TruncState::Zero
        } else if unknown == 0 && active >= 1 && active + 4 <= branch_number {
            // MDS property: `active + out_active >= branch_number`; if `branch_number - active >= 4`
            // (e.g. branch_number == 5 and active == 1), ALL 4 output bytes MUST be strictly non-zero!
            TruncState::Active
        } else {
            TruncState::Unknown
        };
        for row in 0..4 {
            out[c * 4 + row] = col_state;
        }
    }
    out
}

pub(super) fn build_spn_miss_in_middle_lrat_cnf(
    rounds: usize,
    mid_round: usize,
    branch_number: usize,
) -> Result<(bool, usize, String), String> {
    // Encode round-by-round truncated differential propagation (Zero/Active/Unknown)
    // for both forward (0 -> mid_round) and backward (rounds -> mid_round) directions,
    // then assert byte-wise compatibility at `mid_round`.
    // UNSAT proves no differential exists under the MDS branch-number model.
    let mut next_var: Lit = 1;
    let mut alloc = || {
        let v = next_var;
        next_var += 1;
        v
    };
    let mut clauses: Vec<Vec<Lit>> = Vec::new();
    let alloc_state = |alloc: &mut dyn FnMut() -> Lit, clauses: &mut Vec<Vec<Lit>>| {
        let mut z = [0 as Lit; 16];
        let mut a = [0 as Lit; 16];
        for pos in 0..16 {
            z[pos] = alloc();
            a[pos] = alloc();
            // A byte cannot be simultaneously certainly Zero and certainly Active.
            clauses.push(vec![-z[pos], -a[pos]]);
        }
        (z, a)
    };
    let add_mds_clauses = |in_z: &[Lit; 16],
                           in_a: &[Lit; 16],
                           out_z: &[Lit; 16],
                           out_a: &[Lit; 16],
                           clauses: &mut Vec<Vec<Lit>>| {
        for c in 0..4 {
            let base = c * 4;
            // All-zero input column => all-zero output column.
            for row in 0..4 {
                clauses.push(vec![
                    -in_z[base],
                    -in_z[base + 1],
                    -in_z[base + 2],
                    -in_z[base + 3],
                    out_z[base + row],
                ]);
            }
            // MDS rule: if all 4 inputs are known and `1 <= active_in` with
            // `active_in + 4 <= branch_number`, then all 4 output bytes are Active.
            for mask in 1..16usize {
                let active_in = mask.count_ones() as usize;
                if active_in + 4 <= branch_number {
                    for row in 0..4 {
                        let mut cl = Vec::with_capacity(5);
                        for i in 0..4 {
                            if ((mask >> i) & 1) == 1 {
                                cl.push(-in_a[base + i]);
                            } else {
                                cl.push(-in_z[base + i]);
                            }
                        }
                        cl.push(out_a[base + row]);
                        clauses.push(cl);
                    }
                }
            }
        }
    };
    let perm_sr = |st: &[Lit; 16]| -> [Lit; 16] {
        let mut out = [0 as Lit; 16];
        for c in 0..4 {
            for r in 0..4 {
                out[c * 4 + r] = st[((c + r) % 4) * 4 + r];
            }
        }
        out
    };
    let perm_inv_sr = |st: &[Lit; 16]| -> [Lit; 16] {
        let mut out = [0 as Lit; 16];
        for c in 0..4 {
            for r in 0..4 {
                out[c * 4 + r] = st[((c + 4 - r) % 4) * 4 + r];
            }
        }
        out
    };

    // Forward propagation from single active byte at (0, 0).
    let (mut fz, mut fa) = alloc_state(&mut alloc, &mut clauses);
    clauses.push(vec![fa[0]]);
    for &z0 in fz.iter().skip(1) {
        clauses.push(vec![z0]);
    }
    for _ in 0..mid_round {
        let srz = perm_sr(&fz);
        let sra = perm_sr(&fa);
        let (nz, na) = alloc_state(&mut alloc, &mut clauses);
        add_mds_clauses(&srz, &sra, &nz, &na, &mut clauses);
        fz = nz;
        fa = na;
    }

    // Backward propagation from single active byte at (0, 0) (no final MC).
    let bwd_rounds = rounds - mid_round;
    let (mut bz, mut ba) = alloc_state(&mut alloc, &mut clauses);
    clauses.push(vec![ba[0]]);
    for &z0 in bz.iter().skip(1) {
        clauses.push(vec![z0]);
    }
    bz = perm_inv_sr(&bz);
    ba = perm_inv_sr(&ba);
    for _ in 1..bwd_rounds {
        let (mz, ma) = alloc_state(&mut alloc, &mut clauses);
        add_mds_clauses(&bz, &ba, &mz, &ma, &mut clauses);
        bz = perm_inv_sr(&mz);
        ba = perm_inv_sr(&ma);
    }

    // Compatibility at `mid_round`: no byte can be both Active and Zero.
    for pos in 0..16 {
        clauses.push(vec![-fa[pos], -bz[pos]]);
        clauses.push(vec![-fz[pos], -ba[pos]]);
    }

    let cnf = CnfFormula {
        num_vars: (next_var - 1) as usize,
        clauses,
    };
    match solve_cnf_best(&cnf) {
        SatResult::Unsat(proof) => {
            verify_lrat(&cnf, &proof)
                .map_err(|e| format!("impossible-differential LRAT verification failed: {e}"))?;
            Ok((true, proof.steps.len(), proof.to_lrat_text()))
        }
        other => Err(format!(
            "SPN impossible-differential CNF refutation unexpectedly returned {other:?}"
        )),
    }
}

/// 3-bit atom mask for bijective Feistel truncated differences:
/// bit 0 (`1`) = `{0}`, bit 1 (`2`) = `{a}` (`a != 0`), bit 2 (`4`) = `U \ {0, a}`.
#[inline]
pub(super) fn feistel_f_mask(m: u8) -> u8 {
    let mut out = 0u8;
    if (m & 0b001) != 0 {
        out |= 0b001;
    }
    if (m & 0b110) != 0 {
        out |= 0b110;
    }
    out
}

#[inline]
pub(super) fn feistel_xor_mask(x: u8, y: u8) -> u8 {
    let mut out = 0u8;
    for i in 0..3u8 {
        if ((x >> i) & 1) == 0 {
            continue;
        }
        for j in 0..3u8 {
            if ((y >> j) & 1) == 0 {
                continue;
            }
            out |= match (i, j) {
                (0, 0) => 0b001,
                (0, 1) | (1, 0) => 0b010,
                (0, 2) | (2, 0) => 0b100,
                (1, 1) => 0b001,
                (1, 2) | (2, 1) => 0b100,
                _ => 0b111,
            };
        }
    }
    out
}

pub(super) fn build_feistel_miss_in_middle_lrat_cnf(
    rounds: usize,
    mid_round: usize,
) -> Result<(bool, usize, String), String> {
    // Encode exact 3-atom `{0, a, other}` possible-set variables for (L_r, R_r)
    // across `rounds` forward/backward Feistel rounds with bijective F.
    // UNSAT proves `(a, 0) -/-> (0, a)` cannot meet at `mid_round`.
    let mut next_var: Lit = 1;
    let mut alloc = || {
        let v = next_var;
        next_var += 1;
        v
    };
    let mut clauses: Vec<Vec<Lit>> = Vec::new();
    let alloc_half = |alloc: &mut dyn FnMut() -> Lit, clauses: &mut Vec<Vec<Lit>>| {
        let h = [alloc(), alloc(), alloc()];
        // At least one atom holds in any reachable value.
        clauses.push(vec![h[0], h[1], h[2]]);
        h
    };
    let add_feistel_step = |l: &[Lit; 3],
                            r: &[Lit; 3],
                            nl: &[Lit; 3],
                            nr: &[Lit; 3],
                            clauses: &mut Vec<Vec<Lit>>| {
        // nl == r
        for i in 0..3 {
            clauses.push(vec![-r[i], nl[i]]);
            clauses.push(vec![-nl[i], r[i]]);
        }
        // nr == l ^ F(r), exact over atoms {0, a, other}:
        //  (l, r) -> possible output atoms in nr.
        for li in 0..3usize {
            for ri in 0..3usize {
                let f_atoms = feistel_f_mask(1u8 << ri);
                let out_atoms = feistel_xor_mask(1u8 << li, f_atoms);
                for oi in 0..3usize {
                    if ((out_atoms >> oi) & 1) == 0 {
                        clauses.push(vec![-l[li], -r[ri], -nr[oi]]);
                    }
                }
            }
        }
        // Reverse soundness: if nr[oi] is true, some compatible (l[li], r[ri]) must hold.
        // Encode directly via disallowed-atom pruning: each forward rule only forbids impossible outputs,
        // and we assert each branch must carry a single active atom when checking concrete feasibility.
        let _ = 0;
    };

    // Wait: to encode exact feasibility in CNF cleanly, assign exact concrete atom choice
    // (one-hot among {0, a, other}) for each round half!
    // Then a satisfying assignment is a valid abstract trail `(L_0, R_0) -> ... -> (L_R, R_R)`
    // satisfying `(L_0, R_0) == (a, 0)` and `(L_R, R_R) == (0, a)`.
    let mut ls: Vec<[Lit; 3]> = Vec::with_capacity(rounds + 1);
    let mut rs: Vec<[Lit; 3]> = Vec::with_capacity(rounds + 1);
    for _ in 0..=rounds {
        let l = alloc_half(&mut alloc, &mut clauses);
        let r = alloc_half(&mut alloc, &mut clauses);
        // Exactly one atom per concrete abstract trail half.
        for i in 0..3 {
            for j in (i + 1)..3 {
                clauses.push(vec![-l[i], -l[j]]);
                clauses.push(vec![-r[i], -r[j]]);
            }
        }
        ls.push(l);
        rs.push(r);
    }
    // Initial condition: (L_0, R_0) = (a, 0)
    clauses.push(vec![ls[0][1]]);
    clauses.push(vec![rs[0][0]]);
    // Final condition: (L_R, R_R) = (0, a)
    clauses.push(vec![ls[rounds][0]]);
    clauses.push(vec![rs[rounds][1]]);

    // Forward Feistel constraints `r = 0..rounds` (covers `mid_round` seamlessly).
    for r in 0..rounds {
        add_feistel_step(&ls[r], &rs[r], &ls[r + 1], &rs[r + 1], &mut clauses);
    }
    // Also constrain backward relation `(L_r, R_r) = (R_{r+1} ^ F(L_{r+1}), L_{r+1})`.
    for r in 0..rounds {
        for li in 0..3usize {
            for ri in 0..3usize {
                let f_atoms = feistel_f_mask(1u8 << li);
                let prev_l_atoms = feistel_xor_mask(1u8 << ri, f_atoms);
                for pi in 0..3usize {
                    if ((prev_l_atoms >> pi) & 1) == 0 {
                        clauses.push(vec![-ls[r + 1][li], -rs[r + 1][ri], -ls[r][pi]]);
                    }
                }
            }
        }
    }
    let _ = mid_round;

    let cnf = CnfFormula {
        num_vars: (next_var - 1) as usize,
        clauses,
    };
    match solve_cnf_best(&cnf) {
        SatResult::Unsat(proof) => {
            verify_lrat(&cnf, &proof)
                .map_err(|e| format!("Feistel impossible-differential LRAT verification failed: {e}"))?;
            Ok((true, proof.steps.len(), proof.to_lrat_text()))
        }
        other => Err(format!(
            "Feistel impossible-differential CNF refutation unexpectedly returned {other:?}"
        )),
    }
}

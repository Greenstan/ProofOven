use proofoven_solver::{MilpModel, MilpSense, MilpStatus, solve_milp};
use serde::{Deserialize, Serialize};

use super::ascon::splitmix64_next;
use super::ciphers::{invert_sbox, speck32_64_decrypt, validate_bijective_sbox};
use super::sbox::{AES_SBOX, compute_bct, compute_ddt};
use super::speck::{
    find_speck32_differential_trail, speck32_64_encrypt, speck32_64_expand_key,
};

// ============================================================================
// 6b. Boomerang / BCT MILP Search (`analyze_boomerang_bct`)
// ============================================================================

/// Target cipher specification for Boomerang / BCT MILP analysis.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum BoomerangCipher {
    /// Reduced-round AES boomerang (`upper_rounds` E0 + 1 BCT switch + `lower_rounds` E1).
    Aes {
        upper_rounds: usize,
        lower_rounds: usize,
    },
    /// Reduced-round SPECK-32/64 ARX boomerang (`upper_rounds` E0 + `lower_rounds` E1).
    Speck32 {
        upper_rounds: usize,
        lower_rounds: usize,
    },
    /// 16-bit (4-nibble) invertible SPN with a custom bijective 4-bit S-box (e.g. `PRESENT_SBOX`),
    /// supporting exact BCT MILP AND live boomerang quartet encryption/decryption verification.
    ToySpn16 {
        name: String,
        sbox: Vec<u8>,
        upper_rounds: usize,
        lower_rounds: usize,
    },
}

/// Complete Boomerang / BCT MILP + concrete quartet verification report.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct BoomerangBctReport {
    pub cipher: String,
    pub upper_rounds: usize,
    pub lower_rounds: usize,
    pub total_rounds: usize,
    pub max_bct: u32,
    pub best_switch_di: u8,
    pub best_switch_do: u8,
    pub switch_prob: f64,
    pub milp_backend: String,
    pub upper_active_sboxes: usize,
    pub switch_active_sboxes: usize,
    pub lower_active_sboxes: usize,
    /// Optimal total boomerang weight (`-log2(p^2 * r * q^2)`).
    pub total_boomerang_weight: f64,
    pub predicted_boomerang_prob: f64,
    pub quartet_trials: usize,
    pub quartet_hits: usize,
    /// Concrete re-executed boomerang quartet `([P1, P2, P3, P4], [C1, C2, C3, C4])`.
    pub witness_quartet: Option<([u64; 4], [u64; 4])>,
    pub verified: bool,
    pub summary: String,
}

fn best_nonzero_bct_entry(sbox: &[u8]) -> Result<(u32, u8, u8, f64), String> {
    validate_bijective_sbox(sbox)?;
    let n = sbox.len();
    let bct = compute_bct(sbox);
    let mut best_val = 0u32;
    let mut best_di = 1usize;
    let mut best_do = 1usize;
    for di in 1..n {
        for do_ in 1..n {
            if bct[di][do_] > best_val {
                best_val = bct[di][do_];
                best_di = di;
                best_do = do_;
            }
        }
    }
    if best_val == 0 {
        return Err("S-box BCT has no positive non-trivial switch entry".to_string());
    }
    Ok((
        best_val,
        best_di as u8,
        best_do as u8,
        (best_val as f64) / (n as f64),
    ))
}

/// 16-bit SPN bit permutation (4x4 transpose across 4 nibbles: bit `b` of nibble `k` -> bit `k` of nibble `b`).
#[inline]
fn toy_spn16_perm(x: u16) -> u16 {
    let mut out = 0u16;
    for nib in 0..4u32 {
        for bit in 0..4u32 {
            let v = (x >> (nib * 4 + bit)) & 1;
            out |= v << (bit * 4 + nib);
        }
    }
    out
}

fn toy_spn16_encrypt(mut x: u16, sbox: &[u8], rks: &[u16]) -> u16 {
    for (r, &rk) in rks.iter().enumerate() {
        x ^= rk;
        let mut s = 0u16;
        for nib in 0..4u32 {
            let n4 = ((x >> (4 * nib)) & 0xF) as usize;
            s |= (sbox[n4] as u16) << (4 * nib);
        }
        x = if r + 1 < rks.len() {
            toy_spn16_perm(s)
        } else {
            s
        };
    }
    x
}

fn toy_spn16_decrypt(mut x: u16, inv_sbox: &[u8], rks: &[u16]) -> u16 {
    for (r, &rk) in rks.iter().enumerate().rev() {
        if r + 1 < rks.len() {
            x = toy_spn16_perm(x); // 4x4 transpose is an involution!
        }
        let mut s = 0u16;
        for nib in 0..4u32 {
            let n4 = ((x >> (4 * nib)) & 0xF) as usize;
            s |= (inv_sbox[n4] as u16) << (4 * nib);
        }
        x = s ^ rk;
    }
    x
}

/// Analyze boomerang distinguishers via exact BCT computation, 2-part upper/lower MILP
/// active S-box optimization (`proofoven-solver`), and concrete boomerang quartet re-execution.
pub fn analyze_boomerang_bct(cipher: BoomerangCipher) -> Result<BoomerangBctReport, String> {
    match cipher {
        BoomerangCipher::Aes {
            upper_rounds,
            lower_rounds,
        } => {
            if upper_rounds == 0 || lower_rounds == 0 || upper_rounds + lower_rounds > 6 {
                return Err(format!(
                    "AES boomerang BCT requires upper_rounds>=1, lower_rounds>=1, sum<=6 \
                     (got {upper_rounds}+{lower_rounds})"
                ));
            }
            let (max_bct, best_di, best_do, switch_prob) = best_nonzero_bct_entry(&AES_SBOX)?;
            let inv_aes = invert_sbox(&AES_SBOX)?;

            // Decoupled upper/lower byte-level ShiftRows + MixColumns MDS branch-number-5
            // boomerang MILP (Mouha et al., 2011; Cid et al., 2018 BCT):
            //   - Upper trail `u[0..=upper_rounds]` propagates `Delta_in -> Delta_mid`
            //   - Lower trail `l[0..=lower_rounds]` propagates `nabla_mid -> nabla_out`
            //   - Switch S-box layer `SB_{upper_rounds}` charges `w_bct` only on bytes where
            //     BOTH `Delta_mid` and `nabla_mid` are active (`BCT(Delta,0)=BCT(0,nabla)=1`).
            // Note: byte-active lower-bound model (uses `max_ddt^2` and `max_bct`; ignores
            // exact byte values, key schedule correlations, and UBCT/LBCT).
            let w_ddt_sq = 12.0_f64;
            let w_bct = -switch_prob.log2();
            let mut model = MilpModel::new(MilpSense::Minimize);
            let total_r = upper_rounds + 1 + lower_rounds;
            let mut u = vec![vec![vec![0usize; 4]; 4]; upper_rounds + 1];
            let mut l = vec![vec![vec![0usize; 4]; 4]; lower_rounds + 1];
            let mut b = vec![vec![0usize; 4]; 4];
            for r in 0..=upper_rounds {
                let coeff = if r < upper_rounds { w_ddt_sq } else { 0.0 };
                for c in 0..4 {
                    for row in 0..4 {
                        u[r][c][row] = model.add_binary_var(format!("b_u_{r}_{c}_{row}"), coeff);
                    }
                }
            }
            for r in 0..=lower_rounds {
                let coeff = if r > 0 { w_ddt_sq } else { 0.0 };
                for c in 0..4 {
                    for row in 0..4 {
                        l[r][c][row] = model.add_binary_var(format!("b_l_{r}_{c}_{row}"), coeff);
                    }
                }
            }
            for c in 0..4 {
                for row in 0..4 {
                    b[c][row] = model.add_binary_var(format!("b_sw_{c}_{row}"), w_bct);
                    model.add_ge(
                        vec![
                            (b[c][row], 1.0),
                            (u[upper_rounds][c][row], -1.0),
                            (l[0][c][row], -1.0),
                        ],
                        -1.0,
                    );
                }
            }
            // Non-trivial upper and lower trails.
            let mut u_nontrivial = Vec::with_capacity(16);
            let mut l_nontrivial = Vec::with_capacity(16);
            for c in 0..4 {
                for row in 0..4 {
                    u_nontrivial.push((u[0][c][row], 1.0));
                    l_nontrivial.push((l[lower_rounds][c][row], 1.0));
                }
            }
            model.add_ge(u_nontrivial, 1.0);
            model.add_ge(l_nontrivial, 1.0);
            // Exact ShiftRows + MixColumns MDS branch number 5 within upper and lower trails.
            for (tag, trail, rounds) in [("u", &u, upper_rounds), ("l", &l, lower_rounds)] {
                for r in 0..rounds {
                    for c in 0..4 {
                        let d = model.add_binary_var(format!("b_d_{tag}_{r}_{c}"), 0.0);
                        let mut branch_terms = Vec::with_capacity(9);
                        for row in 0..4 {
                            let in_var = trail[r][(c + row) % 4][row];
                            let out_var = trail[r + 1][c][row];
                            branch_terms.push((in_var, 1.0));
                            branch_terms.push((out_var, 1.0));
                            model.add_ge(vec![(d, 1.0), (in_var, -1.0)], 0.0);
                            model.add_ge(vec![(d, 1.0), (out_var, -1.0)], 0.0);
                        }
                        branch_terms.push((d, -5.0));
                        model.add_ge(branch_terms, 0.0);
                    }
                }
            }

            let sol = solve_milp(&model)?;
            if sol.status != MilpStatus::Optimal {
                return Err(format!("AES boomerang MILP failed: {:?}", sol.status));
            }
            let state_active = |st: &[Vec<usize>]| -> usize {
                st.iter()
                    .flatten()
                    .filter(|&&v| sol.value(v) > 0.5)
                    .count()
            };
            let upper_active: usize = (0..upper_rounds).map(|r| state_active(&u[r])).sum();
            let switch_active = state_active(&b);
            let lower_active: usize = (1..=lower_rounds).map(|r| state_active(&l[r])).sum();
            let total_weight = sol.objective_value;
            let predicted_prob = 2.0_f64.powf(-total_weight);

            // Concrete exhaustive BCT quartet verification on AES S-box for `(best_di, best_do)`:
            let mut hits = 0usize;
            let mut witness = None;
            for x1 in 0..=255u8 {
                let x2 = x1 ^ best_di;
                let y1 = AES_SBOX[x1 as usize];
                let y2 = AES_SBOX[x2 as usize];
                let y3 = y1 ^ best_do;
                let y4 = y2 ^ best_do;
                let x3 = inv_aes[y3 as usize];
                let x4 = inv_aes[y4 as usize];
                if (x3 ^ x4) == best_di {
                    hits += 1;
                    if witness.is_none() {
                        witness = Some((
                            [x1 as u64, x2 as u64, x3 as u64, x4 as u64],
                            [y1 as u64, y2 as u64, y3 as u64, y4 as u64],
                        ));
                    }
                }
            }
            let sbox_verified = hits == max_bct as usize
                && witness.is_some_and(|(p, c)| {
                    AES_SBOX[p[0] as usize] as u64 == c[0]
                        && AES_SBOX[p[1] as usize] as u64 == c[1]
                        && (c[0] ^ c[2]) == best_do as u64
                        && (c[1] ^ c[3]) == best_do as u64
                        && inv_aes[c[2] as usize] as u64 == p[2]
                        && inv_aes[c[3] as usize] as u64 == p[3]
                        && (p[2] ^ p[3]) == best_di as u64
                });
            // A 1-round single-S-box BCT enumeration does NOT execute or verify a full
            // `(upper_rounds + 1 + lower_rounds)`-round AES-128 boomerang quartet (`DS:EXT-GW5-78`).
            let _ = witness;
            let full_cipher_verified = false;

            let summary = format!(
                "AES ({upper_rounds}+1+{lower_rounds}={total_r}r) Boomerang BCT MILP ({}): \
                 decoupled upper/lower byte-active lower-bound model (ignores exact byte values, key schedule, UBCT/LBCT); \
                 max_bct={max_bct}/256 at ({best_di:#04x},{best_do:#04x}), \
                 active=[U:{upper_active}, S:{switch_active}, L:{lower_active}], \
                 weight={total_weight:.2} (prob=2^-{total_weight:.2}), \
                 1-round S-box BCT check hits={hits}/256 (sbox_verified={sbox_verified}), \
                 full-cipher {total_r}-round quartet NOT executed (verified={full_cipher_verified})",
                sol.backend
            );

            Ok(BoomerangBctReport {
                cipher: "AES-128".to_string(),
                upper_rounds,
                lower_rounds,
                total_rounds: total_r,
                max_bct,
                best_switch_di: best_di,
                best_switch_do: best_do,
                switch_prob,
                milp_backend: sol.backend,
                upper_active_sboxes: upper_active,
                switch_active_sboxes: switch_active,
                lower_active_sboxes: lower_active,
                total_boomerang_weight: total_weight,
                predicted_boomerang_prob: predicted_prob,
                quartet_trials: 256,
                quartet_hits: hits,
                witness_quartet: None,
                verified: full_cipher_verified,
                summary,
            })
        }
        BoomerangCipher::ToySpn16 {
            name,
            sbox,
            upper_rounds,
            lower_rounds,
        } => {
            let bits = validate_bijective_sbox(&sbox)?;
            if bits != 4 {
                return Err(format!(
                    "ToySpn16 requires a 4-bit bijective S-box (16 entries), got {bits}-bit"
                ));
            }
            if upper_rounds == 0 || lower_rounds == 0 || upper_rounds + lower_rounds > 4 {
                return Err(format!(
                    "ToySpn16 boomerang requires upper_rounds>=1, lower_rounds>=1, sum<=4 \
                     (got {upper_rounds}+{lower_rounds})"
                ));
            }
            let inv_sbox = invert_sbox(&sbox)?;
            let ddt = compute_ddt(&sbox);
            let max_ddt = (1..16)
                .flat_map(|dx| ddt[dx].iter().copied())
                .max()
                .unwrap_or(1);
            let (max_bct, best_di, best_do, switch_prob) = best_nonzero_bct_entry(&sbox)?;

            // Match exact `total_r = upper_rounds + lower_rounds` rounds executed below
            // (no phantom extra switch layer) with nibble-level 4x4 bit-transpose coupling (`R3-TRG-09`).
            let total_r = upper_rounds + lower_rounds;
            let w_ddt_sq = -2.0 * ((max_ddt as f64) / 16.0).log2();
            let w_bct = -switch_prob.log2();
            let mut model = MilpModel::new(MilpSense::Minimize);
            let mut n_vars = vec![vec![0usize; 4]; total_r];
            let switch_round = upper_rounds.min(total_r - 1);
            for r in 0..total_r {
                let coeff = if r == switch_round {
                    w_bct
                } else {
                    w_ddt_sq
                };
                for nib in 0..4 {
                    n_vars[r][nib] = model.add_binary_var(format!("spn_n_{r}_{nib}"), coeff);
                }
            }
            // Non-trivial trail in round 0.
            model.add_ge(n_vars[0].iter().map(|&v| (v, 1.0)).collect(), 1.0);
            // Under the 4x4 bit-transpose permutation, each active nibble in round r can activate
            // at least one nibble in round r+1 (and total active nibbles across r -> r+1 is >= 2).
            for r in 0..(total_r - 1) {
                let sum_r: Vec<(usize, f64)> = n_vars[r].iter().map(|&v| (v, 1.0)).collect();
                let sum_next: Vec<(usize, f64)> =
                    n_vars[r + 1].iter().map(|&v| (v, 1.0)).collect();
                // Coupling: if round r has k active nibbles, round r+1 must have >= 1 active nibble.
                let mut fwd_terms = sum_next.clone();
                fwd_terms.push((n_vars[r][0], -1.0));
                model.add_ge(fwd_terms, 0.0);
                for nib in 1..4 {
                    let mut ft = sum_next.clone();
                    ft.push((n_vars[r][nib], -1.0));
                    model.add_ge(ft, 0.0);
                }
                let mut bwd_terms = sum_r.clone();
                for nib in 0..4 {
                    let mut bt = bwd_terms.clone();
                    bt.push((n_vars[r + 1][nib], -1.0));
                    model.add_ge(bt, 0.0);
                }
                bwd_terms.clear();
            }

            let sol = solve_milp(&model)?;
            if sol.status != MilpStatus::Optimal {
                return Err(format!("{name} boomerang MILP failed: {:?}", sol.status));
            }
            let r_active = |r: usize| -> usize {
                n_vars[r].iter().filter(|&&v| sol.value(v) > 0.5).count()
            };
            let upper_active: usize = (0..switch_round).map(r_active).sum();
            let switch_active = r_active(switch_round);
            let lower_active: usize = ((switch_round + 1)..total_r).map(r_active).sum();
            let total_weight = sol.objective_value;
            let predicted_prob = 2.0_f64.powf(-total_weight);

            // Live concrete boomerang quartet execution on the full `(upper_rounds + lower_rounds)` SPN!
            // Choose best single-nibble upper input diff `alpha` and lower output diff `delta`
            // using the real BCT/DDT optimal transitions.
            let rks: Vec<u16> = (0..total_r)
                .map(|r| 0x1357_u16.wrapping_mul((r as u16) + 1) ^ 0xA55A)
                .collect();

            // Pick highest-DDT single-nibble upper diff `alpha -> dy` preferring weight-1 `dy`
            // so the 4x4 bit-transpose maps it cleanly into a single active nibble at the switch!
            let mut best_alpha = best_di as u16;
            let mut best_ddt_score = 0u32;
            let mut best_target_nib = 0u32;
            for dx in 1..16usize {
                for bit in 0..4u32 {
                    let dy = 1usize << bit;
                    if ddt[dx][dy] > best_ddt_score {
                        best_ddt_score = ddt[dx][dy];
                        best_alpha = dx as u16;
                        best_target_nib = bit;
                    }
                }
            }
            let alpha = best_alpha;
            let delta = (best_do as u16) << (4 * best_target_nib);

            let quartet_trials = 4096usize;
            let mut quartet_hits = 0usize;
            let mut witness = None;
            let mut rng = 0xB00E_CAFE_1234_5678_u64 ^ (total_r as u64);
            for _ in 0..quartet_trials {
                rng = splitmix64_next(rng);
                let p1 = (rng & 0xFFFF) as u16;
                let p2 = p1 ^ alpha;
                let c1 = toy_spn16_encrypt(p1, &sbox, &rks);
                let c2 = toy_spn16_encrypt(p2, &sbox, &rks);
                let c3 = c1 ^ delta;
                let c4 = c2 ^ delta;
                let p3 = toy_spn16_decrypt(c3, &inv_sbox, &rks);
                let p4 = toy_spn16_decrypt(c4, &inv_sbox, &rks);
                if (p3 ^ p4) == alpha {
                    quartet_hits += 1;
                    if witness.is_none() {
                        witness = Some((
                            [p1 as u64, p2 as u64, p3 as u64, p4 as u64],
                            [c1 as u64, c2 as u64, c3 as u64, c4 as u64],
                        ));
                    }
                }
            }

            // Independently re-execute the concrete witness quartet!
            let verified = witness.is_some_and(|(p, c)| {
                let re_c1 = toy_spn16_encrypt(p[0] as u16, &sbox, &rks) as u64;
                let re_c2 = toy_spn16_encrypt(p[1] as u16, &sbox, &rks) as u64;
                let re_p3 = toy_spn16_decrypt(c[2] as u16, &inv_sbox, &rks) as u64;
                let re_p4 = toy_spn16_decrypt(c[3] as u16, &inv_sbox, &rks) as u64;
                (p[0] ^ p[1]) == alpha as u64
                    && re_c1 == c[0]
                    && re_c2 == c[1]
                    && (c[0] ^ c[2]) == delta as u64
                    && (c[1] ^ c[3]) == delta as u64
                    && re_p3 == p[2]
                    && re_p4 == p[3]
                    && (re_p3 ^ re_p4) == alpha as u64
            });

            let summary = format!(
                "{name} ({upper_rounds}+{lower_rounds}={total_r}r) Boomerang BCT MILP ({}): \
                 single-trail DDT^2+BCT lower-bound weight={total_weight:.2}, \
                 max_bct={max_bct}/16 at ({best_di:#x},{best_do:#x}), \
                 quartets={quartet_hits}/{quartet_trials}, verified={verified}",
                sol.backend
            );

            Ok(BoomerangBctReport {
                cipher: name,
                upper_rounds,
                lower_rounds,
                total_rounds: total_r,
                max_bct,
                best_switch_di: best_di,
                best_switch_do: best_do,
                switch_prob,
                milp_backend: sol.backend,
                upper_active_sboxes: upper_active,
                switch_active_sboxes: switch_active,
                lower_active_sboxes: lower_active,
                total_boomerang_weight: total_weight,
                predicted_boomerang_prob: predicted_prob,
                quartet_trials,
                quartet_hits,
                witness_quartet: witness,
                verified,
                summary,
            })
        }
        BoomerangCipher::Speck32 {
            upper_rounds,
            lower_rounds,
        } => {
            if !(1..=3).contains(&upper_rounds) || !(1..=3).contains(&lower_rounds) {
                return Err(format!(
                    "SPECK-32/64 boomerang supports upper_rounds and lower_rounds in 1..=3 \
                     (got {upper_rounds}+{lower_rounds})"
                ));
            }
            let e0 = find_speck32_differential_trail(upper_rounds)?;
            let e1 = find_speck32_differential_trail(lower_rounds)?;

            let mut model = MilpModel::new(MilpSense::Minimize);
            let w0 = model.add_integer_var("speck_w0", e0.total_weight as f64, 32.0, 2.0);
            let w1 = model.add_integer_var("speck_w1", e1.total_weight as f64, 32.0, 2.0);
            model.add_ge(vec![(w0, 1.0)], e0.total_weight as f64);
            model.add_ge(vec![(w1, 1.0)], e1.total_weight as f64);
            let sol = solve_milp(&model)?;
            if sol.status != MilpStatus::Optimal {
                return Err(format!("SPECK-32/64 boomerang MILP failed: {:?}", sol.status));
            }

            let total_r = upper_rounds + lower_rounds;
            let total_weight = sol.objective_value;
            let predicted_prob = 2.0_f64.powf(-total_weight);
            let key: [u16; 4] = [0x1918, 0x1110, 0x0908, 0x0100];
            let rks = speck32_64_expand_key(key, total_r);
            let alpha = e0.round_diffs[0];
            let delta = e1.round_diffs[lower_rounds];

            let pack = |p: (u16, u16)| ((p.0 as u64) << 16) | (p.1 as u64);
            let unpack = |v: u64| (((v >> 16) & 0xFFFF) as u16, (v & 0xFFFF) as u16);

            let quartet_trials = 8192usize;
            let mut quartet_hits = 0usize;
            let mut witness = None;
            let mut rng = 0x5EC4_B00E_9876_5432_u64 ^ (total_r as u64);
            for _ in 0..quartet_trials {
                rng = splitmix64_next(rng);
                let p1 = ((rng & 0xFFFF) as u16, ((rng >> 16) & 0xFFFF) as u16);
                let p2 = (p1.0 ^ alpha.0, p1.1 ^ alpha.1);
                let c1 = speck32_64_encrypt(p1, &rks);
                let c2 = speck32_64_encrypt(p2, &rks);
                let c3 = (c1.0 ^ delta.0, c1.1 ^ delta.1);
                let c4 = (c2.0 ^ delta.0, c2.1 ^ delta.1);
                let p3 = speck32_64_decrypt(c3, &rks);
                let p4 = speck32_64_decrypt(c4, &rks);
                if (p3.0 ^ p4.0, p3.1 ^ p4.1) == alpha {
                    quartet_hits += 1;
                    if witness.is_none() {
                        witness = Some((
                            [pack(p1), pack(p2), pack(p3), pack(p4)],
                            [pack(c1), pack(c2), pack(c3), pack(c4)],
                        ));
                    }
                }
            }

            let verified = witness.is_some_and(|(p, c)| {
                let p1 = unpack(p[0]);
                let p2 = unpack(p[1]);
                let c1 = unpack(c[0]);
                let c2 = unpack(c[1]);
                let c3 = unpack(c[2]);
                let c4 = unpack(c[3]);
                let re_c1 = speck32_64_encrypt(p1, &rks);
                let re_c2 = speck32_64_encrypt(p2, &rks);
                let re_p3 = speck32_64_decrypt(c3, &rks);
                let re_p4 = speck32_64_decrypt(c4, &rks);
                (p1.0 ^ p2.0, p1.1 ^ p2.1) == alpha
                    && re_c1 == c1
                    && re_c2 == c2
                    && (c1.0 ^ c3.0, c1.1 ^ c3.1) == delta
                    && (c2.0 ^ c4.0, c2.1 ^ c4.1) == delta
                    && pack(re_p3) == p[2]
                    && pack(re_p4) == p[3]
                    && (re_p3.0 ^ re_p4.0, re_p3.1 ^ re_p4.1) == alpha
            });

            let summary = format!(
                "SPECK-32/64 ({upper_rounds}+{lower_rounds}={total_r}r) ARX Boomerang ({}): \
                 E0_w={}, E1_w={}, total_weight={total_weight:.1} (prob=2^-{total_weight:.1}), \
                 quartets={quartet_hits}/{quartet_trials}, verified={verified}",
                sol.backend, e0.total_weight, e1.total_weight
            );

            Ok(BoomerangBctReport {
                cipher: "SPECK-32/64".to_string(),
                upper_rounds,
                lower_rounds,
                total_rounds: total_r,
                max_bct: 0,
                best_switch_di: 0,
                best_switch_do: 0,
                switch_prob: 1.0,
                milp_backend: sol.backend,
                upper_active_sboxes: upper_rounds,
                switch_active_sboxes: 0,
                lower_active_sboxes: lower_rounds,
                total_boomerang_weight: total_weight,
                predicted_boomerang_prob: predicted_prob,
                quartet_trials,
                quartet_hits,
                witness_quartet: witness,
                verified,
                summary,
            })
        }
    }
}


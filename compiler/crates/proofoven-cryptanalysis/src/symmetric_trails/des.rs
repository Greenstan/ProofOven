use serde::{Deserialize, Serialize};

use super::ascon::splitmix64_next;

// ============================================================================
// 3. DES Reduced-Round Feistel Differential Trail Finder (Real FIPS 46-3 S-boxes)
// ============================================================================

/// Standard FIPS 46-3 DES Expansion table E (32 -> 48 bits, 1-indexed from MSB).
pub const DES_E: [u8; 48] = [
    32, 1, 2, 3, 4, 5, 4, 5, 6, 7, 8, 9, 8, 9, 10, 11, 12, 13, 12, 13, 14, 15, 16, 17, 16, 17, 18,
    19, 20, 21, 20, 21, 22, 23, 24, 25, 24, 25, 26, 27, 28, 29, 28, 29, 30, 31, 32, 1,
];

/// Standard FIPS 46-3 DES P-box permutation (32 -> 32 bits, 1-indexed from MSB).
pub const DES_P: [u8; 32] = [
    16, 7, 20, 21, 29, 12, 28, 17, 1, 15, 23, 26, 5, 18, 31, 10, 2, 8, 24, 14, 32, 27, 3, 9, 19,
    13, 30, 6, 22, 11, 4, 25,
];

/// Standard FIPS 46-3 DES S-boxes S1..S8 (each 4 rows x 16 columns).
pub const DES_SBOXES: [[u8; 64]; 8] = [
    // S1
    [
        14, 4, 13, 1, 2, 15, 11, 8, 3, 10, 6, 12, 5, 9, 0, 7, 0, 15, 7, 4, 14, 2, 13, 1, 10, 6, 12,
        11, 9, 5, 3, 8, 4, 1, 14, 8, 13, 6, 2, 11, 15, 12, 9, 7, 3, 10, 5, 0, 15, 12, 8, 2, 4, 9,
        1, 7, 5, 11, 3, 14, 10, 0, 6, 13,
    ],
    // S2
    [
        15, 1, 8, 14, 6, 11, 3, 4, 9, 7, 2, 13, 12, 0, 5, 10, 3, 13, 4, 7, 15, 2, 8, 14, 12, 0, 1,
        10, 6, 9, 11, 5, 0, 14, 7, 11, 10, 4, 13, 1, 5, 8, 12, 6, 9, 3, 2, 15, 13, 8, 10, 1, 3, 15,
        4, 2, 11, 6, 7, 12, 0, 5, 14, 9,
    ],
    // S3
    [
        10, 0, 9, 14, 6, 3, 15, 5, 1, 13, 12, 7, 11, 4, 2, 8, 13, 7, 0, 9, 3, 4, 6, 10, 2, 8, 5,
        14, 12, 11, 15, 1, 13, 6, 4, 9, 8, 15, 3, 0, 11, 1, 2, 12, 5, 10, 14, 7, 1, 10, 13, 0, 6,
        9, 8, 7, 4, 15, 14, 3, 11, 5, 2, 12,
    ],
    // S4
    [
        7, 13, 14, 3, 0, 6, 9, 10, 1, 2, 8, 5, 11, 12, 4, 15, 13, 8, 11, 5, 6, 15, 0, 3, 4, 7, 2,
        12, 1, 10, 14, 9, 10, 6, 9, 0, 12, 11, 7, 13, 15, 1, 3, 14, 5, 2, 8, 4, 3, 15, 0, 6, 10, 1,
        13, 8, 9, 4, 5, 11, 12, 7, 2, 14,
    ],
    // S5
    [
        2, 12, 4, 1, 7, 10, 11, 6, 8, 5, 3, 15, 13, 0, 14, 9, 14, 11, 2, 12, 4, 7, 13, 1, 5, 0, 15,
        10, 3, 9, 8, 6, 4, 2, 1, 11, 10, 13, 7, 8, 15, 9, 12, 5, 6, 3, 0, 14, 11, 8, 12, 7, 1, 14,
        2, 13, 6, 15, 0, 9, 10, 4, 5, 3,
    ],
    // S6
    [
        12, 1, 10, 15, 9, 2, 6, 8, 0, 13, 3, 4, 14, 7, 5, 11, 10, 15, 4, 2, 7, 12, 9, 5, 6, 1, 13,
        14, 0, 11, 3, 8, 9, 14, 15, 5, 2, 8, 12, 3, 7, 0, 4, 10, 1, 13, 11, 6, 4, 3, 2, 12, 9, 5,
        15, 10, 11, 14, 1, 7, 6, 0, 8, 13,
    ],
    // S7
    [
        4, 11, 2, 14, 15, 0, 8, 13, 3, 12, 9, 7, 5, 10, 6, 1, 13, 0, 11, 7, 4, 9, 1, 10, 14, 3, 5,
        12, 2, 15, 8, 6, 1, 4, 11, 13, 12, 3, 7, 14, 10, 15, 6, 8, 0, 5, 9, 2, 6, 11, 13, 8, 1, 4,
        10, 7, 9, 5, 0, 15, 14, 2, 3, 12,
    ],
    // S8
    [
        13, 2, 8, 4, 6, 15, 11, 1, 10, 9, 3, 14, 5, 0, 12, 7, 1, 15, 13, 8, 10, 3, 7, 4, 12, 5, 6,
        11, 0, 14, 9, 2, 7, 11, 4, 1, 9, 12, 14, 2, 0, 6, 10, 13, 15, 3, 5, 8, 2, 1, 14, 7, 4, 10,
        8, 13, 15, 12, 9, 0, 3, 5, 6, 11,
    ],
];

/// Evaluate a single DES S-box (`sbox_idx in 0..8`) on a 6-bit input `x6`.
#[inline]
pub fn des_sbox_lookup(sbox_idx: usize, x6: u8) -> u8 {
    let row = (((x6 >> 5) & 1) << 1) | (x6 & 1);
    let col = (x6 >> 1) & 0x0F;
    DES_SBOXES[sbox_idx][(row as usize) * 16 + (col as usize)]
}

/// Apply standard DES Expansion `E` (32 bits -> 48 bits in low 48 bits of `u64`).
pub fn des_expand(r: u32) -> u64 {
    let mut out = 0u64;
    for &pos in &DES_E {
        let bit = ((r >> (32 - pos)) & 1) as u64;
        out = (out << 1) | bit;
    }
    out
}

/// Apply standard DES P-box permutation (32 bits -> 32 bits).
pub fn des_p(x: u32) -> u32 {
    let mut out = 0u32;
    for &pos in &DES_P {
        let bit = (x >> (32 - pos)) & 1;
        out = (out << 1) | bit;
    }
    out
}

/// Standard DES Feistel round function `F(R, K48) = P(S(E(R) ^ K48))`.
pub fn des_f(r: u32, round_key_48: u64) -> u32 {
    let expanded = des_expand(r) ^ (round_key_48 & 0x0000_FFFF_FFFF_FFFF);
    let mut s_out = 0u32;
    for s in 0..8 {
        let x6 = ((expanded >> (42 - 6 * s)) & 0x3F) as u8;
        let y4 = des_sbox_lookup(s, x6) as u32;
        s_out = (s_out << 4) | y4;
    }
    des_p(s_out)
}

/// Execute `round_keys.len()` Feistel rounds of DES on a 64-bit block `(L << 32) | R`.
pub fn des_encrypt_rounds(block: u64, round_keys: &[u64]) -> u64 {
    let mut l = (block >> 32) as u32;
    let mut r = block as u32;
    for &rk in round_keys {
        let next_l = r;
        let next_r = l ^ des_f(r, rk);
        l = next_l;
        r = next_r;
    }
    ((l as u64) << 32) | (r as u64)
}

/// Compute the real 64x16 Difference Distribution Tables for all 8 FIPS 46-3 DES S-boxes.
pub fn compute_des_sbox_ddts() -> [[[u32; 16]; 64]; 8] {
    let mut ddts = [[[0u32; 16]; 64]; 8];
    for s in 0..8 {
        for dx in 0..64u8 {
            for x in 0..64u8 {
                let dy = des_sbox_lookup(s, x) ^ des_sbox_lookup(s, x ^ dx);
                ddts[s][dx as usize][dy as usize] += 1;
            }
        }
    }
    ddts
}

/// Verified reduced-round DES Feistel differential trail with concrete plaintext witness pair.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct DesDifferentialTrail {
    pub cipher: String,
    pub rounds: usize,
    pub input_diff: u64,
    pub output_diff: u64,
    pub round_diffs: Vec<(u32, u32)>,
    pub active_sboxes_per_round: Vec<usize>,
    pub expected_prob: f64,
    pub round_keys: Vec<u64>,
    pub witness_pt1: u64,
    pub witness_pt2: u64,
    pub witness_ct1: u64,
    pub witness_ct2: u64,
    pub empirical_hits: usize,
    pub empirical_trials: usize,
    pub verified: bool,
    pub summary: String,
}

/// Find a high-probability 2-round or 3-round DES Feistel differential trail using the
/// real FIPS 46-3 S-box DDTs and concretely verify it with an executed plaintext pair.
pub fn find_des_differential_trail(rounds: usize) -> Result<DesDifferentialTrail, String> {
    if rounds != 2 && rounds != 3 {
        return Err(format!(
            "DES reduced-round Feistel differential finder supports 2 or 3 rounds (got {rounds})"
        ));
    }

    let ddts = compute_des_sbox_ddts();

    // Scan all single-nibble 32-bit R-differences (covering every 1-S-box and adjacent 2-S-box pattern)
    // to find the highest-probability F-function differential `delta_r -> delta_f`.
    let mut best_prob = 0.0_f64;
    let mut best_dr = 0u32;
    let mut best_df = 0u32;
    let mut best_active = 0usize;

    for nibble_idx in 0..8usize {
        for nibble_val in 1..16u32 {
            let dr = nibble_val << (28 - 4 * nibble_idx);
            let e_diff = des_expand(dr);
            let mut prob = 1.0_f64;
            let mut s_out_diff = 0u32;
            let mut active = 0usize;

            for s in 0..8 {
                let dx = ((e_diff >> (42 - 6 * s)) & 0x3F) as usize;
                let dy = if dx == 0 {
                    0usize
                } else {
                    active += 1;
                    let (best_y, &cnt) = ddts[s][dx]
                        .iter()
                        .enumerate()
                        .max_by_key(|&(_, c)| *c)
                        .expect("non-empty DDT row");
                    prob *= (cnt as f64) / 64.0;
                    best_y
                };
                s_out_diff = (s_out_diff << 4) | (dy as u32);
            }

            if prob > best_prob {
                best_prob = prob;
                best_dr = dr;
                best_df = des_p(s_out_diff);
                best_active = active;
            }
        }
    }

    if best_prob <= 0.0 {
        return Err("failed to locate positive-probability DES F-function differential".to_string());
    }

    let (round_diffs, active_sboxes_per_round, expected_prob) = if rounds == 2 {
        // 2-round Biham–Shamir Feistel differential:
        //   R1: (dr, 0) -> (0, dr)        [prob 1, 0 active S-boxes]
        //   R2: (0, dr) -> (dr, df)       [prob best_prob, best_active S-boxes]
        (
            vec![(best_dr, 0), (0, best_dr), (best_dr, best_df)],
            vec![0, best_active],
            best_prob,
        )
    } else {
        // 3-round Biham–Shamir Feistel differential:
        //   R1: (df, dr) -> (dr, 0)       [prob best_prob, best_active S-boxes]
        //   R2: (dr, 0)  -> (0, dr)       [prob 1, 0 active S-boxes]
        //   R3: (0, dr)  -> (dr, df)      [prob best_prob, best_active S-boxes]
        (
            vec![
                (best_df, best_dr),
                (best_dr, 0),
                (0, best_dr),
                (best_dr, best_df),
            ],
            vec![best_active, 0, best_active],
            best_prob * best_prob,
        )
    };

    let input_diff = ((round_diffs[0].0 as u64) << 32) | (round_diffs[0].1 as u64);
    let output_diff = ((round_diffs[rounds].0 as u64) << 32) | (round_diffs[rounds].1 as u64);

    // Concrete deterministic 48-bit round keys.
    let round_keys: Vec<u64> = (0..rounds)
        .map(|r| (0x1B02_EFFC_7072_u64.wrapping_mul((r as u64) + 1)) & 0x0000_FFFF_FFFF_FFFF)
        .collect();

    let empirical_trials = 4096usize;
    let mut empirical_hits = 0usize;
    let mut witness: Option<(u64, u64, u64, u64)> = None;
    let mut rng_state = 0xD1B5_4A32_D192_ED03_u64 ^ (rounds as u64);

    for _ in 0..empirical_trials {
        rng_state = splitmix64_next(rng_state);
        let pt1 = rng_state;
        let pt2 = pt1 ^ input_diff;

        let mut l1 = (pt1 >> 32) as u32;
        let mut r1 = pt1 as u32;
        let mut l2 = (pt2 >> 32) as u32;
        let mut r2 = pt2 as u32;
        let mut all_match = true;

        for (r, &rk) in round_keys.iter().enumerate() {
            let nl1 = r1;
            let nr1 = l1 ^ des_f(r1, rk);
            let nl2 = r2;
            let nr2 = l2 ^ des_f(r2, rk);
            l1 = nl1;
            r1 = nr1;
            l2 = nl2;
            r2 = nr2;
            if (l1 ^ l2, r1 ^ r2) != round_diffs[r + 1] {
                all_match = false;
                break;
            }
        }
        if all_match {
            empirical_hits += 1;
            if witness.is_none() {
                let ct1 = ((l1 as u64) << 32) | (r1 as u64);
                let ct2 = ((l2 as u64) << 32) | (r2 as u64);
                witness = Some((pt1, pt2, ct1, ct2));
            }
        }
    }

    let (witness_pt1, witness_pt2, witness_ct1, witness_ct2) = witness
        .ok_or_else(|| format!("failed to find concrete plaintext pair for DES {rounds}-round trail"))?;

    let re_ct1 = des_encrypt_rounds(witness_pt1, &round_keys);
    let re_ct2 = des_encrypt_rounds(witness_pt2, &round_keys);
    let verified = (witness_pt1 ^ witness_pt2) == input_diff
        && re_ct1 == witness_ct1
        && re_ct2 == witness_ct2
        && (re_ct1 ^ re_ct2) == output_diff;

    let summary = format!(
        "DES {rounds}-round Feistel differential trail: {input_diff:#018x} -> {output_diff:#018x}, \
         expected_prob={expected_prob:.5}, empirical={empirical_hits}/{empirical_trials}, \
         concrete_verified={verified}"
    );

    Ok(DesDifferentialTrail {
        cipher: "DES (FIPS 46-3)".to_string(),
        rounds,
        input_diff,
        output_diff,
        round_diffs,
        active_sboxes_per_round,
        expected_prob,
        round_keys,
        witness_pt1,
        witness_pt2,
        witness_ct1,
        witness_ct2,
        empirical_hits,
        empirical_trials,
        verified,
        summary,
    })
}


use serde::{Deserialize, Serialize};

use super::ascon::splitmix64_next;
use super::chacha::chacha_quarter_round;
use super::speck::{speck32_64_encrypt, speck32_64_expand_key};

// ============================================================================
// 6c. Rotational-XOR Trail Search (`search_rotational_xor_arx`)
// ============================================================================

/// Exact Khovratovich–Nikolić (FSE 2010) / Daum modular-addition rotational probability:
/// `Pr_{x,y}[(x <<< rot) + (y <<< rot) == (x + y) <<< rot] = (1 + 2^{r-n} + 2^{-r} + 2^{-n}) / 4`.
pub fn da_rot_prob(rot: u32, bits: u32) -> f64 {
    assert!(bits >= 2 && bits <= 64, "word width must be in 2..=64");
    let r = rot % bits;
    if r == 0 {
        return 1.0;
    }
    let term_rn = 2.0_f64.powi((r as i32) - (bits as i32));
    let term_r = 2.0_f64.powi(-(r as i32));
    let term_n = 2.0_f64.powi(-(bits as i32));
    (1.0 + term_rn + term_r + term_n) / 4.0
}

/// Exact Ashur–Liu (CRYPTO 2016) rotational-XOR modular-addition probability on `bits`-bit words
/// (`2 <= bits <= 32`):
/// `Pr_{x,y}[((x <<< rot) ^ alpha) + ((y <<< rot) ^ beta) == ((x + y) <<< rot) ^ gamma]`.
///
/// Computed in exact `O(bits)` time via 4-state carry transfer DP over the two rotation segments.
pub fn rx_add_prob(alpha: u32, beta: u32, gamma: u32, rot: u32, bits: u32) -> f64 {
    assert!((2..=32).contains(&bits), "rx_add_prob bits must be in 2..=32");
    let r = rot % bits;
    if r == 0 {
        // Pure XOR differential: reuse exact 4-state carry DP for `((x^a)+(y^b)) ^ (x+y) == gamma`.
        let mut dp = [0.0_f64; 4]; // index = (c1 << 1) | c2
        dp[0] = 1.0;
        for bit in 0..bits {
            let ab = (alpha >> bit) & 1;
            let bb = (beta >> bit) & 1;
            let gb = (gamma >> bit) & 1;
            let mut next = [0.0_f64; 4];
            for c1 in 0..2u32 {
                for c2 in 0..2u32 {
                    let cur = dp[((c1 << 1) | c2) as usize];
                    if cur == 0.0 {
                        continue;
                    }
                    for x in 0..2u32 {
                        for y in 0..2u32 {
                            let s1 = x + y + c1;
                            let s2 = (x ^ ab) + (y ^ bb) + c2;
                            if ((s1 ^ s2) & 1) == gb {
                                let nc1 = s1 >> 1;
                                let nc2 = s2 >> 1;
                                next[((nc1 << 1) | nc2) as usize] += cur * 0.25;
                            }
                        }
                    }
                }
            }
            dp = next;
        }
        return dp.iter().sum();
    }

    let low_len = r;
    let high_len = bits - r;

    let mut total_prob = 0.0_f64;
    for c_mid in 0..2u32 {
        for c_low in 0..2u32 {
            // Segment A (low `r` bits of rotated sum):
            //   S1_low = x_H + y_H + c_mid (carry-out ignored)
            //   S2_low = (x_H ^ alpha_L) + (y_H ^ beta_L) + 0 (carry-out MUST equal `c_low`)
            let mut dp_a = [0.0_f64; 4];
            dp_a[((c_mid << 1) | 0) as usize] = 1.0;
            for bit in 0..low_len {
                let ab = (alpha >> bit) & 1;
                let bb = (beta >> bit) & 1;
                let gb = (gamma >> bit) & 1;
                let mut next = [0.0_f64; 4];
                for c1 in 0..2u32 {
                    for c2 in 0..2u32 {
                        let cur = dp_a[((c1 << 1) | c2) as usize];
                        if cur == 0.0 {
                            continue;
                        }
                        for x in 0..2u32 {
                            for y in 0..2u32 {
                                let s1 = x + y + c1;
                                let s2 = (x ^ ab) + (y ^ bb) + c2;
                                if ((s1 ^ s2) & 1) == gb {
                                    let nc1 = s1 >> 1;
                                    let nc2 = s2 >> 1;
                                    next[((nc1 << 1) | nc2) as usize] += cur * 0.25;
                                }
                            }
                        }
                    }
                }
                dp_a = next;
            }
            let p_a = dp_a[(c_low) as usize] + dp_a[(2 | c_low) as usize];
            if p_a == 0.0 {
                continue;
            }

            // Segment B (high `bits - r` bits of rotated sum):
            //   S1_high = x_L + y_L + 0 (carry-out MUST equal `c_mid`)
            //   S2_high = (x_L ^ alpha_H) + (y_L ^ beta_H) + c_low (carry-out ignored)
            let mut dp_b = [0.0_f64; 4];
            dp_b[c_low as usize] = 1.0;
            for j in 0..high_len {
                let bit = r + j;
                let ab = (alpha >> bit) & 1;
                let bb = (beta >> bit) & 1;
                let gb = (gamma >> bit) & 1;
                let mut next = [0.0_f64; 4];
                for c1 in 0..2u32 {
                    for c2 in 0..2u32 {
                        let cur = dp_b[((c1 << 1) | c2) as usize];
                        if cur == 0.0 {
                            continue;
                        }
                        for x in 0..2u32 {
                            for y in 0..2u32 {
                                let s1 = x + y + c1;
                                let s2 = (x ^ ab) + (y ^ bb) + c2;
                                if ((s1 ^ s2) & 1) == gb {
                                    let nc1 = s1 >> 1;
                                    let nc2 = s2 >> 1;
                                    next[((nc1 << 1) | nc2) as usize] += cur * 0.25;
                                }
                            }
                        }
                    }
                }
                dp_b = next;
            }
            let p_b = dp_b[(c_mid << 1) as usize] + dp_b[((c_mid << 1) | 1) as usize];
            total_prob += p_a * p_b;
        }
    }
    total_prob
}

/// Target ARX cipher for rotational-XOR trail search.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum RxArxCipher {
    /// SPECK-32/64 reduced-round rotational-XOR distinguisher (`rounds` in 1..=5, `rot` in 1..16).
    Speck32 { rounds: usize, rot: u32 },
    /// ChaCha quarter-round rotational-XOR distinguisher (`rounds` in 1..=3, `rot` in 1..32).
    ChaChaQuarterRound { rounds: usize, rot: u32 },
}

/// Verified ARX rotational-XOR distinguisher report.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct RotationalXorReport {
    pub cipher: String,
    pub rounds: usize,
    pub rotation: u32,
    pub word_bits: u32,
    pub single_add_rot_prob: f64,
    pub round_rx_diffs: Vec<Vec<u32>>,
    pub predicted_rx_prob: f64,
    pub predicted_weight: f64,
    pub empirical_trials: usize,
    pub empirical_hits: usize,
    pub empirical_prob: f64,
    pub witness_in1: Vec<u32>,
    pub witness_in2: Vec<u32>,
    pub witness_out1: Vec<u32>,
    pub witness_out2: Vec<u32>,
    pub verified: bool,
    pub summary: String,
}

/// Search for a reduced-round rotational-XOR distinguisher on ARX ciphers (`SPECK-32/64` or
/// `ChaCha` quarter-round) using the exact `da_rot_prob` / `rx_add_prob` modular-addition
/// model, and independently re-execute a concrete rotated-XOR witness pair.
pub fn search_rotational_xor_arx(cipher: RxArxCipher) -> Result<RotationalXorReport, String> {
    match cipher {
        RxArxCipher::Speck32 { rounds, rot } => {
            if !(1..=5).contains(&rounds) {
                return Err(format!(
                    "SPECK-32/64 RX search supports 1..=5 rounds (got {rounds})"
                ));
            }
            if rot == 0 || rot >= 16 {
                return Err(format!(
                    "SPECK-32/64 RX rotation must be in 1..16 (got {rot})"
                ));
            }

            let base_rot_prob = da_rot_prob(rot, 16);
            // Use rotational-XOR round keys: `rk2[r] = rk1[r].rotate_left(rot) ^ dk_r`
            // (with dk_r = 0 for related-key rotational pair, or standard zero-diff RX trail).
            let rks1: Vec<u16> = speck32_64_expand_key([0x1918, 0x1110, 0x0908, 0x0100], rounds);
            let rks2: Vec<u16> = rks1.iter().map(|&k| k.rotate_left(rot)).collect();

            // Search candidate low-weight initial RX masks `(dx, dy)` for highest multi-round RX prob.
            let candidate_masks: [u16; 5] = [0x0000, 0x0001, 0x8000, 1u16 << rot, (1u16 << rot) | 1];
            let mut best_prob = 0.0_f64;
            let mut best_diffs: Vec<(u16, u16)> = Vec::new();

            for &dx0 in &candidate_masks {
                for &dy0 in &candidate_masks {
                    let mut diffs = vec![(dx0, dy0)];
                    let mut prob = 1.0_f64;
                    let (mut cur_dx, mut cur_dy) = (dx0, dy0);
                    for _ in 0..rounds {
                        let a = cur_dx.rotate_right(7);
                        let b = cur_dy;
                        // Pick best output gamma among candidate low-weight masks (starting with a^b and 0):
                        let mut best_g = 0u16;
                        let mut best_gp = 0.0_f64;
                        for &g in &[0u16, a ^ b, 1u16, 1u16 << rot, 0x8000u16] {
                            let p = rx_add_prob(a as u32, b as u32, g as u32, rot, 16);
                            if p > best_gp {
                                best_gp = p;
                                best_g = g;
                            }
                        }
                        prob *= best_gp;
                        cur_dx = best_g;
                        cur_dy = cur_dy.rotate_left(2) ^ best_g;
                        diffs.push((cur_dx, cur_dy));
                    }
                    if prob > best_prob {
                        best_prob = prob;
                        best_diffs = diffs;
                    }
                }
            }

            if best_prob <= 0.0 {
                return Err("no positive-probability SPECK-32/64 RX trail found".to_string());
            }

            let in_rx = best_diffs[0];
            let out_rx = best_diffs[rounds];
            let empirical_trials = 8192usize;
            let mut empirical_hits = 0usize;
            let mut witness = None;
            let mut rng = 0x4207_5EC4_ABCD_EF01_u64 ^ ((rounds as u64) << 8) ^ (rot as u64);

            for _ in 0..empirical_trials {
                rng = splitmix64_next(rng);
                let pt1 = ((rng & 0xFFFF) as u16, ((rng >> 16) & 0xFFFF) as u16);
                let pt2 = (pt1.0.rotate_left(rot) ^ in_rx.0, pt1.1.rotate_left(rot) ^ in_rx.1);
                let ct1 = speck32_64_encrypt(pt1, &rks1);
                let ct2 = speck32_64_encrypt(pt2, &rks2);
                let obs_rx = (ct1.0.rotate_left(rot) ^ ct2.0, ct1.1.rotate_left(rot) ^ ct2.1);
                if obs_rx == out_rx {
                    empirical_hits += 1;
                    if witness.is_none() {
                        witness = Some((pt1, pt2, ct1, ct2));
                    }
                }
            }

            let (pt1, pt2, ct1, ct2) = witness.ok_or_else(|| {
                format!("failed to find concrete SPECK-32/64 {rounds}-round RX witness")
            })?;
            let re1 = speck32_64_encrypt(pt1, &rks1);
            let re2 = speck32_64_encrypt(pt2, &rks2);
            let verified = pt2 == (pt1.0.rotate_left(rot) ^ in_rx.0, pt1.1.rotate_left(rot) ^ in_rx.1)
                && re1 == ct1
                && re2 == ct2
                && (re1.0.rotate_left(rot) ^ re2.0, re1.1.rotate_left(rot) ^ re2.1) == out_rx;

            let empirical_prob = (empirical_hits as f64) / (empirical_trials as f64);
            let predicted_weight = -best_prob.log2();
            let round_rx_diffs: Vec<Vec<u32>> = best_diffs
                .iter()
                .map(|&(a, b)| vec![a as u32, b as u32])
                .collect();

            let summary = format!(
                "SPECK-32/64 {rounds}-round RX (rot={rot}): single_add_da_rot={base_rot_prob:.5}, \
                 predicted_prob={best_prob:.5} (w={predicted_weight:.2}), \
                 empirical={empirical_hits}/{empirical_trials} ({empirical_prob:.5}), verified={verified}"
            );

            Ok(RotationalXorReport {
                cipher: "SPECK-32/64".to_string(),
                rounds,
                rotation: rot,
                word_bits: 16,
                single_add_rot_prob: base_rot_prob,
                round_rx_diffs,
                predicted_rx_prob: best_prob,
                predicted_weight,
                empirical_trials,
                empirical_hits,
                empirical_prob,
                witness_in1: vec![pt1.0 as u32, pt1.1 as u32],
                witness_in2: vec![pt2.0 as u32, pt2.1 as u32],
                witness_out1: vec![ct1.0 as u32, ct1.1 as u32],
                witness_out2: vec![ct2.0 as u32, ct2.1 as u32],
                verified,
                summary,
            })
        }
        RxArxCipher::ChaChaQuarterRound { rounds, rot } => {
            if !(1..=3).contains(&rounds) {
                return Err(format!(
                    "ChaCha quarter-round RX search supports 1..=3 rounds (got {rounds})"
                ));
            }
            if rot == 0 || rot >= 32 {
                return Err(format!(
                    "ChaCha RX rotation must be in 1..32 (got {rot})"
                ));
            }

            // Each ChaCha quarter-round executes 4 modular additions on 32-bit words;
            // XORs and fixed word rotations commute identically with `<<< rot`!
            let base_rot_prob = da_rot_prob(rot, 32);
            let single_qr_prob = rx_add_prob(0, 0, 0, rot, 32).powi(4);
            let predicted_rx_prob = single_qr_prob.powi(rounds as i32);
            let predicted_weight = -predicted_rx_prob.log2();

            let run_qr = |mut q: [u32; 4]| -> [u32; 4] {
                let mut st = [0u32; 16];
                st[0] = q[0];
                st[1] = q[1];
                st[2] = q[2];
                st[3] = q[3];
                for _ in 0..rounds {
                    chacha_quarter_round(&mut st, 0, 1, 2, 3);
                }
                q = [st[0], st[1], st[2], st[3]];
                q
            };

            let empirical_trials = if rounds == 1 { 4096 } else { 16384 };
            let mut empirical_hits = 0usize;
            let mut witness: Option<([u32; 4], [u32; 4], [u32; 4], [u32; 4])> = None;
            let mut rng = 0xC4AC_4A00_1357_9BDF_u64 ^ ((rounds as u64) << 8) ^ (rot as u64);

            for _ in 0..empirical_trials {
                let mut in1 = [0u32; 4];
                for w in &mut in1 {
                    rng = splitmix64_next(rng);
                    *w = (rng >> 32) as u32;
                }
                let in2 = [
                    in1[0].rotate_left(rot),
                    in1[1].rotate_left(rot),
                    in1[2].rotate_left(rot),
                    in1[3].rotate_left(rot),
                ];
                let out1 = run_qr(in1);
                let out2 = run_qr(in2);
                let rx_holds = (0..4).all(|i| (out1[i].rotate_left(rot) ^ out2[i]) == 0);
                if rx_holds {
                    empirical_hits += 1;
                    if witness.is_none() {
                        witness = Some((in1, in2, out1, out2));
                    }
                }
            }

            let (in1, in2, out1, out2) = witness.ok_or_else(|| {
                format!("failed to find concrete ChaCha {rounds}-round QR RX witness")
            })?;
            let re1 = run_qr(in1);
            let re2 = run_qr(in2);
            let verified = (0..4).all(|i| in2[i] == in1[i].rotate_left(rot))
                && re1 == out1
                && re2 == out2
                && (0..4).all(|i| (re1[i].rotate_left(rot) ^ re2[i]) == 0);

            let empirical_prob = (empirical_hits as f64) / (empirical_trials as f64);
            let se = ((predicted_rx_prob * (1.0 - predicted_rx_prob)) / (empirical_trials as f64))
                .max(1e-18)
                .sqrt();
            let z_score = (empirical_prob - predicted_rx_prob).abs() / se;
            let indep_note = if z_score > 5.0 {
                let ratio = if empirical_prob > 0.0 {
                    predicted_rx_prob / empirical_prob
                } else {
                    f64::INFINITY
                };
                format!(" [NOTE: independence-product deviates {ratio:.2}x / {z_score:.1} sigma from empirical]")
            } else {
                String::new()
            };
            let round_rx_diffs = vec![vec![0, 0, 0, 0]; rounds + 1];
            let summary = format!(
                "ChaCha {rounds}-round Quarter-Round RX (rot={rot}): da_rot_prob={base_rot_prob:.5}, \
                 predicted_prob={predicted_rx_prob:.6} (w={predicted_weight:.2}), \
                 empirical={empirical_hits}/{empirical_trials} ({empirical_prob:.6}), verified={verified}{indep_note}"
            );

            Ok(RotationalXorReport {
                cipher: "ChaCha Quarter-Round (RFC 8439)".to_string(),
                rounds,
                rotation: rot,
                word_bits: 32,
                single_add_rot_prob: base_rot_prob,
                round_rx_diffs,
                predicted_rx_prob,
                predicted_weight,
                empirical_trials,
                empirical_hits,
                empirical_prob,
                witness_in1: in1.to_vec(),
                witness_in2: in2.to_vec(),
                witness_out1: out1.to_vec(),
                witness_out2: out2.to_vec(),
                verified,
                summary,
            })
        }
    }
}


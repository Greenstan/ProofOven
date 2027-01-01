use serde::{Deserialize, Serialize};

use super::ascon::splitmix64_next;

// ============================================================================
// 2. SPECK-32/64 Reduced-Round ARX Differential Trail Search (Lipmaa–Moriai)
// ============================================================================

/// Standard NSA SPECK-32/64 key schedule (`key = [k3, k2, k1, k0]`, where `k0 = key[3]`).
pub fn speck32_64_expand_key(key: [u16; 4], rounds: usize) -> Vec<u16> {
    if rounds == 0 {
        return Vec::new();
    }
    let mut k = key[3];
    let mut l = [key[2], key[1], key[0]];
    let mut rks = Vec::with_capacity(rounds);
    rks.push(k);
    for i in 0..(rounds - 1) {
        let li = l[i % 3];
        let next_l = (k.wrapping_add(li.rotate_right(7))) ^ (i as u16);
        k = k.rotate_left(2) ^ next_l;
        l[i % 3] = next_l;
        rks.push(k);
    }
    rks
}

/// Single standard SPECK-32/64 round (`alpha = 7`, `beta = 2`).
#[inline]
pub fn speck32_round(x: u16, y: u16, round_key: u16) -> (u16, u16) {
    let x1 = x.rotate_right(7).wrapping_add(y) ^ round_key;
    let y1 = y.rotate_left(2) ^ x1;
    (x1, y1)
}

/// Encrypt a 32-bit block `(x, y)` through `round_keys.len()` rounds of SPECK-32/64.
pub fn speck32_64_encrypt(pt: (u16, u16), round_keys: &[u16]) -> (u16, u16) {
    let (mut x, mut y) = pt;
    for &rk in round_keys {
        (x, y) = speck32_round(x, y, rk);
    }
    (x, y)
}

/// Exact Lipmaa–Moriai (FSE 2001) modular-addition XOR differential weight on 16-bit words.
///
/// Returns `Some(w)` when `xdp^+(alpha, beta -> gamma) = 2^-w > 0`, or `None` when
/// the differential transition `(alpha, beta) -> gamma` across `x + y mod 2^16` is impossible.
#[inline]
pub fn xdp_add_weight_u16(alpha: u16, beta: u16, gamma: u16) -> Option<u32> {
    let eq_prev = !((alpha ^ beta) | (alpha ^ gamma));
    let constrained = (eq_prev << 1) | 1;
    let expected = alpha << 1;
    if (constrained & ((alpha ^ beta ^ gamma) ^ expected)) != 0 {
        return None;
    }
    let weight = ((!eq_prev) & 0x7FFF).count_ones();
    Some(weight)
}

/// Enumerate all 16-bit output differences `gamma` reachable from `(alpha, beta)`
/// through modular addition with Lipmaa–Moriai weight `<= max_weight`.
fn xdp_add_candidates_u16(alpha: u16, beta: u16, max_weight: u32) -> Vec<(u16, u32)> {
    // Quick lower bound: every bit position i in 0..15 where alpha_i != beta_i must pay >= 1.
    let forced_min = ((alpha ^ beta) & 0x7FFF).count_ones();
    if forced_min > max_weight {
        return Vec::new();
    }

    let mut out = Vec::new();

    fn dfs(
        bit: u32,
        dc: u16,
        alpha: u16,
        beta: u16,
        gamma: u16,
        weight: u32,
        max_weight: u32,
        out: &mut Vec<(u16, u32)>,
    ) {
        let ai = (alpha >> bit) & 1;
        let bi = (beta >> bit) & 1;
        let gi = ai ^ bi ^ dc;
        let next_gamma = gamma | (gi << bit);
        if bit == 15 {
            out.push((next_gamma, weight));
            return;
        }
        if ai == bi && bi == gi {
            // Deterministic carry-out difference = ai, zero weight cost.
            dfs(bit + 1, ai, alpha, beta, next_gamma, weight, max_weight, out);
        } else {
            // Non-equal triple: carry-out diff is 0 or 1 with probability 1/2 each (+1 weight).
            let next_w = weight + 1;
            if next_w <= max_weight {
                dfs(bit + 1, 0, alpha, beta, next_gamma, next_w, max_weight, out);
                dfs(bit + 1, 1, alpha, beta, next_gamma, next_w, max_weight, out);
            }
        }
    }

    dfs(0, 0, alpha, beta, 0, 0, max_weight, &mut out);
    out
}

/// Verified reduced-round SPECK-32/64 differential trail with concrete plaintext witness pair.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct SpeckDifferentialTrail {
    pub cipher: String,
    pub rounds: usize,
    /// Sequence of `rounds + 1` state XOR differences `(dx, dy)` from input to output.
    pub round_diffs: Vec<(u16, u16)>,
    /// Per-round Lipmaa–Moriai modular-addition differential weights (`-log2 xdp^+`).
    pub round_weights: Vec<u32>,
    /// Total trail weight (`sum(round_weights)`, probability = `2^-total_weight`).
    pub total_weight: u32,
    pub claimed_prob: f64,
    pub key: [u16; 4],
    pub witness_pt1: (u16, u16),
    pub witness_pt2: (u16, u16),
    pub witness_ct1: (u16, u16),
    pub witness_ct2: (u16, u16),
    pub empirical_hits: usize,
    pub empirical_trials: usize,
    pub verified: bool,
    pub summary: String,
}

/// Generate all non-zero `(a, b)` pairs that admit a Lipmaa–Moriai modular-addition
/// transition of weight `<= 1` (exact exhaustive set: 3 weight-0 pairs + <= 360 weight-1 pairs).
fn speck_low_weight_pivots(max_pivot_weight: u32) -> Vec<(u16, u16)> {
    let mut pivots = Vec::new();
    // All weight-0 non-zero pairs: only MSB (bit 15) can be non-zero.
    pivots.push((0x8000, 0x0000));
    pivots.push((0x0000, 0x8000));
    pivots.push((0x8000, 0x8000));

    if max_pivot_weight >= 1 {
        // Weight-1 pairs: lowest non-zero bit k in 0..15 pays cost 1; all bits j in (k+1)..15
        // are either all 0 or all 1 (matching carry_out in {0, 1}), and bit 15 is arbitrary.
        for k in 0..15u32 {
            let low_bit = 1u16 << k;
            let upper_mask = if k + 1 < 15 {
                ((1u16 << 15) - 1) ^ ((1u16 << (k + 1)) - 1)
            } else {
                0
            };
            for &(ak, bk) in &[(1u16, 0u16), (0u16, 1u16), (1u16, 1u16)] {
                for &upper_fill in &[0u16, upper_mask] {
                    for msb_a in [0u16, 0x8000] {
                        for msb_b in [0u16, 0x8000] {
                            let a = (if ak != 0 { low_bit } else { 0 }) | upper_fill | msb_a;
                            let b = (if bk != 0 { low_bit } else { 0 }) | upper_fill | msb_b;
                            if a != 0 || b != 0 {
                                pivots.push((a, b));
                            }
                        }
                    }
                }
            }
        }
    }
    pivots.sort_unstable();
    pivots.dedup();
    pivots
}

/// Search forward from round `r` to `total_rounds` within remaining weight budget.
fn speck_extend_forward(
    cur_diff: (u16, u16),
    rem_rounds: usize,
    rem_weight: u32,
    diffs_out: &mut Vec<(u16, u16)>,
    weights_out: &mut Vec<u32>,
) -> bool {
    if rem_rounds == 0 {
        return true;
    }
    let a = cur_diff.0.rotate_right(7);
    let b = cur_diff.1;
    let cands = xdp_add_candidates_u16(a, b, rem_weight);
    for (c, w) in cands {
        let next_diff = (c, cur_diff.1.rotate_left(2) ^ c);
        diffs_out.push(next_diff);
        weights_out.push(w);
        if speck_extend_forward(next_diff, rem_rounds - 1, rem_weight - w, diffs_out, weights_out) {
            return true;
        }
        diffs_out.pop();
        weights_out.pop();
    }
    false
}

/// Search backward from round `r` down to `0` within remaining weight budget.
fn speck_extend_backward(
    cur_diff: (u16, u16),
    rem_rounds: usize,
    rem_weight: u32,
    diffs_rev: &mut Vec<(u16, u16)>,
    weights_rev: &mut Vec<u32>,
) -> bool {
    if rem_rounds == 0 {
        return true;
    }
    // Inverse SPECK round difference:
    //   b = (dy1 ^ dx1) >>> 2, c = dx1, find `a` s.t. xdp^+(a, b -> c) = 2^-w, dx = a <<< 7.
    let b = (cur_diff.1 ^ cur_diff.0).rotate_right(2);
    let c = cur_diff.0;
    // Symmetry of Lipmaa–Moriai: xdp^+(a, b -> c) == xdp^+(b, c -> a).
    let cands = xdp_add_candidates_u16(b, c, rem_weight);
    for (a, w) in cands {
        let prev_diff = (a.rotate_left(7), b);
        diffs_rev.push(prev_diff);
        weights_rev.push(w);
        if speck_extend_backward(
            prev_diff,
            rem_rounds - 1,
            rem_weight - w,
            diffs_rev,
            weights_rev,
        ) {
            return true;
        }
        diffs_rev.pop();
        weights_rev.pop();
    }
    false
}

/// Find an optimal reduced-round SPECK-32/64 differential trail (`rounds` in `1..=4`)
/// via iterative-deepening Matsui branch-and-bound over exact Lipmaa–Moriai modular-addition
/// transitions, and verify it with a concrete plaintext witness pair `(pt1, pt2)`.
pub fn find_speck32_differential_trail(rounds: usize) -> Result<SpeckDifferentialTrail, String> {
    if !(1..=4).contains(&rounds) {
        return Err(format!(
            "SPECK-32/64 exact trail search supports 1..=4 rounds (got {rounds})"
        ));
    }

    // Iterative deepening on total weight w = 0, 1, 2, ..., 12.
    let pivots_w0 = speck_low_weight_pivots(0);
    let pivots_w1 = speck_low_weight_pivots(1);

    let mut best_trail: Option<(Vec<(u16, u16)>, Vec<u32>, u32)> = None;

    'outer: for target_weight in 0..=12u32 {
        let max_pivot_w = target_weight / (rounds as u32);
        let pivots = if max_pivot_w == 0 {
            &pivots_w0
        } else {
            &pivots_w1
        };

        for pivot_round in 0..rounds {
            let back_rounds = pivot_round;
            let fwd_rounds = rounds - 1 - pivot_round;
            for &(a, b) in pivots {
                let cands = xdp_add_candidates_u16(a, b, max_pivot_w.min(target_weight));
                for (c, w_piv) in cands {
                    let in_diff = (a.rotate_left(7), b);
                    let out_diff = (c, b.rotate_left(2) ^ c);
                    let rem_total = target_weight - w_piv;

                    for back_budget in 0..=rem_total {
                        let fwd_budget = rem_total - back_budget;
                        let mut back_diffs = vec![in_diff];
                        let mut back_weights = Vec::with_capacity(back_rounds);
                        if !speck_extend_backward(
                            in_diff,
                            back_rounds,
                            back_budget,
                            &mut back_diffs,
                            &mut back_weights,
                        ) {
                            continue;
                        }
                        let mut fwd_diffs = vec![out_diff];
                        let mut fwd_weights = Vec::with_capacity(fwd_rounds);
                        if !speck_extend_forward(
                            out_diff,
                            fwd_rounds,
                            fwd_budget,
                            &mut fwd_diffs,
                            &mut fwd_weights,
                        ) {
                            continue;
                        }

                        // Assemble full trail [d_0, d_1, ..., d_rounds] and verify every Lipmaa–Moriai step.
                        back_diffs.reverse();
                        back_weights.reverse();
                        let mut full_diffs = back_diffs;
                        full_diffs.extend(fwd_diffs);
                        let mut full_weights = back_weights;
                        full_weights.push(w_piv);
                        full_weights.extend(fwd_weights);

                        // Double-check every transition independently with `xdp_add_weight_u16`.
                        let mut verified_w = 0u32;
                        let mut ok = true;
                        for r in 0..rounds {
                            let (dx, dy) = full_diffs[r];
                            let (dx1, dy1) = full_diffs[r + 1];
                            if dy1 != (dy.rotate_left(2) ^ dx1) {
                                ok = false;
                                break;
                            }
                            match xdp_add_weight_u16(dx.rotate_right(7), dy, dx1) {
                                Some(w) => {
                                    full_weights[r] = w;
                                    verified_w += w;
                                }
                                None => {
                                    ok = false;
                                    break;
                                }
                            }
                        }
                        if ok && verified_w <= target_weight {
                            best_trail = Some((full_diffs, full_weights, verified_w));
                            break 'outer;
                        }
                    }
                }
            }
        }
    }

    let (round_diffs, round_weights, total_weight) = best_trail
        .ok_or_else(|| format!("no SPECK-32/64 {rounds}-round trail found within weight <= 12"))?;

    // Standard NSA SPECK-32/64 test key.
    let key: [u16; 4] = [0x1918, 0x1110, 0x0908, 0x0100];
    let rks = speck32_64_expand_key(key, rounds);
    let in_diff = round_diffs[0];
    let out_diff = round_diffs[rounds];

    // Search for a concrete witness plaintext pair `(pt1, pt2)` satisfying EVERY round difference,
    // and count empirical full-trail hits over 4096 deterministic samples.
    let empirical_trials = 4096usize;
    let mut empirical_hits = 0usize;
    let mut witness: Option<((u16, u16), (u16, u16), (u16, u16), (u16, u16))> = None;
    let mut rng_state: u64 = 0x9E37_79B9_7F4A_7C15 ^ (rounds as u64);

    for _ in 0..empirical_trials {
        rng_state = splitmix64_next(rng_state);
        let pt1 = ((rng_state & 0xFFFF) as u16, ((rng_state >> 16) & 0xFFFF) as u16);
        let pt2 = (pt1.0 ^ in_diff.0, pt1.1 ^ in_diff.1);

        let mut s1 = pt1;
        let mut s2 = pt2;
        let mut all_rounds_match = true;
        for (r, &rk) in rks.iter().enumerate() {
            s1 = speck32_round(s1.0, s1.1, rk);
            s2 = speck32_round(s2.0, s2.1, rk);
            if (s1.0 ^ s2.0, s1.1 ^ s2.1) != round_diffs[r + 1] {
                all_rounds_match = false;
                break;
            }
        }
        if all_rounds_match {
            empirical_hits += 1;
            if witness.is_none() {
                witness = Some((pt1, pt2, s1, s2));
            }
        }
    }

    let (witness_pt1, witness_pt2, witness_ct1, witness_ct2) = witness.ok_or_else(|| {
        format!("failed to find concrete witness pair for SPECK-32/64 {rounds}-round trail")
    })?;

    // Independently re-execute full encryption on the witness pair.
    let re_ct1 = speck32_64_encrypt(witness_pt1, &rks);
    let re_ct2 = speck32_64_encrypt(witness_pt2, &rks);
    let verified = (witness_pt1.0 ^ witness_pt2.0, witness_pt1.1 ^ witness_pt2.1) == in_diff
        && re_ct1 == witness_ct1
        && re_ct2 == witness_ct2
        && (re_ct1.0 ^ re_ct2.0, re_ct1.1 ^ re_ct2.1) == out_diff;

    let claimed_prob = 2.0_f64.powi(-(total_weight as i32));
    let summary = format!(
        "SPECK-32/64 {rounds}-round ARX differential trail: ({:#06x},{:#06x}) -> ({:#06x},{:#06x}), \
         weight={total_weight} (xdp^+ = 2^-{total_weight} = {claimed_prob:.5}), \
         empirical={empirical_hits}/{empirical_trials}, concrete_verified={verified}",
        in_diff.0, in_diff.1, out_diff.0, out_diff.1
    );

    Ok(SpeckDifferentialTrail {
        cipher: "SPECK-32/64".to_string(),
        rounds,
        round_diffs,
        round_weights,
        total_weight,
        claimed_prob,
        key,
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


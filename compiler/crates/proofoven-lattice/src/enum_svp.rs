use crate::lll::{
    babai_nearest_plane, dot_bigint_unit_vec, lll_reduce_with_transform_budget, log2_bigint,
    vec_norm_sq, ScaledGso,
};
use num_bigint::BigInt;
use num_traits::{Signed, Zero};

/// Compute `a / b` as an `f64` for positive `BigInt`s without overflowing `f64`.
fn bigint_ratio_f64(a: &BigInt, b: &BigInt) -> f64 {
    if !a.is_positive() {
        return 0.0;
    }
    if !b.is_positive() {
        return f64::INFINITY;
    }
    let log2_diff = log2_bigint(a) - log2_bigint(b);
    if log2_diff > 1020.0 {
        f64::INFINITY
    } else if log2_diff < -1070.0 {
        0.0
    } else {
        2.0f64.powf(log2_diff)
    }
}

/// Compute `log2(||b*_i||^2) - log2_ref` without overflowing or underflowing `f64`.
fn log2_norm_sq_over_ref(gso: &ScaledGso, i: usize, log2_ref: f64) -> f64 {
    if gso.is_zero[i] {
        return f64::NEG_INFINITY;
    }
    let log2_bi_sq = 2.0 * (gso.norm_mant[i].log2() + (gso.norm_exp[i] as f64));
    log2_bi_sq - log2_ref
}

/// Exact Shortest Vector Problem (SVP) solver via LLL pre-reduction followed by
/// full-lattice Schnorr-Euchner DFS enumeration with symmetry pruning and exact
/// `BigInt` norm verification on every candidate.
///
/// Uses log2-space relative GSO norms so high-entry / high-norm-ratio bases never
/// overflow/underflow `f64` or abort at the root DFS node. Sets `budget_hit = true`
/// whenever node budget or interval clamping truncates the search space.
///
/// Returns `(shortest_nonzero_vector, budget_hit)`.
pub fn svp_enum(basis: &[Vec<BigInt>], max_nodes: usize) -> (Option<Vec<BigInt>>, bool) {
    if basis.is_empty() {
        return (None, false);
    }
    let (b_all, _, lll_hit) = lll_reduce_with_transform_budget(basis, 0.99, 200_000);
    let b_red: Vec<Vec<BigInt>> = b_all
        .into_iter()
        .filter(|row| row.iter().any(|x| !x.is_zero()))
        .collect();
    let n = b_red.len();
    if n == 0 {
        return (None, lll_hit);
    }
    let d = b_red[0].len();

    // Seed with the shortest non-zero LLL basis vector
    let mut best_vec = b_red[0].clone();
    let mut best_norm_sq = vec_norm_sq(&best_vec);
    for row in b_red.iter().skip(1) {
        let nsq = vec_norm_sq(row);
        if !nsq.is_zero() && nsq < best_norm_sq {
            best_norm_sq = nsq;
            best_vec = row.clone();
        }
    }
    let ref_norm_sq = best_norm_sq.clone();
    let log2_ref = log2_bigint(&ref_norm_sq);

    if n == 1 || max_nodes == 0 {
        return (Some(best_vec), lll_hit || (max_nodes == 0 && n > 1));
    }

    let gso = ScaledGso::compute(&b_red);
    let mut mu = vec![vec![0.0f64; n]; n];
    let mut log2_rel_norm_sq = vec![f64::NEG_INFINITY; n];
    for i in 0..n {
        log2_rel_norm_sq[i] = log2_norm_sq_over_ref(&gso, i, log2_ref);
        for j in 0..i {
            mu[i][j] = gso.mu_f64(i, j);
        }
    }

    // Slight multiplicative slack avoids FP rounding pruning an exact shortest vector
    let mut bound = 1.0 + 1e-7;
    let mut nodes: usize = 0;
    let mut budget_hit = lll_hit;
    let mut coeffs = vec![0i64; n];

    #[allow(clippy::too_many_arguments)]
    fn dfs(
        level: isize,
        n: usize,
        d: usize,
        b_red: &[Vec<BigInt>],
        mu: &[Vec<f64>],
        log2_rel_norm_sq: &[f64],
        ref_norm_sq: &BigInt,
        partial_norm: f64,
        nonzero_seen: bool,
        coeffs: &mut [i64],
        bound: &mut f64,
        best_norm_sq: &mut BigInt,
        best_vec: &mut Vec<BigInt>,
        nodes: &mut usize,
        max_nodes: usize,
        budget_hit: &mut bool,
    ) {
        if *nodes >= max_nodes {
            *budget_hit = true;
            return;
        }
        *nodes += 1;

        if level < 0 {
            if nonzero_seen {
                let mut cand = vec![BigInt::zero(); d];
                for (i, &c) in coeffs.iter().enumerate() {
                    if c != 0 {
                        let cb = BigInt::from(c);
                        for l in 0..d {
                            cand[l] += &cb * &b_red[i][l];
                        }
                    }
                }
                let nsq = vec_norm_sq(&cand);
                if !nsq.is_zero() && nsq < *best_norm_sq {
                    *best_norm_sq = nsq;
                    *best_vec = cand;
                    *bound = bigint_ratio_f64(best_norm_sq, ref_norm_sq) * (1.0 + 1e-7);
                }
            }
            return;
        }

        let idx = level as usize;
        let log2_bnorm = log2_rel_norm_sq[idx];
        if !log2_bnorm.is_finite() {
            *budget_hit = true;
            coeffs[idx] = 0;
            dfs(
                level - 1,
                n,
                d,
                b_red,
                mu,
                log2_rel_norm_sq,
                ref_norm_sq,
                partial_norm,
                nonzero_seen,
                coeffs,
                bound,
                best_norm_sq,
                best_vec,
                nodes,
                max_nodes,
                budget_hit,
            );
            return;
        }

        let mut center = 0.0f64;
        for t in (idx + 1)..n {
            if coeffs[t] != 0 {
                center -= (coeffs[t] as f64) * mu[t][idx];
            }
        }
        if !center.is_finite() {
            *budget_hit = true;
            return;
        }
        let remain = *bound - partial_norm;
        if remain < 0.0 {
            return;
        }

        let log2_radius = if remain == 0.0 {
            f64::NEG_INFINITY
        } else {
            0.5 * (remain.log2() - log2_bnorm)
        };
        let radius = if log2_radius > 1000.0 {
            f64::INFINITY
        } else if log2_radius < -1070.0 {
            0.0
        } else {
            2.0f64.powf(log2_radius)
        };
        let mut lo_f = (center - radius).ceil();
        let hi_f = (center + radius).floor();
        if !nonzero_seen {
            // Symmetry pruning: highest-index non-zero coefficient > 0
            lo_f = lo_f.max(0.0);
        }
        if lo_f > hi_f {
            return;
        }

        if !lo_f.is_finite() || !hi_f.is_finite() || lo_f < -1e12 || hi_f > 1e12 {
            *budget_hit = true;
        }
        let lo = lo_f.clamp(-1e12, 1e12) as i64;
        let hi = hi_f.clamp(-1e12, 1e12) as i64;
        let c0 = center.round().clamp(lo as f64, hi as f64) as i64;
        let first_dir: i128 = if center >= (c0 as f64) { 1 } else { -1 };
        let max_d = ((hi as i128) - (c0 as i128)).max((c0 as i128) - (lo as i128));

        for step in 0..=(2 * max_d) {
            if *nodes >= max_nodes {
                *budget_hit = true;
                break;
            }
            let cand_i128 = if step == 0 {
                c0 as i128
            } else {
                let d_step = (step + 1) / 2;
                if step % 2 == 1 {
                    (c0 as i128) + first_dir * d_step
                } else {
                    (c0 as i128) - first_dir * d_step
                }
            };
            if cand_i128 < (lo as i128) || cand_i128 > (hi as i128) {
                continue;
            }
            let cand = cand_i128 as i64;
            let diff = (cand as f64) - center;
            let new_norm = if diff == 0.0 {
                partial_norm
            } else {
                let log2_contrib = 2.0 * diff.abs().log2() + log2_bnorm;
                if log2_contrib > 2.0 {
                    break;
                }
                partial_norm + 2.0f64.powf(log2_contrib)
            };
            if new_norm > *bound {
                break;
            }
            coeffs[idx] = cand;
            dfs(
                level - 1,
                n,
                d,
                b_red,
                mu,
                log2_rel_norm_sq,
                ref_norm_sq,
                new_norm,
                nonzero_seen || cand != 0,
                coeffs,
                bound,
                best_norm_sq,
                best_vec,
                nodes,
                max_nodes,
                budget_hit,
            );
        }
        coeffs[idx] = 0;
    }

    dfs(
        (n as isize) - 1,
        n,
        d,
        &b_red,
        &mu,
        &log2_rel_norm_sq,
        &ref_norm_sq,
        0.0,
        false,
        &mut coeffs,
        &mut bound,
        &mut best_norm_sq,
        &mut best_vec,
        &mut nodes,
        max_nodes,
        &mut budget_hit,
    );

    (Some(best_vec), budget_hit)
}

/// Exact Closest Vector Problem (CVP) solver via LLL + Babai nearest plane initial
/// upper bound followed by Schnorr-Euchner / Fincke-Pohst enumeration around the
/// shifted residual target with exact `BigInt` distance verification.
///
/// Normalizes relative GSO norms in log2 space against the *in-span* projected
/// residual (independent of any orthogonal target component) so huge out-of-span
/// or huge-norm bases never overflow/underflow `f64` or abort silently. Sets
/// `budget_hit = true` whenever node budget or interval clamping truncates search.
///
/// Returns `(closest_lattice_vector, budget_hit)`.
pub fn cvp_enum(
    basis: &[Vec<BigInt>],
    target: &[BigInt],
    max_nodes: usize,
) -> (Option<Vec<BigInt>>, bool) {
    if basis.is_empty() || target.is_empty() {
        return (None, false);
    }
    let d = target.len();
    if basis.iter().any(|row| row.len() != d) {
        return (None, false);
    }

    let (b_all, _, lll_hit) = lll_reduce_with_transform_budget(basis, 0.99, 200_000);
    let b_red: Vec<Vec<BigInt>> = b_all
        .into_iter()
        .filter(|row| row.iter().any(|x| !x.is_zero()))
        .collect();
    let n = b_red.len();
    if n == 0 {
        return (Some(vec![BigInt::zero(); d]), lll_hit);
    }

    // Seed with Babai's nearest plane
    let babai_vec = babai_nearest_plane(&b_red, target);
    let r_target: Vec<BigInt> = target
        .iter()
        .zip(&babai_vec)
        .map(|(t, b)| t - b)
        .collect();
    let mut best_dist_sq = vec_norm_sq(&r_target);
    let mut best_vec = babai_vec.clone();
    if best_dist_sq.is_zero() {
        return (Some(best_vec), lll_hit);
    }
    if max_nodes == 0 {
        return (Some(best_vec), true);
    }

    let gso = ScaledGso::compute(&b_red);

    // Project r_target = target - babai_vec onto GSO basis without letting orthogonal
    // components wash out in-span coordinates, storing log2(||b*_i||^2) and y[i].
    let mut y = vec![0.0f64; n];
    let mut mu = vec![vec![0.0f64; n]; n];
    let mut log2_norm_sq = vec![f64::NEG_INFINITY; n];
    let mut max_term = f64::NEG_INFINITY;
    let mut terms = vec![f64::NEG_INFINITY; n];
    let mut budget_hit = lll_hit;

    for i in 0..n {
        for j in 0..i {
            mu[i][j] = gso.mu_f64(i, j);
        }
        if !gso.is_zero[i] {
            let l2n = 2.0 * (gso.norm_mant[i].log2() + (gso.norm_exp[i] as f64));
            log2_norm_sq[i] = l2n;
            let (dm, de) = dot_bigint_unit_vec(&r_target, &gso.unit_b_star[i]);
            if dm != 0.0 {
                let raw = dm / gso.norm_mant[i];
                let y_log2 = raw.abs().log2() + ((de - gso.norm_exp[i]) as f64);
                let term = 2.0 * y_log2 + l2n;
                if y_log2 > 1020.0 {
                    // Unreduced projection exceeds f64 range; mark incomplete so caller knows
                    budget_hit = true;
                    y[i] = if raw < 0.0 { f64::NEG_INFINITY } else { f64::INFINITY };
                } else {
                    y[i] = crate::lll::scale_f64_pow2(raw, de - gso.norm_exp[i]);
                }
                terms[i] = term;
                if term > max_term {
                    max_term = term;
                }
            }
        }
    }

    if !max_term.is_finite() {
        // Residual is purely orthogonal to span(B): Babai vector is already globally closest
        return (Some(best_vec), budget_hit);
    }
    // In-span squared residual norm computed by log-sum-exp (zero cancellation with r_ortho)
    let sum_exp: f64 = terms
        .iter()
        .filter(|t| t.is_finite())
        .map(|t| 2.0f64.powf(t - max_term))
        .sum();
    let log2_ref_proj = max_term + sum_exp.log2();
    let log2_rel_norm_sq: Vec<f64> = log2_norm_sq
        .iter()
        .map(|&l2n| if l2n.is_finite() { l2n - log2_ref_proj } else { f64::NEG_INFINITY })
        .collect();

    let mut bound = 1.0 + 1e-7;
    let mut nodes: usize = 0;
    let mut coeffs = vec![0i64; n];

    #[allow(clippy::too_many_arguments)]
    fn dfs(
        level: isize,
        n: usize,
        d: usize,
        b_red: &[Vec<BigInt>],
        babai_vec: &[BigInt],
        target: &[BigInt],
        mu: &[Vec<f64>],
        y: &[f64],
        log2_rel_norm_sq: &[f64],
        partial_norm: f64,
        coeffs: &mut [i64],
        bound: &mut f64,
        best_dist_sq: &mut BigInt,
        best_vec: &mut Vec<BigInt>,
        nodes: &mut usize,
        max_nodes: usize,
        budget_hit: &mut bool,
    ) {
        if *nodes >= max_nodes {
            *budget_hit = true;
            return;
        }
        *nodes += 1;

        if level < 0 {
            let mut cand = babai_vec.to_vec();
            for (i, &c) in coeffs.iter().enumerate() {
                if c != 0 {
                    let cb = BigInt::from(c);
                    for l in 0..d {
                        cand[l] += &cb * &b_red[i][l];
                    }
                }
            }
            let diff: Vec<BigInt> = cand.iter().zip(target).map(|(c, t)| c - t).collect();
            let dsq = vec_norm_sq(&diff);
            if dsq < *best_dist_sq {
                *best_dist_sq = dsq;
                *best_vec = cand;
                // Tighten bound using the candidate's in-span squared norm (already == partial_norm)
                *bound = (partial_norm * (1.0 + 1e-7)).min(*bound);
            }
            return;
        }

        let idx = level as usize;
        let log2_bnorm = log2_rel_norm_sq[idx];
        if !log2_bnorm.is_finite() {
            *budget_hit = true;
            coeffs[idx] = 0;
            dfs(
                level - 1,
                n,
                d,
                b_red,
                babai_vec,
                target,
                mu,
                y,
                log2_rel_norm_sq,
                partial_norm,
                coeffs,
                bound,
                best_dist_sq,
                best_vec,
                nodes,
                max_nodes,
                budget_hit,
            );
            return;
        }

        let mut center = y[idx];
        for t in (idx + 1)..n {
            if coeffs[t] != 0 {
                center -= (coeffs[t] as f64) * mu[t][idx];
            }
        }
        if !center.is_finite() {
            *budget_hit = true;
            return;
        }
        let remain = *bound - partial_norm;
        if remain < 0.0 {
            return;
        }

        let log2_radius = if remain == 0.0 {
            f64::NEG_INFINITY
        } else {
            0.5 * (remain.log2() - log2_bnorm)
        };
        let radius = if log2_radius > 1000.0 {
            f64::INFINITY
        } else if log2_radius < -1070.0 {
            0.0
        } else {
            2.0f64.powf(log2_radius)
        };
        let lo_f = (center - radius).ceil();
        let hi_f = (center + radius).floor();
        if lo_f > hi_f {
            return;
        }

        if !lo_f.is_finite() || !hi_f.is_finite() || lo_f < -1e12 || hi_f > 1e12 {
            *budget_hit = true;
        }
        let lo = lo_f.clamp(-1e12, 1e12) as i64;
        let hi = hi_f.clamp(-1e12, 1e12) as i64;
        let c0 = center.round().clamp(lo as f64, hi as f64) as i64;
        let first_dir: i128 = if center >= (c0 as f64) { 1 } else { -1 };
        let max_d = ((hi as i128) - (c0 as i128)).max((c0 as i128) - (lo as i128));

        for step in 0..=(2 * max_d) {
            if *nodes >= max_nodes {
                *budget_hit = true;
                break;
            }
            let cand_i128 = if step == 0 {
                c0 as i128
            } else {
                let d_step = (step + 1) / 2;
                if step % 2 == 1 {
                    (c0 as i128) + first_dir * d_step
                } else {
                    (c0 as i128) - first_dir * d_step
                }
            };
            if cand_i128 < (lo as i128) || cand_i128 > (hi as i128) {
                continue;
            }
            let cand = cand_i128 as i64;
            let diff = (cand as f64) - center;
            let new_norm = if diff == 0.0 {
                partial_norm
            } else {
                let log2_contrib = 2.0 * diff.abs().log2() + log2_bnorm;
                if log2_contrib > 2.0 {
                    break;
                }
                partial_norm + 2.0f64.powf(log2_contrib)
            };
            if new_norm > *bound {
                break;
            }
            coeffs[idx] = cand;
            dfs(
                level - 1,
                n,
                d,
                b_red,
                babai_vec,
                target,
                mu,
                y,
                log2_rel_norm_sq,
                new_norm,
                coeffs,
                bound,
                best_dist_sq,
                best_vec,
                nodes,
                max_nodes,
                budget_hit,
            );
        }
        coeffs[idx] = 0;
    }

    dfs(
        (n as isize) - 1,
        n,
        d,
        &b_red,
        &babai_vec,
        target,
        &mu,
        &y,
        &log2_rel_norm_sq,
        0.0,
        &mut coeffs,
        &mut bound,
        &mut best_dist_sq,
        &mut best_vec,
        &mut nodes,
        max_nodes,
        &mut budget_hit,
    );

    (Some(best_vec), budget_hit)
}

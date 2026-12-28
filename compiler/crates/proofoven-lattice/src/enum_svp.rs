use crate::lll::{
    babai_nearest_plane, lll_reduce_with_transform_budget, log2_bigint, scale_f64_pow2,
    vec_norm_sq, vec_to_scaled_f64, ScaledGso,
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
    2.0f64.powf(log2_diff)
}

/// Compute `||b*_i||^2 / ref_norm_sq` as `f64` without overflow.
fn norm_sq_over_bigint(gso: &ScaledGso, i: usize, ref_norm_sq: &BigInt) -> f64 {
    if gso.is_zero[i] {
        return 0.0;
    }
    let log2_bi_sq = 2.0 * (gso.norm_mant[i].log2() + (gso.norm_exp[i] as f64));
    let log2_ref = log2_bigint(ref_norm_sq);
    2.0f64.powf(log2_bi_sq - log2_ref)
}

/// Exact Shortest Vector Problem (SVP) solver via LLL pre-reduction followed by
/// full-lattice Schnorr-Euchner DFS enumeration with symmetry pruning and exact
/// `BigInt` norm verification on every candidate.
///
/// Returns `(shortest_nonzero_vector, budget_hit)`.
pub fn svp_enum(basis: &[Vec<BigInt>], max_nodes: usize) -> (Option<Vec<BigInt>>, bool) {
    if basis.is_empty() {
        return (None, false);
    }
    let (b_all, _, _) = lll_reduce_with_transform_budget(basis, 0.99, 200_000);
    let b_red: Vec<Vec<BigInt>> = b_all
        .into_iter()
        .filter(|row| row.iter().any(|x| !x.is_zero()))
        .collect();
    let n = b_red.len();
    if n == 0 {
        return (None, false);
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

    if n == 1 || max_nodes == 0 {
        return (Some(best_vec), max_nodes == 0 && n > 1);
    }

    let gso = ScaledGso::compute(&b_red);
    let mut mu = vec![vec![0.0f64; n]; n];
    let mut rel_norm_sq = vec![0.0f64; n];
    for i in 0..n {
        rel_norm_sq[i] = norm_sq_over_bigint(&gso, i, &ref_norm_sq);
        for j in 0..i {
            mu[i][j] = gso.mu_f64(i, j);
        }
    }

    // Slight multiplicative slack avoids FP rounding pruning an exact shortest vector
    let mut bound = 1.0 + 1e-7;
    let mut nodes: usize = 0;
    let mut budget_hit = false;
    let mut coeffs = vec![0i64; n];

    #[allow(clippy::too_many_arguments)]
    fn dfs(
        level: isize,
        n: usize,
        d: usize,
        b_red: &[Vec<BigInt>],
        mu: &[Vec<f64>],
        rel_norm_sq: &[f64],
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
        let bnorm = rel_norm_sq[idx];
        if !bnorm.is_finite() || bnorm <= 1e-300 {
            return;
        }

        let mut center = 0.0f64;
        for t in (idx + 1)..n {
            if coeffs[t] != 0 {
                center -= (coeffs[t] as f64) * mu[t][idx];
            }
        }
        let remain = *bound - partial_norm;
        if remain < 0.0 {
            return;
        }

        let radius = (remain / bnorm).sqrt();
        let mut lo_f = (center - radius).ceil();
        let hi_f = (center + radius).floor();
        if !nonzero_seen {
            // Symmetry pruning: highest-index non-zero coefficient > 0
            lo_f = lo_f.max(0.0);
        }
        if lo_f > hi_f {
            return;
        }

        let lo = lo_f.clamp(-1e12, 1e12) as i64;
        let hi = hi_f.clamp(-1e12, 1e12) as i64;
        let c0 = center.round().clamp(lo as f64, hi as f64) as i64;
        let first_dir: i64 = if center >= (c0 as f64) { 1 } else { -1 };
        let max_d = (hi - c0).max(c0 - lo);

        for step in 0..=(2 * max_d) {
            if *nodes >= max_nodes {
                *budget_hit = true;
                break;
            }
            let cand = if step == 0 {
                c0
            } else {
                let d_step = (step + 1) / 2;
                if step % 2 == 1 {
                    c0 + first_dir * d_step
                } else {
                    c0 - first_dir * d_step
                }
            };
            if cand < lo || cand > hi {
                continue;
            }
            let diff = (cand as f64) - center;
            let new_norm = partial_norm + diff * diff * bnorm;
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
                rel_norm_sq,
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
        &rel_norm_sq,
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

    let (b_all, _, _) = lll_reduce_with_transform_budget(basis, 0.99, 200_000);
    let b_red: Vec<Vec<BigInt>> = b_all
        .into_iter()
        .filter(|row| row.iter().any(|x| !x.is_zero()))
        .collect();
    let n = b_red.len();
    if n == 0 {
        return (Some(vec![BigInt::zero(); d]), false);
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
        return (Some(best_vec), false);
    }
    if max_nodes == 0 {
        return (Some(best_vec), true);
    }

    let ref_dist_sq = best_dist_sq.clone();
    let gso = ScaledGso::compute(&b_red);

    // Project r_target = target - babai_vec onto GSO basis:
    // y[i] = <r_target, b*_i> / ||b*_i||^2
    let (rf, r_exp) = vec_to_scaled_f64(&r_target);
    let mut y = vec![0.0f64; n];
    let mut mu = vec![vec![0.0f64; n]; n];
    let mut rel_norm_sq = vec![0.0f64; n];
    let mut proj_sq_sum = 0.0f64;

    for i in 0..n {
        rel_norm_sq[i] = norm_sq_over_bigint(&gso, i, &ref_dist_sq);
        for j in 0..i {
            mu[i][j] = gso.mu_f64(i, j);
        }
        if !gso.is_zero[i] {
            let dot: f64 = rf
                .iter()
                .zip(&gso.unit_b_star[i])
                .map(|(a, c)| a * c)
                .sum();
            y[i] = scale_f64_pow2(dot / gso.norm_mant[i], r_exp - gso.norm_exp[i]);
            proj_sq_sum += y[i] * y[i] * rel_norm_sq[i];
        }
    }

    // Orthogonal residual squared norm relative to ref_dist_sq (non-zero for rectangular m < d)
    let ortho_rel_sq = (1.0 - proj_sq_sum).max(0.0);

    let mut bound = 1.0 + 1e-7;
    let mut nodes: usize = 0;
    let mut budget_hit = false;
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
        rel_norm_sq: &[f64],
        ref_dist_sq: &BigInt,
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
                *bound = bigint_ratio_f64(best_dist_sq, ref_dist_sq) * (1.0 + 1e-7);
            }
            return;
        }

        let idx = level as usize;
        let bnorm = rel_norm_sq[idx];
        if !bnorm.is_finite() || bnorm <= 1e-300 {
            return;
        }

        let mut center = y[idx];
        for t in (idx + 1)..n {
            if coeffs[t] != 0 {
                center -= (coeffs[t] as f64) * mu[t][idx];
            }
        }
        let remain = *bound - partial_norm;
        if remain < 0.0 {
            return;
        }

        let radius = (remain / bnorm).sqrt();
        let lo_f = (center - radius).ceil();
        let hi_f = (center + radius).floor();
        if lo_f > hi_f {
            return;
        }

        let lo = lo_f.clamp(-1e12, 1e12) as i64;
        let hi = hi_f.clamp(-1e12, 1e12) as i64;
        let c0 = center.round().clamp(lo as f64, hi as f64) as i64;
        let first_dir: i64 = if center >= (c0 as f64) { 1 } else { -1 };
        let max_d = (hi - c0).max(c0 - lo);

        for step in 0..=(2 * max_d) {
            if *nodes >= max_nodes {
                *budget_hit = true;
                break;
            }
            let cand = if step == 0 {
                c0
            } else {
                let d_step = (step + 1) / 2;
                if step % 2 == 1 {
                    c0 + first_dir * d_step
                } else {
                    c0 - first_dir * d_step
                }
            };
            if cand < lo || cand > hi {
                continue;
            }
            let diff = (cand as f64) - center;
            let new_norm = partial_norm + diff * diff * bnorm;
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
                rel_norm_sq,
                ref_dist_sq,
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
        &rel_norm_sq,
        &ref_dist_sq,
        ortho_rel_sq,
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

use crate::lll::{lll_reduce_with_transform_budget, ScaledGso};
use crate::structure::mat_mul_bigint;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::Zero;

/// Default per-block enumeration node budget (lower on `wasm32` to keep UI responsive).
#[cfg(target_arch = "wasm32")]
pub const DEFAULT_BKZ_MAX_NODES: usize = 15_000;

/// Default per-block enumeration node budget on native targets.
#[cfg(not(target_arch = "wasm32"))]
pub const DEFAULT_BKZ_MAX_NODES: usize = 50_000;

/// Bounded Schnorr-Euchner enumeration over a projected block `[j..=k]` with
/// symmetry pruning (highest-index non-zero coefficient `> 0`).
/// Returns `(Option<coeffs>, budget_hit)`.
fn enumerate_block(
    gso: &ScaledGso,
    j: usize,
    k: usize,
    max_nodes: usize,
) -> (Option<Vec<i64>>, bool) {
    let m = k - j + 1;
    if m <= 1 || gso.is_zero[j] {
        return (None, false);
    }

    // Build local mu and log2 relative squared norms log2(||b*_{j+t}||^2 / ||b*_j||^2)
    // so extreme norm ratios never overflow or underflow f64 and abort DFS at the root.
    let mut mu_local = vec![vec![0.0f64; m]; m];
    let mut log2_rel_norm_sq = vec![f64::NEG_INFINITY; m];
    let log2_base = 2.0 * (gso.norm_mant[j].log2() + (gso.norm_exp[j] as f64));
    for t in 0..m {
        if !gso.is_zero[j + t] {
            let log2_t = 2.0 * (gso.norm_mant[j + t].log2() + (gso.norm_exp[j + t] as f64));
            log2_rel_norm_sq[t] = log2_t - log2_base;
        }
        for s in 0..t {
            mu_local[t][s] = gso.mu_f64(j + t, j + s);
        }
    }

    let mut best_norm = 0.999_999f64;
    let mut best_coeffs: Option<Vec<i64>> = None;
    let mut nodes: usize = 0;
    let mut budget_hit = false;
    let mut coeffs = vec![0i64; m];

    #[allow(clippy::too_many_arguments)]
    fn dfs(
        level: isize,
        m: usize,
        mu: &[Vec<f64>],
        log2_rel_norm_sq: &[f64],
        partial_norm: f64,
        nonzero_seen: bool,
        coeffs: &mut [i64],
        best_norm: &mut f64,
        best_coeffs: &mut Option<Vec<i64>>,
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
            if nonzero_seen && partial_norm < *best_norm {
                // Skip trivial ±e_0 (whose norm is 1.0, already >= best_norm, guard anyway)
                let is_trivial = coeffs[0].abs() == 1 && coeffs[1..].iter().all(|&c| c == 0);
                if !is_trivial {
                    *best_norm = partial_norm;
                    *best_coeffs = Some(coeffs.to_vec());
                }
            }
            return;
        }

        let idx = level as usize;
        let log2_bnorm = log2_rel_norm_sq[idx];
        if !log2_bnorm.is_finite() {
            // Zero/dependent projected row: try coeff 0 and continue (mark incomplete if > 0 could matter)
            *budget_hit = true;
            coeffs[idx] = 0;
            dfs(
                level - 1,
                m,
                mu,
                log2_rel_norm_sq,
                partial_norm,
                nonzero_seen,
                coeffs,
                best_norm,
                best_coeffs,
                nodes,
                max_nodes,
                budget_hit,
            );
            return;
        }

        let mut center = 0.0f64;
        for t in (idx + 1)..m {
            if coeffs[t] != 0 {
                center -= (coeffs[t] as f64) * mu[t][idx];
            }
        }
        if !center.is_finite() {
            *budget_hit = true;
            return;
        }
        let remain = *best_norm - partial_norm;
        if remain <= 0.0 {
            return;
        }

        let log2_radius = 0.5 * (remain.log2() - log2_bnorm);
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
            // Symmetry pruning: first non-zero coefficient must be > 0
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
                let d = (step + 1) / 2;
                if step % 2 == 1 {
                    (c0 as i128) + first_dir * d
                } else {
                    (c0 as i128) - first_dir * d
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
            if new_norm >= *best_norm {
                break;
            }
            coeffs[idx] = cand;
            dfs(
                level - 1,
                m,
                mu,
                log2_rel_norm_sq,
                new_norm,
                nonzero_seen || cand != 0,
                coeffs,
                best_norm,
                best_coeffs,
                nodes,
                max_nodes,
                budget_hit,
            );
        }
        coeffs[idx] = 0;
    }

    dfs(
        (m as isize) - 1,
        m,
        &mu_local,
        &log2_rel_norm_sq,
        0.0,
        false,
        &mut coeffs,
        &mut best_norm,
        &mut best_coeffs,
        &mut nodes,
        max_nodes,
        &mut budget_hit,
    );

    (best_coeffs, budget_hit)
}

/// Clean-room BKZ-`block_size` lattice reduction (honoring any `block_size >= 2`
/// and `max_tours` without silent clamping; block sizes `>= n` run full-lattice HKZ blocks)
/// returning `(B_red, U, budget_hit)` where `U` is an exact `m x m` unimodular matrix
/// satisfying `U * basis == B_red` and `|det(U)| == 1`.
///
/// Every enumerated vector is divided by the `gcd` of its coefficients so it is primitive
/// before insertion, and `U` is tracked through the augmented `(n+1) x d` LLL step so
/// unimodularity is preserved identically across every tour.
pub fn bkz_reduce_with_transform(
    basis: &[Vec<BigInt>],
    block_size: usize,
    max_tours: usize,
    max_nodes: usize,
) -> (Vec<Vec<BigInt>>, Vec<Vec<BigInt>>, bool) {
    let (mut b, mut u, mut budget_hit) = lll_reduce_with_transform_budget(basis, 0.99, 200_000);
    let n = b.len();
    if block_size < 2 {
        return (b, u, true);
    }
    let beta = block_size.min(n);
    if n <= 2 || beta <= 2 || max_tours == 0 {
        return (b, u, budget_hit);
    }
    let d = b[0].len();
    let tours = max_tours;
    let node_cap = max_nodes.max(1);

    let mut last_tour_improved = false;
    for _tour in 0..tours {
        let mut improved = false;
        for j in 0..(n - 1) {
            let k = (j + beta - 1).min(n - 1);
            let gso = ScaledGso::compute(&b);
            let (opt_coeffs, enum_hit) = enumerate_block(&gso, j, k, node_cap);
            if enum_hit {
                budget_hit = true;
            }

            if let Some(mut coeffs) = opt_coeffs {
                // Make enumerated combination primitive by dividing by gcd of coefficients
                let mut g = 0i64;
                for &c in &coeffs {
                    if c != 0 {
                        g = g.gcd(&c.abs());
                    }
                }
                if g > 1 {
                    for c in &mut coeffs {
                        *c /= g;
                    }
                }
                if coeffs[0].abs() == 1 && coeffs[1..].iter().all(|&c| c == 0) {
                    continue;
                }

                // Build v = sum_t coeffs[t] * b[j + t] and matching u_v = sum_t coeffs[t] * u[j + t]
                let mut v = vec![BigInt::zero(); d];
                let mut u_v = vec![BigInt::zero(); n];
                for (t, &c) in coeffs.iter().enumerate() {
                    if c != 0 {
                        let cb = BigInt::from(c);
                        for l in 0..d {
                            v[l] += &cb * &b[j + t][l];
                        }
                        for l in 0..n {
                            u_v[l] += &cb * &u[j + t][l];
                        }
                    }
                }
                if v.iter().all(|x| x.is_zero()) {
                    continue;
                }

                // Insert v at position j in both b_aug and u_aug, run LLL with transform,
                // then drop the single dependent zero row from both B and U.
                let mut b_aug = b.clone();
                let mut u_aug = u.clone();
                b_aug.insert(j, v);
                u_aug.insert(j, u_v);

                let (b_lll, u_lll, lll_hit) =
                    lll_reduce_with_transform_budget(&b_aug, 0.99, 200_000);
                if lll_hit {
                    budget_hit = true;
                }

                // Drop exactly one zero row (the newly introduced linear dependency)
                if let Some(zero_pos) = b_lll
                    .iter()
                    .position(|row| row.iter().all(|x| x.is_zero()))
                {
                    let u_comb = mat_mul_bigint(&u_lll, &u_aug);
                    let mut b_next = Vec::with_capacity(n);
                    let mut u_next = Vec::with_capacity(n);
                    for (idx, (brow, urow)) in b_lll.into_iter().zip(u_comb).enumerate() {
                        if idx != zero_pos {
                            b_next.push(brow);
                            u_next.push(urow);
                        }
                    }
                    if b_next.len() == n {
                        b = b_next;
                        u = u_next;
                        improved = true;
                    }
                }
            }
        }
        last_tour_improved = improved;
        if !improved {
            break;
        }
    }

    if last_tour_improved {
        budget_hit = true;
    }

    (b, u, budget_hit)
}

/// Clean-room BKZ-`block_size` lattice reduction with bounded enumeration and
/// LLL re-reduction after each insertion.
pub fn bkz_reduce(basis: &[Vec<BigInt>], block_size: usize, max_tours: usize) -> Vec<Vec<BigInt>> {
    bkz_reduce_with_transform(basis, block_size, max_tours, DEFAULT_BKZ_MAX_NODES).0
}

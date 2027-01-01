use super::gso::ScaledGso;
use super::scalar::{
    dot_bigint_unit_vec, frexp_pos, round_scaled_f64_to_bigint, scale_f64_pow2,
    sub_scaled_row, vec_norm_sq,
};
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};

/// Babai's nearest-plane algorithm: given an LLL/BKZ-reduced basis and a target
/// integer vector, returns a nearby lattice vector.
pub fn babai_nearest_plane(reduced_basis: &[Vec<BigInt>], target: &[BigInt]) -> Vec<BigInt> {
    let n = reduced_basis.len();
    let d = target.len();
    if n == 0 || d == 0 {
        return vec![BigInt::zero(); d];
    }

    let gso = ScaledGso::compute(reduced_basis);
    let mut w_int = target.to_vec();

    for i in (0..n).rev() {
        if gso.is_zero[i] {
            continue;
        }
        // Dynamically peel off integer multiples of b[i] until |<w, b*_i>| / ||b*_i||^2 <= 0.5,
        // with no fixed 8-iteration / 424-bit cap. Track projection magnitude to avoid
        // midpoint (0.5) tie oscillation.
        let init_w_bits = w_int.iter().map(|x| x.bits()).max().unwrap_or(0) as i64;
        let max_iters = ((init_w_bits - gso.norm_exp[i]).max(0) as usize / 32).saturating_add(32);
        let mut prev_log2_proj = f64::INFINITY;
        for _ in 0..max_iters {
            if w_int.iter().all(|x| x.is_zero()) {
                break;
            }
            let (dot_m, dot_e) = dot_bigint_unit_vec(&w_int, &gso.unit_b_star[i]);
            if dot_m == 0.0 {
                break;
            }
            let cur_log2_proj = dot_m.abs().log2() + (dot_e as f64);
            if cur_log2_proj >= prev_log2_proj - 1e-12 && cur_log2_proj <= (gso.norm_exp[i] as f64) + 1.0 {
                break;
            }
            let q = round_scaled_f64_to_bigint(dot_m / gso.norm_mant[i], dot_e - gso.norm_exp[i]);
            if q.is_zero() {
                break;
            }
            let mut next_w = w_int.clone();
            sub_scaled_row(&mut next_w, &reduced_basis[i], &q);
            let (nd_m, nd_e) = dot_bigint_unit_vec(&next_w, &gso.unit_b_star[i]);
            let next_log2_proj = if nd_m == 0.0 {
                f64::NEG_INFINITY
            } else {
                nd_m.abs().log2() + (nd_e as f64)
            };
            if next_log2_proj >= cur_log2_proj {
                break;
            }
            w_int = next_w;
            prev_log2_proj = cur_log2_proj;
        }
    }

    target.iter().zip(&w_int).map(|(t, r)| t - r).collect()
}

/// Babai's nearest-plane CVP approximation (backwards-compatible alias for [`babai_nearest_plane`]).
pub fn babai_cvp(reduced_basis: &[Vec<BigInt>], target: &[BigInt]) -> Vec<BigInt> {
    babai_nearest_plane(reduced_basis, target)
}

/// Solve `A * x = rhs` exactly via fraction-free Bareiss Gauss-Jordan elimination.
/// Returns `Some((numerators, denom))` with `denom > 0` and `x_j = numerators[j] / denom`,
/// or `None` if `A` is singular.
fn solve_linear_exact_bareiss(a: &[Vec<BigInt>], rhs: &[BigInt]) -> Option<(Vec<BigInt>, BigInt)> {
    let m = a.len();
    if m == 0 || rhs.len() != m {
        return None;
    }
    let cols = m + 1;
    let mut aug = vec![vec![BigInt::zero(); cols]; m];
    for i in 0..m {
        if a[i].len() != m {
            return None;
        }
        for j in 0..m {
            aug[i][j] = a[i][j].clone();
        }
        aug[i][m] = rhs[i].clone();
    }

    let mut prev_pivot = BigInt::one();
    for k in 0..m {
        let p = (k..m).find(|&r| !aug[r][k].is_zero())?;
        if p != k {
            aug.swap(k, p);
        }
        let pivot = aug[k][k].clone();
        for i in 0..m {
            if i == k {
                continue;
            }
            let mik = aug[i][k].clone();
            for j in 0..cols {
                if j == k {
                    continue;
                }
                let num = &aug[i][j] * &pivot - &mik * &aug[k][j];
                aug[i][j] = num / &prev_pivot;
            }
            aug[i][k] = BigInt::zero();
        }
        prev_pivot = pivot;
    }

    if prev_pivot.is_zero() {
        return None;
    }
    let neg = prev_pivot.is_negative();
    let denom = if neg { -prev_pivot } else { prev_pivot };
    let nums = aug
        .into_iter()
        .map(|row| if neg { -row[m].clone() } else { row[m].clone() })
        .collect();
    Some((nums, denom))
}

fn round_div_nearest_bigint(num: &BigInt, den: &BigInt) -> BigInt {
    debug_assert!(den.is_positive());
    let half = den >> 1usize;
    if num.is_negative() {
        -((-num + &half) / den)
    } else {
        (num + &half) / den
    }
}

/// Babai's rounding-off algorithm: expresses `target` in the real span of `basis`
/// (least-squares projection when rectangular), rounds each coordinate independently
/// to the nearest integer, and returns the resulting lattice vector.
///
/// Uses exact fraction-free Bareiss elimination for full-row-rank bases (eliminating
/// floating-point catastrophic cancellation), with an iterative `ScaledGso` fallback
/// (checking exact residual norm) for rank-deficient generating sets.
pub fn babai_rounding(basis: &[Vec<BigInt>], target: &[BigInt]) -> Vec<BigInt> {
    let n = basis.len();
    let d = target.len();
    if n == 0 || d == 0 || basis.iter().any(|row| row.len() != d) {
        return vec![BigInt::zero(); d];
    }

    // Exact path: solve x * B = target (if square) or (B * B^T) * x = B * target^T (if rectangular).
    let exact_sol = if n == d {
        let mut bt = vec![vec![BigInt::zero(); n]; n];
        for i in 0..n {
            for j in 0..n {
                bt[j][i] = basis[i][j].clone();
            }
        }
        solve_linear_exact_bareiss(&bt, target)
    } else if n < d {
        let mut gram = vec![vec![BigInt::zero(); n]; n];
        let mut rhs = vec![BigInt::zero(); n];
        for i in 0..n {
            rhs[i] = basis[i].iter().zip(target).map(|(a, b)| a * b).sum();
            for j in i..n {
                let dot: BigInt = basis[i].iter().zip(&basis[j]).map(|(a, b)| a * b).sum();
                gram[i][j] = dot.clone();
                gram[j][i] = dot;
            }
        }
        solve_linear_exact_bareiss(&gram, &rhs)
    } else {
        None
    };

    if let Some((nums, denom)) = exact_sol {
        let mut result = vec![BigInt::zero(); d];
        for (j, num_j) in nums.iter().enumerate() {
            let zj = round_div_nearest_bigint(num_j, &denom);
            if !zj.is_zero() {
                for l in 0..d {
                    result[l] += &zj * &basis[j][l];
                }
            }
        }
        return result;
    }

    // Rank-deficient fallback: iterative ScaledGso rounding guarded by exact residual progress.
    let gso = ScaledGso::compute(basis);
    let mut residual = target.to_vec();
    let mut best_res_sq = vec_norm_sq(&residual);
    let mut total_z = vec![BigInt::zero(); n];
    let init_bits = target.iter().map(|x| x.bits()).max().unwrap_or(0) as usize;
    let max_iters = (init_bits / 24).saturating_add(32);

    for _iter in 0..max_iters {
        if residual.iter().all(|x| x.is_zero()) {
            break;
        }
        let mut max_coord_exp = i64::MIN;
        let mut y_mant = vec![0.0f64; n];
        let mut y_exp = vec![0i64; n];
        for i in 0..n {
            if gso.is_zero[i] {
                continue;
            }
            let (dm, de) = dot_bigint_unit_vec(&residual, &gso.unit_b_star[i]);
            if dm != 0.0 {
                let raw = dm / gso.norm_mant[i];
                let (m, qe) = frexp_pos(raw.abs());
                y_mant[i] = if raw < 0.0 { -m } else { m };
                y_exp[i] = de - gso.norm_exp[i] + qe;
                max_coord_exp = max_coord_exp.max(y_exp[i]);
            }
        }
        if max_coord_exp == i64::MIN {
            break;
        }

        let s = max_coord_exp.max(0);
        let mut x_scaled = vec![0.0f64; n];
        for j in (0..n).rev() {
            if gso.is_zero[j] {
                continue;
            }
            let mut val = scale_f64_pow2(y_mant[j], y_exp[j] - s);
            for i in (j + 1)..n {
                if x_scaled[i] != 0.0 && gso.mu_mant[i][j] != 0.0 {
                    val -= scale_f64_pow2(x_scaled[i] * gso.mu_mant[i][j], gso.mu_exp[i][j]);
                }
            }
            x_scaled[j] = val;
        }

        let mut next_res = residual.clone();
        let mut delta_z = vec![BigInt::zero(); n];
        let mut any_nonzero = false;
        for j in 0..n {
            let zj = round_scaled_f64_to_bigint(x_scaled[j], s);
            if !zj.is_zero() {
                any_nonzero = true;
                sub_scaled_row(&mut next_res, &basis[j], &zj);
                delta_z[j] = zj;
            }
        }
        if !any_nonzero {
            break;
        }
        let next_res_sq = vec_norm_sq(&next_res);
        if next_res_sq >= best_res_sq {
            break;
        }
        best_res_sq = next_res_sq;
        residual = next_res;
        for j in 0..n {
            total_z[j] += &delta_z[j];
        }
    }

    let mut result = vec![BigInt::zero(); d];
    for (j, zj) in total_z.iter().enumerate() {
        if !zj.is_zero() {
            for l in 0..d {
                result[l] += zj * &basis[j][l];
            }
        }
    }
    result
}

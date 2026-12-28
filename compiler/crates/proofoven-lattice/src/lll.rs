use num_bigint::BigInt;
use num_traits::{One, Signed, ToPrimitive, Zero};

/// Squared Euclidean norm of an integer vector.
pub fn vec_norm_sq(v: &[BigInt]) -> BigInt {
    v.iter().fold(BigInt::zero(), |acc, x| acc + x * x)
}

/// Multiply `val` by `2^exp_delta` without intermediate overflow or underflow.
pub(crate) fn scale_f64_pow2(val: f64, exp_delta: i64) -> f64 {
    if val == 0.0 || !val.is_finite() || exp_delta == 0 {
        return val;
    }
    let mut v = val;
    let mut e = exp_delta;
    let step_pos = f64::from_bits((512u64 + 1023) << 52); // 2^512
    let step_neg = f64::from_bits((1023u64 - 512) << 52); // 2^-512
    while e >= 512 {
        v *= step_pos;
        e -= 512;
        if !v.is_finite() {
            return v;
        }
    }
    while e <= -512 {
        v *= step_neg;
        e += 512;
        if v == 0.0 {
            return 0.0;
        }
    }
    if e != 0 {
        let factor = f64::from_bits(((e + 1023) as u64) << 52);
        v *= factor;
    }
    v
}

/// Decompose a positive finite `f64` into `(mant, exp)` with `mant in [1.0, 2.0)`
/// such that `val == mant * 2^exp`.
pub(crate) fn frexp_pos(val: f64) -> (f64, i64) {
    debug_assert!(val > 0.0 && val.is_finite());
    let bits = val.to_bits();
    let raw_exp = ((bits >> 52) & 0x7ff) as i64;
    let frac = bits & ((1u64 << 52) - 1);
    if raw_exp == 0 {
        // Subnormal: normalize by multiplying by 2^54
        let scaled = val * f64::from_bits((54u64 + 1023) << 52);
        let (m, e) = frexp_pos(scaled);
        (m, e - 54)
    } else {
        let mant = f64::from_bits((1023u64 << 52) | frac);
        (mant, raw_exp - 1023)
    }
}

/// Compute `log2(x)` for a positive `BigInt` without overflowing `f64`.
/// Returns `f64::NEG_INFINITY` if `x <= 0`.
pub(crate) fn log2_bigint(x: &BigInt) -> f64 {
    if !x.is_positive() {
        return f64::NEG_INFINITY;
    }
    let bits = x.bits();
    if bits <= 53 {
        x.to_f64().unwrap_or(0.0).log2()
    } else {
        let shift = bits - 53;
        let top = (x >> shift).to_u64().unwrap_or(1) as f64;
        top.log2() + (shift as f64)
    }
}

/// Convert a `BigInt` vector to `(scaled_f64, shift_exp)` where `row ≈ scaled_f64 * 2^shift_exp`
/// and `max_l |scaled_f64[l]| < 1.0`.
pub(crate) fn vec_to_scaled_f64(row: &[BigInt]) -> (Vec<f64>, i64) {
    let max_bits = row.iter().map(|x| x.bits()).max().unwrap_or(0);
    if max_bits == 0 {
        return (vec![0.0; row.len()], 0);
    }
    let shift = max_bits as i64;
    let out = row
        .iter()
        .map(|x| {
            if x.is_zero() {
                return 0.0;
            }
            let bx = x.bits() as i64;
            if shift - bx > 1000 {
                return 0.0;
            }
            let drop = (bx - 53).max(0) as u64;
            let abs_x = x.abs();
            let top = if drop == 0 {
                abs_x.to_u64().unwrap_or(0) as f64
            } else {
                (&abs_x >> drop).to_u64().unwrap_or(0) as f64
            };
            let scaled = scale_f64_pow2(top, (drop as i64) - shift);
            if x.is_negative() { -scaled } else { scaled }
        })
        .collect();
    (out, shift)
}

/// Round `mant * 2^exp` to the nearest `BigInt` (ties away from zero),
/// without overflowing `f64` even for huge exponents (e.g. `exp > 1024`).
pub(crate) fn round_scaled_f64_to_bigint(mant: f64, exp: i64) -> BigInt {
    if !mant.is_finite() || mant == 0.0 {
        return BigInt::zero();
    }
    let neg = mant < 0.0;
    let bits = mant.abs().to_bits();
    let raw_exp = ((bits >> 52) & 0x7ff) as i64;
    let raw_frac = bits & ((1u64 << 52) - 1);
    let (sig, e_m) = if raw_exp == 0 {
        (raw_frac, -1022 - 52)
    } else {
        (raw_frac | (1u64 << 52), raw_exp - 1023 - 52)
    };
    let total_exp = e_m + exp;
    let abs_res = if total_exp >= 0 {
        BigInt::from(sig) << (total_exp as usize)
    } else {
        let s = (-total_exp) as u64;
        if s > 53 {
            BigInt::zero()
        } else {
            let half = 1u64 << (s - 1);
            BigInt::from((sig + half) >> s)
        }
    };
    if neg { -abs_res } else { abs_res }
}

/// Per-row exponent-scaled Modified Gram-Schmidt orthogonalization.
///
/// Represents each orthogonal vector as `b_star[i] = unit_b_star[i] * (norm_mant[i] * 2^norm_exp[i])`
/// where `||unit_b_star[i]||_2 == 1.0` and `norm_mant[i] in [1.0, 2.0)`.
/// This eliminates `f64` overflow/underflow even on 2048-bit or wildly skewed bases.
#[derive(Debug, Clone)]
pub(crate) struct ScaledGso {
    pub(crate) n: usize,
    pub(crate) d: usize,
    pub(crate) mu_mant: Vec<Vec<f64>>,
    pub(crate) mu_exp: Vec<Vec<i64>>,
    pub(crate) unit_b_star: Vec<Vec<f64>>,
    pub(crate) norm_mant: Vec<f64>,
    pub(crate) norm_exp: Vec<i64>,
    pub(crate) is_zero: Vec<bool>,
}

impl ScaledGso {
    pub(crate) fn new(n: usize, d: usize) -> Self {
        Self {
            n,
            d,
            mu_mant: vec![vec![0.0; n]; n],
            mu_exp: vec![vec![0; n]; n],
            unit_b_star: vec![vec![0.0; d]; n],
            norm_mant: vec![0.0; n],
            norm_exp: vec![0; n],
            is_zero: vec![true; n],
        }
    }

    /// Compute full scaled GSO for `basis`.
    pub(crate) fn compute(basis: &[Vec<BigInt>]) -> Self {
        let n = basis.len();
        let d = basis.first().map_or(0, Vec::len);
        let mut gso = Self::new(n, d);
        for i in 0..n {
            gso.update_row(i, &basis[i]);
        }
        gso
    }

    /// Update row `i` assuming rows `0..i` are already up to date.
    pub(crate) fn update_row(&mut self, i: usize, row: &[BigInt]) {
        for j in 0..self.n {
            self.mu_mant[i][j] = 0.0;
            self.mu_exp[i][j] = 0;
        }
        if row.iter().all(|x| x.is_zero()) {
            self.is_zero[i] = true;
            self.norm_mant[i] = 0.0;
            self.norm_exp[i] = 0;
            self.unit_b_star[i].fill(0.0);
            return;
        }

        let (mut w, r_i) = vec_to_scaled_f64(row);
        let orig_norm = w.iter().map(|x| x * x).sum::<f64>().sqrt();
        let mut proj_acc = vec![0.0f64; i];

        // Two-pass Modified Gram-Schmidt for full machine-precision orthogonality
        for _ in 0..2 {
            for j in 0..i {
                if self.is_zero[j] {
                    continue;
                }
                let p: f64 = w
                    .iter()
                    .zip(&self.unit_b_star[j])
                    .map(|(a, c)| a * c)
                    .sum();
                proj_acc[j] += p;
                if p != 0.0 {
                    for l in 0..self.d {
                        w[l] -= p * self.unit_b_star[j][l];
                    }
                }
            }
        }

        for j in 0..i {
            if !self.is_zero[j] && proj_acc[j] != 0.0 {
                let raw_m = proj_acc[j] / self.norm_mant[j];
                let (m_abs, de) = frexp_pos(raw_m.abs());
                self.mu_mant[i][j] = if raw_m < 0.0 { -m_abs } else { m_abs };
                self.mu_exp[i][j] = r_i - self.norm_exp[j] + de;
            }
        }

        let wn = w.iter().map(|x| x * x).sum::<f64>().sqrt();
        if !wn.is_finite() || wn <= 1e-14 * orig_norm {
            self.is_zero[i] = true;
            self.norm_mant[i] = 0.0;
            self.norm_exp[i] = 0;
            self.unit_b_star[i].fill(0.0);
        } else {
            self.is_zero[i] = false;
            let inv_wn = 1.0 / wn;
            for l in 0..self.d {
                self.unit_b_star[i][l] = w[l] * inv_wn;
            }
            let (m, de) = frexp_pos(wn);
            self.norm_mant[i] = m;
            self.norm_exp[i] = r_i + de;
        }
    }

    /// Return `mu[i][j]` as an `f64`.
    #[inline]
    pub(crate) fn mu_f64(&self, i: usize, j: usize) -> f64 {
        scale_f64_pow2(self.mu_mant[i][j], self.mu_exp[i][j])
    }

    /// Return `||b_star[k]||^2 / ||b_star[j]||^2` as an `f64` (requires `!is_zero[j]`).
    #[inline]
    pub(crate) fn norm_sq_ratio(&self, k: usize, j: usize) -> f64 {
        if self.is_zero[k] {
            return 0.0;
        }
        let m_ratio = self.norm_mant[k] / self.norm_mant[j];
        let exp_diff = 2 * (self.norm_exp[k] - self.norm_exp[j]);
        scale_f64_pow2(m_ratio * m_ratio, exp_diff)
    }

    /// Check whether `|mu[i][j]| > tol`.
    #[inline]
    fn mu_abs_gt(&self, i: usize, j: usize, tol: f64) -> bool {
        let m = self.mu_mant[i][j].abs();
        if m == 0.0 {
            return false;
        }
        let e = self.mu_exp[i][j];
        if e > 20 {
            return true;
        }
        if e < -60 {
            return false;
        }
        scale_f64_pow2(m, e) > tol
    }
}

/// Update Gram-Schmidt orthogonalization for a single row `i` on scaled `f64` rows.
fn update_gso_row_f64(
    i: usize,
    bf: &[Vec<f64>],
    mu: &mut [Vec<f64>],
    b_star: &mut [Vec<f64>],
    norm_sq: &mut [f64],
) {
    let d = bf[i].len();
    b_star[i].clone_from(&bf[i]);
    for j in 0..i {
        let denom = norm_sq[j];
        let dot: f64 = bf[i].iter().zip(&b_star[j]).map(|(a, c)| a * c).sum();
        let mij = if denom > 1e-300 { dot / denom } else { 0.0 };
        mu[i][j] = mij;
        if mij != 0.0 {
            for l in 0..d {
                b_star[i][l] -= mij * b_star[j][l];
            }
        }
    }
    norm_sq[i] = b_star[i].iter().map(|x| x * x).sum();
}

/// Compute floating-point Gram-Schmidt orthogonalization `(mu, b_star_norm_sq, b_star)`
/// on scaled rows `bf`.
#[allow(dead_code)]
pub(crate) fn compute_gso(bf: &[Vec<f64>]) -> (Vec<Vec<f64>>, Vec<f64>, Vec<Vec<f64>>) {
    let n = bf.len();
    let d = bf.first().map_or(0, Vec::len);
    let mut mu = vec![vec![0.0f64; n]; n];
    let mut b_star = vec![vec![0.0f64; d]; n];
    let mut norm_sq = vec![0.0f64; n];

    for i in 0..n {
        update_gso_row_f64(i, bf, &mut mu, &mut b_star, &mut norm_sq);
    }
    (mu, norm_sq, b_star)
}

fn sub_scaled_row(target: &mut [BigInt], src: &[BigInt], q: &BigInt) {
    if q.is_zero() {
        return;
    }
    for (t, s) in target.iter_mut().zip(src.iter()) {
        *t -= q * s;
    }
}

/// Verify that `basis` satisfies both GSO size-reduction (`|mu[i][j]| <= 0.5 + 1e-6`)
/// and the Lovász condition (`||b*_k||^2 + 1e-9 >= (delta - mu[k][k-1]^2) * ||b*_{k-1}||^2`)
/// using overflow-safe exponent-scaled Gram-Schmidt orthogonalization.
pub fn verify_lovasz(basis: &[Vec<BigInt>], delta: f64) -> bool {
    let n = basis.len();
    if n <= 1 {
        return true;
    }
    let delta = delta.clamp(0.25, 0.999999);
    let gso = ScaledGso::compute(basis);

    // 1. Check size-reduction condition for all 0 <= j < i < n
    for i in 1..n {
        for j in 0..i {
            if gso.is_zero[j] {
                continue;
            }
            if gso.mu_abs_gt(i, j, 0.5 + 1e-6) {
                return false;
            }
            let mij = gso.mu_f64(i, j);
            if !mij.is_finite() || mij.abs() > 0.5 + 1e-6 {
                return false;
            }
        }
    }

    // 2. Check Lovász condition for all 1 <= k < n
    for k in 1..n {
        if gso.is_zero[k - 1] {
            continue;
        }
        let mu_k = gso.mu_f64(k, k - 1);
        if !mu_k.is_finite() {
            return false;
        }
        let rhs_factor = delta - mu_k * mu_k;
        if gso.is_zero[k] {
            if rhs_factor > 1e-9 {
                return false;
            }
            continue;
        }
        let ratio = gso.norm_sq_ratio(k, k - 1);
        if !ratio.is_finite() {
            // ratio == +inf means ||b*_k||^2 >> ||b*_{k-1}||^2, which trivially satisfies Lovász
            if ratio.is_nan() {
                return false;
            }
            continue;
        }
        if ratio + 1e-9 < rhs_factor {
            return false;
        }
    }

    true
}

/// Clean-room LLL lattice basis reduction returning `(B_red, U, budget_hit)` where
/// `U` is an exact `m x m` unimodular matrix (`U * basis == B_red`, `|det(U)| == 1`),
/// and `budget_hit` is `true` if `max_swaps` was reached before full convergence.
pub fn lll_reduce_with_transform_budget(
    basis: &[Vec<BigInt>],
    delta: f64,
    max_swaps: usize,
) -> (Vec<Vec<BigInt>>, Vec<Vec<BigInt>>, bool) {
    let mut b: Vec<Vec<BigInt>> = basis.to_vec();
    let n = b.len();
    let mut u: Vec<Vec<BigInt>> = (0..n)
        .map(|i| {
            let mut row = vec![BigInt::zero(); n];
            row[i] = BigInt::one();
            row
        })
        .collect();
    if n <= 1 {
        return (b, u, false);
    }

    let delta = delta.clamp(0.5, 0.999);
    let d = b.first().map_or(0, Vec::len);
    let mut gso = ScaledGso::new(n, d);
    let mut valid_gso_upto: usize = 0;
    let mut swaps: usize = 0;
    let mut k = 1usize;

    while k < n {
        while valid_gso_upto <= k {
            gso.update_row(valid_gso_upto, &b[valid_gso_upto]);
            valid_gso_upto += 1;
        }

        // Exact GSO size-reduction of row k against j = k-1 ..= 0.
        // Loop until all |mu[k][j]| <= 0.5 + 1e-9 (handles 2048-bit coefficients cleanly).
        for _pass in 0..64 {
            let mut modified = false;
            let mut need_immediate_gso = false;

            // Fast online f64 mu shadow when all mu[k][0..k] are moderate
            let all_moderate = (0..k).all(|j| gso.mu_exp[k][j] <= 40);
            if all_moderate {
                let mut mu_k: Vec<f64> = (0..k).map(|j| gso.mu_f64(k, j)).collect();
                for j in (0..k).rev() {
                    if gso.is_zero[j] {
                        continue;
                    }
                    if mu_k[j].abs() > 0.5 {
                        let q = round_scaled_f64_to_bigint(mu_k[j], 0);
                        if !q.is_zero() {
                            let row_bj = b[j].clone();
                            let row_uj = u[j].clone();
                            sub_scaled_row(&mut b[k], &row_bj, &q);
                            sub_scaled_row(&mut u[k], &row_uj, &q);
                            modified = true;
                            if let Some(qf) = q.to_f64() {
                                mu_k[j] -= qf;
                                for l in 0..j {
                                    let mjl = gso.mu_f64(j, l);
                                    if mjl.is_finite() {
                                        mu_k[l] -= qf * mjl;
                                    } else {
                                        need_immediate_gso = true;
                                        break;
                                    }
                                }
                            } else {
                                need_immediate_gso = true;
                            }
                            if need_immediate_gso {
                                break;
                            }
                        }
                    }
                }
            } else {
                // High-exponent path: reduce highest-index violating j directly using exact
                // scaled rounding, then refresh GSO row k.
                for j in (0..k).rev() {
                    if gso.is_zero[j] {
                        continue;
                    }
                    if gso.mu_abs_gt(k, j, 0.5) {
                        let q = round_scaled_f64_to_bigint(gso.mu_mant[k][j], gso.mu_exp[k][j]);
                        if !q.is_zero() {
                            let row_bj = b[j].clone();
                            let row_uj = u[j].clone();
                            sub_scaled_row(&mut b[k], &row_bj, &q);
                            sub_scaled_row(&mut u[k], &row_uj, &q);
                            modified = true;
                            break;
                        }
                    }
                }
            }

            if !modified {
                break;
            }
            gso.update_row(k, &b[k]);
            valid_gso_upto = k + 1;

            if !need_immediate_gso
                && (0..k).all(|j| gso.is_zero[j] || !gso.mu_abs_gt(k, j, 0.5 + 1e-9))
            {
                break;
            }
        }

        // Lovász condition check at k
        let lovasz_ok = if gso.is_zero[k - 1] {
            true
        } else if gso.is_zero[k] {
            // Dependent / zero row bubbles towards front (MLLL)
            false
        } else {
            let mu_k = gso.mu_f64(k, k - 1);
            let rhs = delta - mu_k * mu_k;
            let ratio = gso.norm_sq_ratio(k, k - 1);
            ratio.is_infinite() || (ratio + 1e-12 >= rhs)
        };

        if lovasz_ok {
            k += 1;
        } else {
            if swaps >= max_swaps {
                return (b, u, true);
            }
            b.swap(k, k - 1);
            u.swap(k, k - 1);
            swaps += 1;
            valid_gso_upto = k - 1;
            if k > 1 {
                k -= 1;
            }
        }
    }

    (b, u, false)
}

/// Clean-room LLL lattice basis reduction returning `(B_red, U)` with exact
/// unimodular transformation matrix `U` (`U * basis == B_red`, `|det(U)| == 1`).
pub fn lll_reduce_with_transform(
    basis: &[Vec<BigInt>],
    delta: f64,
) -> (Vec<Vec<BigInt>>, Vec<Vec<BigInt>>) {
    let (b_red, u, _) = lll_reduce_with_transform_budget(basis, delta, 200_000);
    (b_red, u)
}

/// Clean-room LLL lattice basis reduction (default Lovász parameter `delta = 0.99`).
/// Uses exponent-scaled Gram-Schmidt with exact `BigInt` basis updates and a
/// hard swap budget (`max_swaps = 200_000`) to guarantee termination.
pub fn lll_reduce(basis: &[Vec<BigInt>], delta: f64) -> Vec<Vec<BigInt>> {
    lll_reduce_with_transform_budget(basis, delta, 200_000).0
}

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
        // Refine up to 8 times so even 2048-bit projections round to the exact nearest integer
        for _ in 0..8 {
            if w_int.iter().all(|x| x.is_zero()) {
                break;
            }
            let (w_f, w_exp) = vec_to_scaled_f64(&w_int);
            let dot: f64 = w_f
                .iter()
                .zip(&gso.unit_b_star[i])
                .map(|(a, c)| a * c)
                .sum();
            let q = round_scaled_f64_to_bigint(dot / gso.norm_mant[i], w_exp - gso.norm_exp[i]);
            if q.is_zero() {
                break;
            }
            sub_scaled_row(&mut w_int, &reduced_basis[i], &q);
        }
    }

    target.iter().zip(&w_int).map(|(t, r)| t - r).collect()
}

/// Babai's nearest-plane CVP approximation (backwards-compatible alias for [`babai_nearest_plane`]).
pub fn babai_cvp(reduced_basis: &[Vec<BigInt>], target: &[BigInt]) -> Vec<BigInt> {
    babai_nearest_plane(reduced_basis, target)
}

/// Babai's rounding-off algorithm: expresses `target` in the real span of `basis`
/// (least-squares projection when rectangular), rounds each coordinate independently
/// to the nearest integer, and returns the resulting lattice vector.
pub fn babai_rounding(basis: &[Vec<BigInt>], target: &[BigInt]) -> Vec<BigInt> {
    let n = basis.len();
    let d = target.len();
    if n == 0 || d == 0 {
        return vec![BigInt::zero(); d];
    }

    let gso = ScaledGso::compute(basis);
    let mut residual = target.to_vec();
    let mut total_z = vec![BigInt::zero(); n];

    // Iteratively peel off integer coordinate parts using exact residual subtraction:
    // round(x) = z_coarse + round(x - z_coarse)
    for _iter in 0..16 {
        if residual.iter().all(|x| x.is_zero()) {
            break;
        }
        let (r_f, r_exp) = vec_to_scaled_f64(&residual);

        // Compute y_i = <residual, b*_i> / ||b*_i||^2 = (dot / norm_mant[i]) * 2^(r_exp - norm_exp[i])
        // Solve upper-triangular system x_j + sum_{i > j} x_i * mu[i][j] = y_j
        // Choose a common shift for x if coordinates are large so f64 back-substitution stays finite.
        let mut max_coord_exp = i64::MIN;
        let mut y_mant = vec![0.0f64; n];
        let mut y_exp = vec![0i64; n];
        for i in 0..n {
            if gso.is_zero[i] {
                continue;
            }
            let dot: f64 = r_f
                .iter()
                .zip(&gso.unit_b_star[i])
                .map(|(a, c)| a * c)
                .sum();
            if dot != 0.0 {
                let raw = dot / gso.norm_mant[i];
                let (m, de) = frexp_pos(raw.abs());
                y_mant[i] = if raw < 0.0 { -m } else { m };
                y_exp[i] = r_exp - gso.norm_exp[i] + de;
                max_coord_exp = max_coord_exp.max(y_exp[i]);
            }
        }
        if max_coord_exp == i64::MIN {
            break;
        }

        // Back-substitute in scaled f64 (scaled down by 2^s so values are O(1))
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

        let mut any_nonzero = false;
        let mut max_abs_x = 0.0f64;
        for j in 0..n {
            let xj_abs = scale_f64_pow2(x_scaled[j].abs(), s);
            if xj_abs.is_finite() {
                max_abs_x = max_abs_x.max(xj_abs);
            } else {
                max_abs_x = f64::INFINITY;
            }
            let zj = round_scaled_f64_to_bigint(x_scaled[j], s);
            if !zj.is_zero() {
                any_nonzero = true;
                total_z[j] += &zj;
                sub_scaled_row(&mut residual, &basis[j], &zj);
            }
        }
        if !any_nonzero || max_abs_x < 1e12 {
            // Once all coordinates fit accurately in f64 (< 1e12), one rounding step is exact.
            break;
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

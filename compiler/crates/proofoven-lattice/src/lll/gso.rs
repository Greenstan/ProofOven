use super::scalar::{frexp_pos, scale_f64_pow2, vec_to_scaled_f64};
use num_bigint::BigInt;
use num_traits::Zero;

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
    pub(super) hp_cache_prec: u32,
    pub(super) hp_cache_valid: usize,
    pub(super) hp_cache_vec: Vec<Vec<BigInt>>,
    pub(super) hp_cache_nsq: Vec<BigInt>,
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
            hp_cache_prec: 0,
            hp_cache_valid: 0,
            hp_cache_vec: Vec::new(),
            hp_cache_nsq: Vec::new(),
        }
    }

    #[inline]
    pub(crate) fn invalidate_from(&mut self, idx: usize) {
        if self.hp_cache_valid > idx {
            self.hp_cache_valid = idx;
            self.hp_cache_vec.truncate(idx);
            self.hp_cache_nsq.truncate(idx);
        }
    }

    /// Compute full scaled GSO for `basis`.
    pub(crate) fn compute(basis: &[Vec<BigInt>]) -> Self {
        let n = basis.len();
        let d = basis.first().map_or(0, Vec::len);
        let mut gso = Self::new(n, d);
        for i in 0..n {
            gso.update_row_with_basis(i, basis);
        }
        gso
    }
    /// Update row `i` assuming rows `0..i` are already up to date, falling back
    /// to high-precision / exact `BigInt` Gram-Schmidt if `f64` cancellation drops
    /// the residual norm below `1e-14 * ||b_i||`.
    pub(crate) fn update_row_with_basis(&mut self, i: usize, basis: &[Vec<BigInt>]) {
        let mut no_ops: Option<&mut u64> = None;
        let mut tick = 0u64;
        let _ = self.update_row_inner(i, basis, true, &mut no_ops, None, &mut tick);
    }

    pub(super) fn update_row_with_basis_limited(
        &mut self,
        i: usize,
        basis: &[Vec<BigInt>],
        max_ops: &mut Option<&mut u64>,
        deadline: Option<std::time::Instant>,
        tick: &mut u64,
    ) -> bool {
        self.update_row_inner(i, basis, true, max_ops, deadline, tick)
    }

    /// Update row `i` for LLL's active row `k`: writes `f64` `mu[i][0..i]` first and
    /// skips the expensive multi-precision fallback only when cancellation already
    /// mathematically forces a Lovász swap (`!is_zero[i-1]` and `||b*_i|| << ||b*_{i-1}||`).
    pub(super) fn update_row_for_lll_limited(
        &mut self,
        i: usize,
        basis: &[Vec<BigInt>],
        delta: f64,
        max_ops: &mut Option<&mut u64>,
        deadline: Option<std::time::Instant>,
        tick: &mut u64,
    ) -> bool {
        self.update_row_inner(i, basis, delta < 0.30, max_ops, deadline, tick)
    }

    fn update_row_inner(
        &mut self,
        i: usize,
        basis: &[Vec<BigInt>],
        always_exact: bool,
        max_ops: &mut Option<&mut u64>,
        deadline: Option<std::time::Instant>,
        tick: &mut u64,
    ) -> bool {
        let row = &basis[i];
        for j in 0..self.n {
            self.mu_mant[i][j] = 0.0;
            self.mu_exp[i][j] = 0;
        }
        if row.iter().all(|x| x.is_zero()) {
            self.is_zero[i] = true;
            self.norm_mant[i] = 0.0;
            self.norm_exp[i] = 0;
            self.unit_b_star[i].fill(0.0);
            return true;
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

        let wn = w.iter().map(|x| x * x).sum::<f64>().sqrt();
        if !wn.is_finite() || wn <= 1e-14 * orig_norm {
            // In LLL's active row loop (always_exact == false), if ||b_{i}|| <= 2^30 * ||b*_{i-1}||
            // and !is_zero[i-1], then ||b*_i|| <= 1e-14 * ||b_i|| < 0.02 * ||b*_{i-1}||, so Lovász
            // is guaranteed false (ratio < 4e-4 << 0.05 <= delta - 0.25) and row i swaps down
            // immediately without ever advancing to i+1 with a false zero flag.
            if !always_exact
                && wn.is_finite()
                && i > 0
                && !self.is_zero[i - 1]
                && (r_i - self.norm_exp[i - 1]) <= 30
            {
                for j in 0..i {
                    if !self.is_zero[j] && proj_acc[j] != 0.0 {
                        let raw_m = proj_acc[j] / self.norm_mant[j];
                        let (m_abs, de) = frexp_pos(raw_m.abs());
                        self.mu_mant[i][j] = if raw_m < 0.0 { -m_abs } else { m_abs };
                        self.mu_exp[i][j] = r_i - self.norm_exp[j] + de;
                    }
                }
                self.is_zero[i] = true;
                self.norm_mant[i] = 0.0;
                self.norm_exp[i] = 0;
                self.unit_b_star[i].fill(0.0);
                return true;
            }
            return self.exact_gso_row_fallback(i, basis, max_ops, deadline, tick);
        }

        for j in 0..i {
            if !self.is_zero[j] && proj_acc[j] != 0.0 {
                let raw_m = proj_acc[j] / self.norm_mant[j];
                let (m_abs, de) = frexp_pos(raw_m.abs());
                self.mu_mant[i][j] = if raw_m < 0.0 { -m_abs } else { m_abs };
                self.mu_exp[i][j] = r_i - self.norm_exp[j] + de;
            }
        }

        self.is_zero[i] = false;
        let inv_wn = 1.0 / wn;
        for l in 0..self.d {
            self.unit_b_star[i][l] = w[l] * inv_wn;
        }
        let (m, de) = frexp_pos(wn);
        self.norm_mant[i] = m;
        self.norm_exp[i] = r_i + de;
        true
    }

    /// Update row `i` assuming rows `0..i` are already up to date.
    #[allow(dead_code)]
    pub(crate) fn update_row(&mut self, i: usize, row: &[BigInt]) {
        let mut fake = vec![vec![BigInt::zero(); self.d]; i + 1];
        fake[i] = row.to_vec();
        self.update_row_with_basis(i, &fake);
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
    pub(super) fn mu_abs_gt(&self, i: usize, j: usize, tol: f64) -> bool {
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

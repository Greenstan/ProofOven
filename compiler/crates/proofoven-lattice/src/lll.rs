use num_bigint::BigInt;
use num_integer::Integer;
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

/// Compute `<v, unit>` as `(mant, exp)` (meaning `mant * 2^exp`) considering ONLY
/// coordinates where `unit[l] != 0.0`, so arbitrarily huge orthogonal components
/// in `v` never wash out in-span coordinates.
pub(crate) fn dot_bigint_unit_vec(v: &[BigInt], unit: &[f64]) -> (f64, i64) {
    let mut max_bits = 0u64;
    for (x, &u) in v.iter().zip(unit.iter()) {
        if u != 0.0 && !x.is_zero() {
            max_bits = max_bits.max(x.bits());
        }
    }
    if max_bits == 0 {
        return (0.0, 0);
    }
    let shift = max_bits as i64;
    let mut sum = 0.0f64;
    for (x, &u) in v.iter().zip(unit.iter()) {
        if u == 0.0 || x.is_zero() {
            continue;
        }
        let bx = x.bits() as i64;
        if shift - bx > 1000 {
            continue;
        }
        let drop = (bx - 53).max(0) as u64;
        let abs_x = x.abs();
        let top = if drop == 0 {
            abs_x.to_u64().unwrap_or(0) as f64
        } else {
            (&abs_x >> drop).to_u64().unwrap_or(0) as f64
        };
        let scaled = scale_f64_pow2(top, (drop as i64) - shift);
        let signed = if x.is_negative() { -scaled } else { scaled };
        sum += signed * u;
    }
    if sum == 0.0 || !sum.is_finite() {
        (sum, if sum == 0.0 { 0 } else { shift })
    } else {
        let (m_abs, de) = frexp_pos(sum.abs());
        (if sum < 0.0 { -m_abs } else { m_abs }, shift + de)
    }
}

/// Exact GCD reduction of `(vec, den)` where `den > 0`.
fn reduce_rat_vec(num: &mut [BigInt], den: &mut BigInt) {
    let mut g = den.abs();
    if g.is_zero() {
        return;
    }
    for x in num.iter() {
        if !x.is_zero() {
            g = g.gcd(&x.abs());
            if g.is_one() {
                return;
            }
        }
    }
    if g > BigInt::one() {
        for x in num.iter_mut() {
            *x /= &g;
        }
        *den /= &g;
    }
}

/// Compute `num / den` as `(mant, exp)` (meaning `mant * 2^exp`) without `f64` overflow.
fn bigint_div_to_scaled_f64(num: &BigInt, den: &BigInt) -> (f64, i64) {
    if num.is_zero() || den.is_zero() {
        return (0.0, 0);
    }
    let neg = num.is_negative() ^ den.is_negative();
    let (nm, ne) = vec_to_scaled_f64(&[num.abs()]);
    let (dm, de) = vec_to_scaled_f64(&[den.abs()]);
    if nm[0] == 0.0 || dm[0] == 0.0 {
        return (0.0, 0);
    }
    let q = nm[0] / dm[0];
    let (m, qe) = frexp_pos(q);
    (if neg { -m } else { m }, ne - de + qe)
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
    hp_cache_prec: u32,
    hp_cache_valid: usize,
    hp_cache_vec: Vec<Vec<BigInt>>,
    hp_cache_nsq: Vec<BigInt>,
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

    /// High-precision fixed-point MGS fallback (`prec = 256 -> 512 -> 1024 -> 2048`)
    /// with exact rational `BigInt` fallback if cancellation exceeds `2048` bits.
    /// Skips zero entries (fast on sparse/diagonal q-ary and HNP bases) and never
    /// collapses linearly independent rows to zero.
    /// Returns `false` if the optional `max_ops` budget or wall-clock `deadline` expired.
    fn exact_gso_row_fallback(
        &mut self,
        i: usize,
        basis: &[Vec<BigInt>],
        max_ops: &mut Option<&mut u64>,
        deadline: Option<std::time::Instant>,
        tick: &mut u64,
    ) -> bool {
        let d = self.d;
        let max_bits = basis[0..=i]
            .iter()
            .flat_map(|r| r.iter())
            .map(|x| x.bits())
            .max()
            .unwrap_or(0) as u32;
        let start_prec = if self.hp_cache_prec > 0 {
            self.hp_cache_prec
        } else if max_bits > 180 {
            384
        } else {
            256
        };
        for prec in [256u32, 384, 512, 1024, 2048] {
            if prec < start_prec {
                continue;
            }
            if !lll_tick_budget(max_ops, deadline, tick, 1) {
                return false;
            }
            let shift = prec;
            let reuse = if self.hp_cache_prec == prec {
                self.hp_cache_valid.min(i)
            } else {
                0
            };
            let mut bs_vec = if self.hp_cache_prec == prec {
                let mut v = std::mem::take(&mut self.hp_cache_vec);
                v.truncate(reuse);
                v.reserve(i + 1 - reuse);
                v
            } else {
                Vec::with_capacity(i + 1)
            };
            let mut bs_nsq = if self.hp_cache_prec == prec {
                let mut v = std::mem::take(&mut self.hp_cache_nsq);
                v.truncate(reuse);
                v.reserve(i + 1 - reuse);
                v
            } else {
                Vec::with_capacity(i + 1)
            };
            let mut mu_row: Vec<(f64, i64)> = vec![(0.0, 0); i];
            let mut resolved = true;
            let mut is_dep = false;
            let denom_shift = BigInt::one() << shift;

            for r in reuse..=i {
                if !lll_tick_budget(max_ops, deadline, tick, 1) {
                    return false;
                }
                let row_max_bits = basis[r].iter().map(|x| x.bits()).max().unwrap_or(0);
                let orig_bits = 2 * (row_max_bits + (shift as u64));
                let mut w: Vec<BigInt> = basis[r]
                    .iter()
                    .map(|x| if x.is_zero() { BigInt::zero() } else { x << shift })
                    .collect();
                let mut proj_acc = vec![BigInt::zero(); r];

                // Modified Gram-Schmidt in fixed-point BigInt (sparse-aware, early-exit).
                // For well-conditioned prefix rows r < i, one pass suffices; run a second
                // pass on row i (or any row with > 64 bits of cancellation) for full accuracy.
                let mut wn_sq = BigInt::zero();
                let max_passes = if r == i { 2 } else { 1 };
                for pass in 0..max_passes {
                    let mut any_proj = false;
                    for j in 0..r {
                        if !lll_tick_budget(max_ops, deadline, tick, 1) {
                            return false;
                        }
                        if bs_nsq[j].is_zero() {
                            continue;
                        }
                        let mut dot = BigInt::zero();
                        for (a, b) in w.iter().zip(&bs_vec[j]) {
                            if !a.is_zero() && !b.is_zero() {
                                dot += a * b;
                            }
                        }
                        if dot.is_zero() {
                            continue;
                        }
                        let mij = (dot << shift) / &bs_nsq[j];
                        if mij.is_zero() {
                            continue;
                        }
                        any_proj = true;
                        if r == i {
                            proj_acc[j] += &mij;
                        }
                        for l in 0..d {
                            if !bs_vec[j][l].is_zero() {
                                let sub = (&mij * &bs_vec[j][l]) >> shift;
                                w[l] -= sub;
                            }
                        }
                    }
                    if pass == 0 && r < i {
                        wn_sq = vec_norm_sq(&w);
                        if !wn_sq.is_zero() && wn_sq.bits() + 128 >= orig_bits {
                            break;
                        }
                        // Strong cancellation on prefix row: run reorthogonalization pass
                        if any_proj {
                            for j in 0..r {
                                if !lll_tick_budget(max_ops, deadline, tick, 1) {
                                    return false;
                                }
                                if bs_nsq[j].is_zero() {
                                    continue;
                                }
                                let mut dot = BigInt::zero();
                                for (a, b) in w.iter().zip(&bs_vec[j]) {
                                    if !a.is_zero() && !b.is_zero() {
                                        dot += a * b;
                                    }
                                }
                                if dot.is_zero() {
                                    continue;
                                }
                                let mij = (dot << shift) / &bs_nsq[j];
                                if mij.is_zero() {
                                    continue;
                                }
                                for l in 0..d {
                                    if !bs_vec[j][l].is_zero() {
                                        let sub = (&mij * &bs_vec[j][l]) >> shift;
                                        w[l] -= sub;
                                    }
                                }
                            }
                        }
                        wn_sq = vec_norm_sq(&w);
                        break;
                    }
                    if !any_proj {
                        break;
                    }
                }
                if r == i {
                    wn_sq = vec_norm_sq(&w);
                }
                let wn_bits = wn_sq.bits();
                // Require at least 110 bits of surviving relative precision above the rounding floor.
                let min_trust_bits = orig_bits.saturating_sub(2 * (shift.saturating_sub(64)) as u64);
                if wn_sq.is_zero() || wn_bits <= min_trust_bits.max(16) {
                    if r == i && prec >= 2048.max(max_bits + 256) {
                        is_dep = true;
                    } else {
                        self.hp_cache_valid = 0;
                        resolved = false;
                        break;
                    }
                }
                if r == i {
                    for j in 0..i {
                        if !bs_nsq[j].is_zero() && !proj_acc[j].is_zero() {
                            let (mm, me) = bigint_div_to_scaled_f64(&proj_acc[j], &denom_shift);
                            mu_row[j] = (mm, me);
                        }
                    }
                    if !is_dep && !wn_sq.is_zero() {
                        let (w_scaled, w_exp) = vec_to_scaled_f64(&w);
                        let wn = w_scaled.iter().map(|x| x * x).sum::<f64>().sqrt();
                        if wn > 0.0 && wn.is_finite() {
                            let (m, qe) = frexp_pos(wn);
                            self.is_zero[i] = false;
                            let inv_wn = 1.0 / wn;
                            for l in 0..d {
                                self.unit_b_star[i][l] = w_scaled[l] * inv_wn;
                            }
                            self.norm_mant[i] = m;
                            self.norm_exp[i] = w_exp - (shift as i64) + qe;
                            for j in 0..i {
                                self.mu_mant[i][j] = mu_row[j].0;
                                self.mu_exp[i][j] = mu_row[j].1;
                            }
                            bs_vec.push(w);
                            bs_nsq.push(wn_sq);
                            self.hp_cache_prec = prec;
                            self.hp_cache_valid = i + 1;
                            self.hp_cache_vec = bs_vec;
                            self.hp_cache_nsq = bs_nsq;
                            return true;
                        }
                        resolved = false;
                        break;
                    }
                    if !resolved {
                        break;
                    }
                }
                bs_vec.push(w);
                bs_nsq.push(wn_sq);
            }
            if resolved && is_dep {
                break;
            }
        }

        // Exact rational BigInt Gram-Schmidt fallback for extreme cancellation or true dependence.
        let mut bs_num: Vec<Vec<BigInt>> = Vec::with_capacity(i + 1);
        let mut bs_den: Vec<BigInt> = Vec::with_capacity(i + 1);
        let mut bs_norm_sq: Vec<BigInt> = Vec::with_capacity(i + 1);

        for r in 0..=i {
            if !lll_tick_budget(max_ops, deadline, tick, 1) {
                return false;
            }
            let row_r = &basis[r];
            let mut cur_num = row_r.clone();
            let mut cur_den = BigInt::one();

            for j in 0..r {
                if !lll_tick_budget(max_ops, deadline, tick, 1) {
                    return false;
                }
                if bs_norm_sq[j].is_zero() {
                    if r == i {
                        self.mu_mant[i][j] = 0.0;
                        self.mu_exp[i][j] = 0;
                    }
                    continue;
                }
                let dot_num: BigInt = row_r
                    .iter()
                    .zip(&bs_num[j])
                    .map(|(a, b)| a * b)
                    .sum();
                if dot_num.is_zero() {
                    if r == i {
                        self.mu_mant[i][j] = 0.0;
                        self.mu_exp[i][j] = 0;
                    }
                    continue;
                }
                let mut mu_num = &dot_num * &bs_den[j];
                let mut mu_den = bs_norm_sq[j].clone();
                let g_mu = mu_num.abs().gcd(&mu_den);
                if g_mu > BigInt::one() {
                    mu_num /= &g_mu;
                    mu_den /= &g_mu;
                }
                if r == i {
                    let (mm, me) = bigint_div_to_scaled_f64(&mu_num, &mu_den);
                    self.mu_mant[i][j] = mm;
                    self.mu_exp[i][j] = me;
                }
                let g_cross = mu_num.abs().gcd(&bs_den[j]);
                let a = if g_cross > BigInt::one() {
                    &mu_num / &g_cross
                } else {
                    mu_num
                };
                let b_den = if g_cross > BigInt::one() {
                    &bs_den[j] / &g_cross
                } else {
                    bs_den[j].clone()
                };
                let proj_den = mu_den * b_den;
                let g_d = cur_den.gcd(&proj_den);
                let mul_cur = &proj_den / &g_d;
                let mul_proj = &cur_den / &g_d;
                let coeff_proj = a * mul_proj;
                for l in 0..d {
                    cur_num[l] = &cur_num[l] * &mul_cur - &coeff_proj * &bs_num[j][l];
                }
                cur_den *= mul_cur;
                reduce_rat_vec(&mut cur_num, &mut cur_den);
            }

            let nsq = vec_norm_sq(&cur_num);
            bs_num.push(cur_num);
            bs_den.push(cur_den);
            bs_norm_sq.push(nsq);
        }

        let num_i = &bs_num[i];
        let den_i = &bs_den[i];
        if bs_norm_sq[i].is_zero() {
            self.is_zero[i] = true;
            self.norm_mant[i] = 0.0;
            self.norm_exp[i] = 0;
            self.unit_b_star[i].fill(0.0);
        } else {
            let (w_scaled, w_exp) = vec_to_scaled_f64(num_i);
            let wn = w_scaled.iter().map(|x| x * x).sum::<f64>().sqrt();
            if wn == 0.0 || !wn.is_finite() {
                self.is_zero[i] = true;
                self.norm_mant[i] = 0.0;
                self.norm_exp[i] = 0;
                self.unit_b_star[i].fill(0.0);
                return true;
            }
            let (dm, de) = vec_to_scaled_f64(std::slice::from_ref(den_i));
            let raw_norm = wn / dm[0];
            let (m, qe) = frexp_pos(raw_norm);
            self.is_zero[i] = false;
            let inv_wn = 1.0 / wn;
            for l in 0..d {
                self.unit_b_star[i][l] = w_scaled[l] * inv_wn;
            }
            self.norm_mant[i] = m;
            self.norm_exp[i] = w_exp - de + qe;
        }
        true
    }

    /// Update row `i` assuming rows `0..i` are already up to date, falling back
    /// to high-precision / exact `BigInt` Gram-Schmidt if `f64` cancellation drops
    /// the residual norm below `1e-14 * ||b_i||`.
    pub(crate) fn update_row_with_basis(&mut self, i: usize, basis: &[Vec<BigInt>]) {
        let mut no_ops: Option<&mut u64> = None;
        let mut tick = 0u64;
        let _ = self.update_row_inner(i, basis, true, &mut no_ops, None, &mut tick);
    }

    fn update_row_with_basis_limited(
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
    fn update_row_for_lll_limited(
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
        return delta.is_finite() && delta > 0.25 && delta <= 1.0;
    }
    if !delta.is_finite() || delta <= 0.25 || delta > 1.0 {
        return false;
    }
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

#[inline]
fn lll_tick_budget(
    max_ops: &mut Option<&mut u64>,
    deadline: Option<std::time::Instant>,
    tick: &mut u64,
    cost: u64,
) -> bool {
    if let Some(ops) = max_ops.as_deref_mut() {
        if *ops < cost {
            *ops = 0;
            return false;
        }
        *ops -= cost;
    }
    *tick = tick.wrapping_add(1);
    if deadline.is_some() && (*tick & 63) == 0 && deadline.is_some_and(|dl| std::time::Instant::now() >= dl) {
        return false;
    }
    true
}

/// Clean-room LLL lattice basis reduction returning `(B_red, U, budget_hit)` where
/// `U` is an exact `m x m` unimodular matrix (`U * basis == B_red`, `|det(U)| == 1`),
/// and `budget_hit` is `true` if `max_swaps`, `max_ops`, or `deadline` was reached
/// before full convergence.
pub fn lll_reduce_with_transform_budget_deadline(
    basis: &[Vec<BigInt>],
    delta: f64,
    max_swaps: usize,
    max_ops: &mut u64,
    deadline: Option<std::time::Instant>,
) -> (Vec<Vec<BigInt>>, Vec<Vec<BigInt>>, bool) {
    let mut ops_opt = Some(max_ops);
    lll_reduce_inner(basis, delta, max_swaps, &mut ops_opt, deadline)
}

/// Clean-room LLL lattice basis reduction returning `(B_red, U, budget_hit)` where
/// `U` is an exact `m x m` unimodular matrix (`U * basis == B_red`, `|det(U)| == 1`),
/// and `budget_hit` is `true` if `max_swaps` was reached before full convergence.
pub fn lll_reduce_with_transform_budget(
    basis: &[Vec<BigInt>],
    delta: f64,
    max_swaps: usize,
) -> (Vec<Vec<BigInt>>, Vec<Vec<BigInt>>, bool) {
    let mut no_ops: Option<&mut u64> = None;
    lll_reduce_inner(basis, delta, max_swaps, &mut no_ops, None)
}

fn lll_reduce_inner(
    basis: &[Vec<BigInt>],
    delta: f64,
    max_swaps: usize,
    max_ops: &mut Option<&mut u64>,
    deadline: Option<std::time::Instant>,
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
    if !delta.is_finite() || delta <= 0.25 || delta > 1.0 {
        return (b, u, true);
    }
    if n <= 1 {
        return (b, u, false);
    }
    if max_ops.as_deref().is_some_and(|ops| *ops == 0)
        || deadline.is_some_and(|dl| std::time::Instant::now() >= dl)
    {
        return (b, u, true);
    }

    let d = b.first().map_or(0, Vec::len);
    let mut gso = ScaledGso::new(n, d);
    let mut valid_gso_upto: usize = 0;
    let mut swaps: usize = 0;
    let mut tick: u64 = 0;
    let mut k = 1usize;

    while k < n {
        if !lll_tick_budget(max_ops, deadline, &mut tick, 1) {
            return (b, u, true);
        }
        while valid_gso_upto <= k {
            let ok = if valid_gso_upto == k {
                gso.update_row_for_lll_limited(valid_gso_upto, &b, delta, max_ops, deadline, &mut tick)
            } else {
                gso.update_row_with_basis_limited(valid_gso_upto, &b, max_ops, deadline, &mut tick)
            };
            if !ok {
                return (b, u, true);
            }
            valid_gso_upto += 1;
        }

        // Exact GSO size-reduction of row k against j = k-1 ..= 0.
        // Dynamic pass bound scales with the actual exponent range so arbitrarily large
        // bit-width entries converge without hitting a fixed 64-pass cap.
        let max_mu_exp = (0..k)
            .filter(|&j| !gso.is_zero[j] && gso.mu_mant[k][j] != 0.0)
            .map(|j| gso.mu_exp[k][j].max(0) as usize)
            .max()
            .unwrap_or(0);
        let max_passes = (max_mu_exp / 24).saturating_add(64);
        for _pass in 0..max_passes {
            if !lll_tick_budget(max_ops, deadline, &mut tick, 1) {
                return (b, u, true);
            }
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
                            if !lll_tick_budget(max_ops, deadline, &mut tick, 1) {
                                return (b, u, true);
                            }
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
                            if !lll_tick_budget(max_ops, deadline, &mut tick, 1) {
                                return (b, u, true);
                            }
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
            gso.invalidate_from(k);
            if !gso.update_row_for_lll_limited(k, &b, delta, max_ops, deadline, &mut tick) {
                return (b, u, true);
            }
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
            gso.invalidate_from(k - 1);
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

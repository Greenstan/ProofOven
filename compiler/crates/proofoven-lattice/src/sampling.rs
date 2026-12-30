use crate::lll::{
    dot_bigint_unit_vec, frexp_pos, round_scaled_f64_to_bigint, scale_f64_pow2, ScaledGso,
};
use num_bigint::BigInt;
use num_traits::{One, Signed, ToPrimitive, Zero};

/// Unbiased uniform integer in `[0, bound)` using rejection sampling.
fn uniform_u64_below(bound: u64, next_u64: &mut impl FnMut() -> u64) -> u64 {
    if bound <= 1 {
        return 0;
    }
    let threshold = bound.wrapping_neg() % bound;
    loop {
        let r = next_u64();
        if r >= threshold {
            return r % bound;
        }
    }
}

/// Unbiased uniform `BigInt` in `[0, bound)` using bit-masked rejection sampling
/// so arbitrarily wide Gaussian tails (e.g. `sigma >= 1e15`) never truncate.
fn uniform_bigint_below(bound: &BigInt, next_u64: &mut impl FnMut() -> u64) -> BigInt {
    if bound <= &BigInt::one() {
        return BigInt::zero();
    }
    if let Some(b_u64) = bound.to_u64() {
        return BigInt::from(uniform_u64_below(b_u64, next_u64));
    }
    let bits = bound.bits();
    let full_words = bits / 64;
    let rem_bits = bits % 64;
    loop {
        let mut r = BigInt::zero();
        if rem_bits > 0 {
            let mask = (1u64 << rem_bits) - 1;
            r = BigInt::from(next_u64() & mask);
        }
        for _ in 0..full_words {
            r = (r << 64) | BigInt::from(next_u64());
        }
        if r < *bound {
            return r;
        }
    }
}

/// Uniform `f64` in `[0.0, 1.0)` with full 53-bit mantissa precision.
fn uniform_f64(next_u64: &mut impl FnMut() -> u64) -> f64 {
    ((next_u64() >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
}

/// GPV08 smoothing parameter upper bound for `Z`:
/// `eta_eps(Z) = sqrt(ln(2 * (1 + 1/eps)) / pi)`.
pub fn gpv_smoothing_param_z(eps: f64) -> f64 {
    if !eps.is_finite() || eps <= 0.0 || eps >= 1.0 {
        return f64::NAN;
    }
    ((2.0 * (1.0 + 1.0 / eps)).ln() / std::f64::consts::PI).sqrt()
}

/// Return `true` iff `sigma` satisfies the GPV08 smoothing-parameter condition
/// `sigma >= eta_eps(Z) * max_i ||b*_i||` for statistical closeness to `D_{L, sigma, c}`.
pub fn satisfies_gpv_smoothing(basis: &[Vec<BigInt>], sigma: f64, eps: f64) -> bool {
    if basis.is_empty() || !sigma.is_finite() || sigma <= 0.0 {
        return false;
    }
    let eta = gpv_smoothing_param_z(eps);
    if !eta.is_finite() {
        return false;
    }
    let gso = ScaledGso::compute(basis);
    let mut max_norm = 0.0f64;
    for i in 0..gso.n {
        if !gso.is_zero[i] {
            let bn = scale_f64_pow2(gso.norm_mant[i], gso.norm_exp[i]);
            if !bn.is_finite() {
                return false;
            }
            max_norm = max_norm.max(bn);
        }
    }
    sigma >= eta * max_norm
}

/// Compute mode-normalized acceptance probability
/// `exp(-((diff^2 - min_diff^2) / (2 * sigma^2)))` without underflow at the mode
/// or `inf - inf` NaN when `|diff| / sigma` is huge.
#[inline]
fn normalized_gaussian_accept_prob(abs_diff: f64, abs_min_diff: f64, sigma: f64) -> f64 {
    if abs_diff <= abs_min_diff {
        return 1.0;
    }
    let d_minus = (abs_diff - abs_min_diff) / sigma;
    let d_plus = (abs_diff + abs_min_diff) / sigma;
    if d_minus == 0.0 {
        return 1.0;
    }
    if !d_minus.is_finite() || !d_plus.is_finite() {
        return 0.0;
    }
    let exponent = -0.5 * d_minus * d_plus;
    if exponent < -745.0 {
        0.0
    } else {
        exponent.exp()
    }
}

/// Compute `|x| / sigma` without overflowing `f64` even when `|x| > f64::MAX`
/// (e.g. `sigma` near `f64::MAX` and `|x| <= 14 * sigma`).
fn bigint_abs_div_f64(x: &BigInt, sigma: f64) -> f64 {
    if x.is_zero() {
        return 0.0;
    }
    let bits = x.bits();
    let (x_m, x_e) = if bits <= 53 {
        let xf = x.abs().to_f64().unwrap_or(0.0);
        if xf == 0.0 {
            return 0.0;
        }
        frexp_pos(xf)
    } else {
        let drop = bits - 53;
        let top = (x.abs() >> drop).to_u64().unwrap_or(1) as f64;
        let (tm, te) = frexp_pos(top);
        (tm, te + (drop as i64))
    };
    let (s_m, s_e) = frexp_pos(sigma);
    scale_f64_pow2(x_m / s_m, x_e - s_e)
}

/// Exact rejection sampler for the 1D discrete Gaussian distribution over `Z`
/// centered at `center` with standard deviation `sigma`:
///
/// `Pr[X = x] ∝ exp(-(x - center)^2 / (2 * sigma^2))`
///
/// Normalized around the discrete mode (`nearest = round(center)`) so acceptance
/// probability at the mode is always `1.0` (never hangs even when `sigma << 1` and
/// `center` is half-integer), with exact dynamic `BigInt` tail window `±14 * sigma`
/// (tail mass `< 2^-140`, zero `1e12` truncation, and exact IEEE-754 exponent
/// decomposition when `14.0 * sigma` overflows `f64`).
pub fn sample_discrete_gaussian_z(
    center: f64,
    sigma: f64,
    next_u64: &mut impl FnMut() -> u64,
) -> BigInt {
    if !center.is_finite() {
        return BigInt::zero();
    }
    if !sigma.is_finite() || sigma <= 0.0 {
        return round_scaled_f64_to_bigint(center, 0);
    }

    let c_floor_f = center.floor();
    let c_int = round_scaled_f64_to_bigint(c_floor_f, 0);
    let c_frac = center - c_floor_f; // in [0.0, 1.0)

    // Mode distance: check both 0 and 1 so exact half-integers preserve full symmetry.
    let abs_min_diff = c_frac.min(1.0 - c_frac);

    // Dynamic tail ±14 * sigma (tail mass < 2^-140); floor/ceil guarantee both
    // floor(c_frac) and ceil(c_frac) are always inside [lo_off, hi_off].
    let tail = 14.0 * sigma;
    let (lo_off, hi_off) = if tail.is_finite() {
        let lo_f = (c_frac - tail).floor();
        let hi_f = (c_frac + tail).ceil();
        (
            round_scaled_f64_to_bigint(lo_f, 0),
            round_scaled_f64_to_bigint(hi_f, 0),
        )
    } else {
        // 14 * sigma overflowed f64: compute exact ceil(14 * sigma) in BigInt via
        // IEEE-754 exponent decomposition (sig_m in [1, 2) => 14 * sig_m in [14, 28)).
        let (sig_m, sig_e) = frexp_pos(sigma);
        let tail_hi = round_scaled_f64_to_bigint(14.0 * sig_m, sig_e) + BigInt::one();
        (-&tail_hi, tail_hi + BigInt::one())
    };
    let width: BigInt = &hi_off - &lo_off + BigInt::one();

    if width <= BigInt::one() {
        return c_int + lo_off;
    }

    // Fast path when width fits in u64 (covers all sigma up to ~6e17 with zero BigInt loop overhead).
    if let (Some(lo_i64), Some(w_u64)) = (lo_off.to_i64(), width.to_u64()) {
        loop {
            let off = lo_i64.wrapping_add(uniform_u64_below(w_u64, next_u64) as i64);
            let abs_diff = ((off as f64) - c_frac).abs();
            let prob = normalized_gaussian_accept_prob(abs_diff, abs_min_diff, sigma);
            if uniform_f64(next_u64) < prob {
                return c_int + BigInt::from(off);
            }
        }
    }

    // Arbitrary-width BigInt path (sigma > 6e17, up to f64::MAX): zero truncation
    // and zero f64 overflow bias.
    loop {
        let off = &lo_off + uniform_bigint_below(&width, next_u64);
        let prob = if off.bits() <= 1020 {
            let off_f = off.to_f64().unwrap_or(0.0);
            let abs_diff = (off_f - c_frac).abs();
            normalized_gaussian_accept_prob(abs_diff, abs_min_diff, sigma)
        } else {
            // |off| >= 2^1019 => sigma > 2^1015, so c_frac / sigma < 2^-1015 is below f64 ulp.
            let ratio = bigint_abs_div_f64(&off, sigma);
            if !ratio.is_finite() {
                0.0
            } else {
                let exponent = -0.5 * ratio * ratio;
                if exponent < -745.0 { 0.0 } else { exponent.exp() }
            }
        };
        if uniform_f64(next_u64) < prob {
            return c_int + off;
        }
    }
}

/// Klein (2000) / Gentry-Peikert-Vaikuntanathan (2008) randomized Babai nearest-plane
/// discrete Gaussian sampler over the lattice generated by `basis`, centered at `center`
/// with standard deviation parameter `sigma > 0` (`Pr[v] ∝ exp(-||v - center||^2 / (2 * sigma^2))`).
///
/// Deterministic given `next_u64`. Every returned vector is guaranteed to lie strictly
/// inside the lattice `L(basis)`. Note: for statistical closeness to `D_{L, sigma, center}`
/// (GPV08 Theorem 4.1), callers can check [`satisfies_gpv_smoothing`].
pub fn sample_discrete_gaussian_lattice(
    basis: &[Vec<BigInt>],
    center: &[BigInt],
    sigma: f64,
    next_u64: &mut impl FnMut() -> u64,
) -> Result<Vec<BigInt>, String> {
    if basis.is_empty() {
        return Err("basis must not be empty".to_string());
    }
    if !sigma.is_finite() || sigma <= 0.0 {
        return Err("sigma must be finite and strictly positive".to_string());
    }
    let d = center.len();
    if d == 0 {
        return Err("center dimension must be positive".to_string());
    }
    if basis.iter().any(|row| row.len() != d) {
        return Err("basis row dimension does not match center dimension".to_string());
    }

    let n = basis.len();
    let gso = ScaledGso::compute(basis);
    let mut c_int = center.to_vec();
    let mut v = vec![BigInt::zero(); d];

    for i in (0..n).rev() {
        if gso.is_zero[i] {
            continue;
        }
        let b_star_norm = scale_f64_pow2(gso.norm_mant[i], gso.norm_exp[i]);
        if !b_star_norm.is_finite() || b_star_norm <= 0.0 {
            return Err("Gram-Schmidt norm out of finite f64 range for sampling".to_string());
        }
        let sigma_i = sigma / b_star_norm;
        if !sigma_i.is_finite() || sigma_i <= 0.0 {
            return Err("effective conditional sigma_i out of finite positive range".to_string());
        }

        // Dynamically peel off integer multiples of b[i] while |d_i| > 2^4 so arbitrarily
        // huge centers (512..10000+ bits) retain 49+ fractional bits in f64 with zero 8-iter cap.
        let init_c_bits = c_int.iter().map(|x| x.bits()).max().unwrap_or(0) as i64;
        let max_peel = ((init_c_bits - gso.norm_exp[i]).max(0) as usize / 32).saturating_add(32);
        let mut prev_log2_proj = f64::INFINITY;
        for _ in 0..max_peel {
            if c_int.iter().all(|x| x.is_zero()) {
                break;
            }
            let (dm, de) = dot_bigint_unit_vec(&c_int, &gso.unit_b_star[i]);
            if dm == 0.0 {
                break;
            }
            let diff_exp = de - gso.norm_exp[i];
            if diff_exp <= 4 {
                break;
            }
            let cur_log2_proj = dm.abs().log2() + (de as f64);
            if cur_log2_proj >= prev_log2_proj {
                break;
            }
            let q_coarse = round_scaled_f64_to_bigint(dm / gso.norm_mant[i], diff_exp);
            if q_coarse.is_zero() {
                break;
            }
            for l in 0..d {
                let delta = &q_coarse * &basis[i][l];
                c_int[l] -= &delta;
                v[l] += delta;
            }
            prev_log2_proj = cur_log2_proj;
        }

        let d_i = if c_int.iter().all(|x| x.is_zero()) {
            0.0
        } else {
            let (dm, de) = dot_bigint_unit_vec(&c_int, &gso.unit_b_star[i]);
            if dm == 0.0 {
                0.0
            } else {
                scale_f64_pow2(dm / gso.norm_mant[i], de - gso.norm_exp[i])
            }
        };
        if !d_i.is_finite() {
            return Err("residual center projection overflowed f64 range".to_string());
        }

        let z_i = sample_discrete_gaussian_z(d_i, sigma_i, next_u64);
        if !z_i.is_zero() {
            for l in 0..d {
                let delta = &z_i * &basis[i][l];
                c_int[l] -= &delta;
                v[l] += delta;
            }
        }
    }

    Ok(v)
}

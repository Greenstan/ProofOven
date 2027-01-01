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
pub(super) fn reduce_rat_vec(num: &mut [BigInt], den: &mut BigInt) {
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
pub(super) fn bigint_div_to_scaled_f64(num: &BigInt, den: &BigInt) -> (f64, i64) {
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
pub(super) fn sub_scaled_row(target: &mut [BigInt], src: &[BigInt], q: &BigInt) {
    if q.is_zero() {
        return;
    }
    for (t, s) in target.iter_mut().zip(src.iter()) {
        *t -= q * s;
    }
}

use super::number_theory::{
    find_generator_big, is_prime_big, mod_inv_big, mod_norm, mod_pow_big, require_positive_modulus,
};
use crate::stdlib::value_to_bigint;
use crate::value::Value;
use num_bigint::BigInt;
use num_traits::{One, ToPrimitive, Zero};

/// ML-KEM / FIPS 203 prime modulus `q = 3329` (`q - 1 = 256 * 13`).
pub const FIPS203_Q: i64 = 3329;

/// ML-KEM / FIPS 203 primitive 256-th root of unity `zeta = 17` in `Z_3329`.
pub const FIPS203_ZETA: i64 = 17;

/// ML-KEM / FIPS 203 polynomial degree `n = 256`.
pub const FIPS203_N: usize = 256;

/// Multiplicative inverse of `128` modulo `3329` (`128 * 3303 == 1 mod 3329`).
const FIPS203_INV_128: i64 = 3303;

#[inline]
fn norm_q(x: i64) -> i64 {
    let r = x % FIPS203_Q;
    if r < 0 {
        r + FIPS203_Q
    } else {
        r
    }
}

fn mod_pow_q(base: i64, mut exp: u64) -> i64 {
    let mut b = norm_q(base);
    let mut acc = 1i64;
    while exp > 0 {
        if (exp & 1) == 1 {
            acc = (acc * b) % FIPS203_Q;
        }
        b = (b * b) % FIPS203_Q;
        exp >>= 1;
    }
    acc
}

/// 7-bit reversal used by FIPS 203 Algorithms 9 and 10 (`BitRev_7`).
#[inline]
fn bitrev7(x: u8) -> u32 {
    (x.reverse_bits() >> 1) as u32
}

/// FIPS 203 Algorithm 9: negacyclic NTT over `Z_3329[X] / (X^256 + 1)`.
pub fn ntt_fips203(coeffs: &[i64]) -> Result<Vec<i64>, String> {
    if coeffs.len() != FIPS203_N {
        return Err(format!(
            "FIPS 203 NTT requires length {FIPS203_N} over Z_{FIPS203_Q}[X]/(X^{FIPS203_N}+1), got {}",
            coeffs.len()
        ));
    }
    let mut f: Vec<i64> = coeffs.iter().copied().map(norm_q).collect();
    let mut i: u8 = 1;
    let mut len: usize = 128;
    while len >= 2 {
        let mut start = 0usize;
        while start < FIPS203_N {
            let z = mod_pow_q(FIPS203_ZETA, bitrev7(i) as u64);
            i += 1;
            for j in start..(start + len) {
                let t = (z * f[j + len]) % FIPS203_Q;
                let diff = f[j] - t;
                f[j + len] = if diff < 0 { diff + FIPS203_Q } else { diff };
                let sum = f[j] + t;
                f[j] = if sum >= FIPS203_Q {
                    sum - FIPS203_Q
                } else {
                    sum
                };
            }
            start += 2 * len;
        }
        len /= 2;
    }
    Ok(f)
}

/// FIPS 203 Algorithm 10: inverse negacyclic NTT over `Z_3329[X] / (X^256 + 1)`.
pub fn intt_fips203(evals: &[i64]) -> Result<Vec<i64>, String> {
    if evals.len() != FIPS203_N {
        return Err(format!(
            "FIPS 203 INTT requires length {FIPS203_N} over Z_{FIPS203_Q}[X]/(X^{FIPS203_N}+1), got {}",
            evals.len()
        ));
    }
    let mut f: Vec<i64> = evals.iter().copied().map(norm_q).collect();
    let mut i: u8 = 127;
    let mut len: usize = 2;
    while len <= 128 {
        let mut start = 0usize;
        while start < FIPS203_N {
            let z = mod_pow_q(FIPS203_ZETA, bitrev7(i) as u64);
            i = i.wrapping_sub(1);
            for j in start..(start + len) {
                let t = f[j];
                let sum = t + f[j + len];
                f[j] = if sum >= FIPS203_Q {
                    sum - FIPS203_Q
                } else {
                    sum
                };
                let diff = norm_q(f[j + len] - t);
                f[j + len] = (z * diff) % FIPS203_Q;
            }
            start += 2 * len;
        }
        len *= 2;
    }
    for x in &mut f {
        *x = (*x * FIPS203_INV_128) % FIPS203_Q;
    }
    Ok(f)
}

fn validate_negacyclic_params(n: usize, q: &BigInt) -> Result<(), String> {
    if n < 2 || !n.is_power_of_two() {
        return Err(format!(
            "negacyclic NTT requires power-of-2 length >= 2, got {n}"
        ));
    }
    require_positive_modulus(q)?;
    if *q <= BigInt::one() || !is_prime_big(q) {
        return Err(format!("negacyclic NTT requires a prime modulus q, got {q}"));
    }
    let two_n = BigInt::from(n as u64) << 1usize;
    if !((q - BigInt::one()) % &two_n).is_zero() {
        return Err(format!(
            "negacyclic NTT over Z_{q}[X]/(X^{n}+1) requires 2*{n} to divide q - 1 = {}",
            q - BigInt::one()
        ));
    }
    Ok(())
}

fn cyclic_ntt_big(input: &[BigInt], root: &BigInt, q: &BigInt) -> Vec<BigInt> {
    let n = input.len();
    let log_n = n.trailing_zeros();
    let mut a = vec![BigInt::zero(); n];
    for (i, val) in input.iter().enumerate() {
        let rev = i.reverse_bits() >> (usize::BITS - log_n);
        a[rev] = mod_norm(val, q);
    }
    let mut len = 2usize;
    while len <= n {
        let half = len / 2;
        let step_exp = BigInt::from((n / len) as u64);
        let wlen = root.modpow(&step_exp, q);
        let mut twiddles = Vec::with_capacity(half);
        let mut w = BigInt::one();
        for _ in 0..half {
            twiddles.push(w.clone());
            w = (&w * &wlen) % q;
        }
        for chunk in a.chunks_mut(len) {
            for j in 0..half {
                let u = chunk[j].clone();
                let v = (&chunk[j + half] * &twiddles[j]) % q;
                let mut sum = &u + &v;
                if sum >= *q {
                    sum -= q;
                }
                let mut diff = &u - &v;
                if diff < BigInt::zero() {
                    diff += q;
                }
                chunk[j] = sum;
                chunk[j + half] = diff;
            }
        }
        len <<= 1;
    }
    a
}

fn primitive_2n_root(n: usize, q: &BigInt) -> Result<BigInt, String> {
    let q3329 = BigInt::from(FIPS203_Q);
    if *q == q3329 && matches!(n, 2 | 4 | 8 | 16 | 32 | 64 | 128) {
        return Ok(BigInt::from(mod_pow_q(FIPS203_ZETA, (128 / n) as u64)));
    }
    let g = find_generator_big(q)?;
    let exp = (q - BigInt::one()) / BigInt::from((n as u64).saturating_mul(2));
    mod_pow_big(&g, &exp, q)
}

/// Negacyclic NTT over `Z_q[X] / (X^n + 1)`.
///
/// For `q = 3329, n = 256`, uses exact FIPS 203 Algorithm 9.
/// For other power-of-2 `n >= 2` and primes `q` with `2n | (q - 1)`, computes the
/// exact negacyclic NTT using a primitive `2n`-th root of unity `psi` (`psi^n == -1 mod q`).
pub fn ntt_negacyclic_mod(coeffs: &[BigInt], q: &BigInt) -> Result<Vec<BigInt>, String> {
    let n = coeffs.len();
    let q3329 = BigInt::from(FIPS203_Q);
    if *q == q3329 && n == FIPS203_N {
        let reduced: Vec<i64> = coeffs
            .iter()
            .map(|c| mod_norm(c, &q3329).to_i64().unwrap_or(0))
            .collect();
        return Ok(ntt_fips203(&reduced)?
            .into_iter()
            .map(BigInt::from)
            .collect());
    }
    validate_negacyclic_params(n, q)?;
    let psi = primitive_2n_root(n, q)?;
    let omega = (&psi * &psi) % q;
    let mut twisted = Vec::with_capacity(n);
    let mut psi_pow = BigInt::one();
    for c in coeffs {
        twisted.push(mod_norm(&(c * &psi_pow), q));
        psi_pow = (&psi_pow * &psi) % q;
    }
    Ok(cyclic_ntt_big(&twisted, &omega, q))
}

/// Inverse negacyclic NTT over `Z_q[X] / (X^n + 1)`.
///
/// For `q = 3329, n = 256`, uses exact FIPS 203 Algorithm 10.
pub fn intt_negacyclic_mod(evals: &[BigInt], q: &BigInt) -> Result<Vec<BigInt>, String> {
    let n = evals.len();
    let q3329 = BigInt::from(FIPS203_Q);
    if *q == q3329 && n == FIPS203_N {
        let reduced: Vec<i64> = evals
            .iter()
            .map(|c| mod_norm(c, &q3329).to_i64().unwrap_or(0))
            .collect();
        return Ok(intt_fips203(&reduced)?
            .into_iter()
            .map(BigInt::from)
            .collect());
    }
    validate_negacyclic_params(n, q)?;
    let psi = primitive_2n_root(n, q)?;
    let psi_inv = mod_inv_big(&psi, q)?;
    let omega = (&psi * &psi) % q;
    let omega_inv = mod_inv_big(&omega, q)?;
    let n_inv = mod_inv_big(&BigInt::from(n as u64), q)?;
    let raw = cyclic_ntt_big(evals, &omega_inv, q);
    let mut out = Vec::with_capacity(n);
    let mut psi_inv_pow = BigInt::one();
    for val in raw {
        let coeff = mod_norm(&((val * &n_inv) % q * &psi_inv_pow), q);
        out.push(coeff);
        psi_inv_pow = (&psi_inv_pow * &psi_inv) % q;
    }
    Ok(out)
}

/// Negacyclic NTT over `Z_3329[X] / (X^n + 1)` for `n in {2, 4, 8, 16, 32, 64, 128, 256}`.
///
/// For `n = 256`, matches FIPS 203 Algorithm 9 exactly.
pub fn ntt_negacyclic_3329(coeffs: &[i64]) -> Result<Vec<i64>, String> {
    let n = coeffs.len();
    if n == FIPS203_N {
        return ntt_fips203(coeffs);
    }
    if !matches!(n, 2 | 4 | 8 | 16 | 32 | 64 | 128) {
        return Err(format!(
            "negacyclic NTT over Z_{FIPS203_Q} requires power-of-2 length in {{2, 4, 8, 16, 32, 64, 128, 256}}, got {n}"
        ));
    }
    let big: Vec<BigInt> = coeffs.iter().copied().map(BigInt::from).collect();
    let res = ntt_negacyclic_mod(&big, &BigInt::from(FIPS203_Q))?;
    Ok(res
        .into_iter()
        .map(|v| v.to_i64().unwrap_or(0))
        .collect())
}

/// Inverse negacyclic NTT over `Z_3329[X] / (X^n + 1)` for `n in {2, 4, 8, 16, 32, 64, 128, 256}`.
///
/// For `n = 256`, matches FIPS 203 Algorithm 10 exactly.
pub fn intt_negacyclic_3329(evals: &[i64]) -> Result<Vec<i64>, String> {
    let n = evals.len();
    if n == FIPS203_N {
        return intt_fips203(evals);
    }
    if !matches!(n, 2 | 4 | 8 | 16 | 32 | 64 | 128) {
        return Err(format!(
            "negacyclic INTT over Z_{FIPS203_Q} requires power-of-2 length in {{2, 4, 8, 16, 32, 64, 128, 256}}, got {n}"
        ));
    }
    let big: Vec<BigInt> = evals.iter().copied().map(BigInt::from).collect();
    let res = intt_negacyclic_mod(&big, &BigInt::from(FIPS203_Q))?;
    Ok(res
        .into_iter()
        .map(|v| v.to_i64().unwrap_or(0))
        .collect())
}

pub fn poly_eval_mod(coeffs: &[BigInt], x: &BigInt, p: &BigInt) -> BigInt {
    let mut acc = BigInt::zero();
    for c in coeffs.iter().rev() {
        acc = mod_norm(&(&acc * x + c), p);
    }
    acc
}

/// Returns the Lagrange interpolating polynomial coefficients (ascending degree) mod `p`.
pub fn lagrange_interp_coeffs(points: &[(BigInt, BigInt)], p: &BigInt) -> Result<Vec<BigInt>, String> {
    require_positive_modulus(p)?;
    let k = points.len();
    if k == 0 {
        return Ok(vec![BigInt::zero()]);
    }
    let mut result = vec![BigInt::zero(); k];
    for i in 0..k {
        let (ref xi, ref yi) = points[i];
        let mut basis = vec![BigInt::one()];
        let mut denom = BigInt::one();
        for j in 0..k {
            if i == j {
                continue;
            }
            let xj = &points[j].0;
            let mut next = vec![BigInt::zero(); basis.len() + 1];
            for (d, coeff) in basis.iter().enumerate() {
                next[d] = mod_norm(&(&next[d] - coeff * xj), p);
                next[d + 1] = mod_norm(&(&next[d + 1] + coeff), p);
            }
            basis = next;
            denom = mod_norm(&(denom * (xi - xj)), p);
        }
        let scale = mod_norm(&(yi * mod_inv_big(&denom, p)?), p);
        for (d, coeff) in basis.iter().enumerate() {
            result[d] = mod_norm(&(&result[d] + coeff * &scale), p);
        }
    }
    Ok(result)
}

pub fn lagrange_interp_at(points: &[(BigInt, BigInt)], x: &BigInt, p: &BigInt) -> Result<BigInt, String> {
    require_positive_modulus(p)?;
    let mut total = BigInt::zero();
    for i in 0..points.len() {
        let (ref xi, ref yi) = points[i];
        let mut num = BigInt::one();
        let mut den = BigInt::one();
        for j in 0..points.len() {
            if i == j {
                continue;
            }
            let xj = &points[j].0;
            num = mod_norm(&(num * (x - xj)), p);
            den = mod_norm(&(den * (xi - xj)), p);
        }
        let li = mod_norm(&(num * mod_inv_big(&den, p)?), p);
        total = mod_norm(&(total + yi * li), p);
    }
    Ok(total)
}

pub(super) fn parse_points_arg(v: &Value) -> Result<Vec<(BigInt, BigInt)>, String> {
    let xs = match v {
        Value::List(xs) => xs,
        other => {
            return Err(format!(
                "lagrange_interp expects list of (x, y) pairs, got {}",
                other.type_name()
            ))
        }
    };
    let mut pts = Vec::with_capacity(xs.len());
    for item in xs {
        match item {
            Value::Tuple(t) | Value::List(t) if t.len() == 2 => {
                pts.push((value_to_bigint(&t[0])?, value_to_bigint(&t[1])?));
            }
            other => return Err(format!("expected (x, y) pair, got {}", other.to_display_string())),
        }
    }
    Ok(pts)
}

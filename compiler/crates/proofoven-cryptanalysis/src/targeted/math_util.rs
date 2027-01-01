//! Modular arithmetic helpers, deterministic primality testing, and verifiers.

use super::types_targets::SmallLweTarget;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};

pub(super) fn mod_norm(a: &BigInt, n: &BigInt) -> BigInt {
    let r = a % n;
    if r.is_negative() { r + n } else { r }
}

pub(super) fn mod_inv(a: &BigInt, n: &BigInt) -> Option<BigInt> {
    let eg = mod_norm(a, n).extended_gcd(n);
    if eg.gcd.is_one() {
        Some(mod_norm(&eg.x, n))
    } else {
        None
    }
}

pub(super) fn isqrt_big(n: &BigInt) -> Option<BigInt> {
    if n.is_negative() {
        return None;
    }
    if n.is_zero() {
        return Some(BigInt::zero());
    }
    let r = n.sqrt();
    if &r * &r == *n { Some(r) } else { None }
}

pub(super) fn iroot_exact_big(val: &BigInt, e: u32) -> Option<BigInt> {
    if e == 0 || val.is_negative() {
        return None;
    }
    if val.is_zero() || e == 1 {
        return Some(val.clone());
    }
    let bits = val.bits() as usize;
    let hi_bits = (bits + e as usize - 1) / e as usize + 1;
    let mut lo = BigInt::zero();
    let mut hi = BigInt::one() << hi_bits;
    while lo <= hi {
        let mid = (&lo + &hi) >> 1usize;
        let p = mid.pow(e);
        if p == *val {
            return Some(mid);
        } else if p < *val {
            lo = mid + 1;
        } else {
            hi = mid - 1;
        }
    }
    None
}

fn is_small_prime_u32(n: u32) -> bool {
    if n < 2 {
        return false;
    }
    if n == 2 || n == 3 {
        return true;
    }
    if n % 2 == 0 || n % 3 == 0 {
        return false;
    }
    let mut i = 5u32;
    while i.saturating_mul(i) <= n {
        if n % i == 0 || n % (i + 2) == 0 {
            return false;
        }
        i += 6;
    }
    true
}

/// Detect whether `n = a^k` for any integer `a >= 2` and exponent `k >= 2`.
/// Checking only prime exponents `k <= n.bits()` is necessary and sufficient.
pub(super) fn find_perfect_power(n: &BigInt) -> Option<(BigInt, u32)> {
    if *n < BigInt::from(4u32) {
        return None;
    }
    if let Some(root) = isqrt_big(n)
        && root > BigInt::one()
    {
        return Some((root, 2));
    }
    let max_k = n.bits() as u32;
    let mut k = 3u32;
    while k <= max_k {
        if is_small_prime_u32(k)
            && let Some(root) = iroot_exact_big(n, k)
            && root > BigInt::one()
        {
            return Some((root, k));
        }
        k += 2;
    }
    None
}

fn ceil_sqrt_u64(n: u64) -> u64 {
    if n == 0 {
        return 0;
    }
    let mut lo = 0u64;
    let mut hi = 1u64 << 32;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if mid.saturating_mul(mid) >= n {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    lo
}

pub(super) fn bsgs_cost(order_bound: u64) -> u64 {
    ceil_sqrt_u64(order_bound)
        .saturating_mul(2)
        .saturating_add(1)
}

/// Deterministic Miller-Rabin probable-prime check (fixed bases; suitable for
/// key-validation warnings, not a proof of primality).
pub fn is_probable_prime(n: &BigInt) -> bool {
    if n < &BigInt::from(2) {
        return false;
    }
    let small = [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37];
    for &p in &small {
        let bp = BigInt::from(p);
        if n == &bp {
            return true;
        }
        if (n % &bp).is_zero() {
            return false;
        }
    }
    let one = BigInt::one();
    let n_minus_1 = n - &one;
    let mut d = n_minus_1.clone();
    let mut s = 0u32;
    while d.is_even() {
        d >>= 1usize;
        s += 1;
    }
    for &a in &small {
        let a = BigInt::from(a);
        if &a >= n {
            continue;
        }
        let mut x = a.modpow(&d, n);
        if x == one || x == n_minus_1 {
            continue;
        }
        let mut composite = true;
        for _ in 1..s {
            x = (&x * &x) % n;
            if x == n_minus_1 {
                composite = false;
                break;
            }
        }
        if composite {
            return false;
        }
    }
    true
}

pub fn verify_rsa_factors(
    n: &BigInt,
    e: &BigInt,
    p: &BigInt,
    q: &BigInt,
    d: Option<&BigInt>,
) -> bool {
    if p <= &BigInt::one() || q <= &BigInt::one() || p * q != *n {
        return false;
    }
    if let Some(d) = d {
        let p1: BigInt = p - BigInt::one();
        let q1: BigInt = q - BigInt::one();
        let lcm = (&p1 / p1.gcd(&q1)) * &q1;
        if !((e * d - BigInt::one()) % lcm).is_zero() {
            return false;
        }
    }
    true
}

pub fn verify_dlog(g: &BigInt, h: &BigInt, p: &BigInt, x: &BigInt) -> bool {
    g.modpow(x, p) == mod_norm(h, p)
}

pub(super) fn verify_lwe_candidate(
    target: &SmallLweTarget,
    s: &[BigInt],
    error_bound: &BigInt,
) -> bool {
    if s.len() != target.a.first().map_or(0, Vec::len) {
        return false;
    }
    if target.b.len() != target.a.len() {
        return false;
    }
    if let Some(sb) = &target.secret_bound {
        for x in s {
            if x.abs() > *sb {
                return false;
            }
        }
    }
    for (row, bi) in target.a.iter().zip(&target.b) {
        let mut acc = BigInt::zero();
        for (aij, sj) in row.iter().zip(s) {
            acc += aij * sj;
        }
        let e = mod_norm(&(bi - acc), &target.q);
        let centered = if e > (&target.q >> 1usize) { e - &target.q } else { e };
        if centered.abs() > *error_bound {
            return false;
        }
    }
    true
}


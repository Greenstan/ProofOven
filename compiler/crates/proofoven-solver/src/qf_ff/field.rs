use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Zero};

// ============================================================================
// Field Arithmetic over F_p
// ============================================================================

/// Reduce `a` into `[0, p)` (returns `0` defensively if `p <= 0`).
pub fn mod_norm(a: &BigInt, p: &BigInt) -> BigInt {
    if p <= &BigInt::zero() {
        return BigInt::zero();
    }
    a.mod_floor(p)
}

pub fn mod_add(a: &BigInt, b: &BigInt, p: &BigInt) -> BigInt {
    if p <= &BigInt::zero() {
        return BigInt::zero();
    }
    (a + b).mod_floor(p)
}

pub fn mod_sub(a: &BigInt, b: &BigInt, p: &BigInt) -> BigInt {
    if p <= &BigInt::zero() {
        return BigInt::zero();
    }
    (a - b).mod_floor(p)
}

pub fn mod_mul(a: &BigInt, b: &BigInt, p: &BigInt) -> BigInt {
    if p <= &BigInt::zero() {
        return BigInt::zero();
    }
    (a * b).mod_floor(p)
}

pub fn mod_neg(a: &BigInt, p: &BigInt) -> BigInt {
    if p <= &BigInt::zero() {
        return BigInt::zero();
    }
    (-a).mod_floor(p)
}

/// Modular inverse `a^{-1} mod p`, or `None` if `gcd(a, p) != 1` or `p < 2`.
pub fn mod_inv(a: &BigInt, p: &BigInt) -> Option<BigInt> {
    if *p < BigInt::from(2) {
        return None;
    }
    let an = mod_norm(a, p);
    if an.is_zero() {
        return None;
    }
    if an.is_one() {
        return Some(BigInt::one());
    }
    if &an + BigInt::one() == *p {
        return Some(an);
    }
    let eg = an.extended_gcd(p);
    if eg.gcd.is_one() {
        Some(eg.x.mod_floor(p))
    } else {
        None
    }
}

/// Primality test for arbitrary-precision `BigInt` moduli.
///
/// Uses trial division up to 997 followed by Miller-Rabin with the 12
/// Sorenson-Webster bases (proven deterministic for all integers `< 3.317e24`,
/// covering all `u64` and `u80` values) plus 20 additional prime bases (32 total)
/// for arbitrary-width cryptographic primes (`BN254`, `BLS12-381`, etc.).
pub fn is_prime_bigint(n: &BigInt) -> bool {
    let two = BigInt::from(2u32);
    let three = BigInt::from(3u32);
    if *n < two {
        return false;
    }
    if *n == two || *n == three {
        return true;
    }
    if n.is_even() {
        return false;
    }

    // Fast trial division by odd integers up to 997 (skips multiples of 3 after 3).
    if (n % &three).is_zero() {
        return false;
    }
    let mut d_trial = 5u64;
    while d_trial <= 997 {
        for cand in [d_trial, d_trial + 2] {
            if cand > 997 {
                break;
            }
            let cb = BigInt::from(cand);
            if *n == cb {
                return true;
            }
            if (n % &cb).is_zero() {
                return false;
            }
        }
        d_trial += 6;
    }

    let n_minus_1 = n - BigInt::one();
    let mut d = n_minus_1.clone();
    let mut s = 0u64;
    while d.is_even() {
        d >>= 1;
        s += 1;
    }

    // First 12 bases are deterministic for all n < 3.317 * 10^24 (> 2^81).
    // Extended to 32 prime bases for cryptographic-width primes.
    const BASES: [u64; 32] = [
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37,
        41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
        97, 101, 103, 107, 109, 113, 127, 131,
    ];

    let one = BigInt::one();
    for &base in &BASES {
        let a = BigInt::from(base);
        if &a >= n {
            continue;
        }
        let mut x = a.modpow(&d, n);
        if x == one || x == n_minus_1 {
            continue;
        }
        let mut witness = true;
        for _ in 1..s {
            x = (&x * &x).mod_floor(n);
            if x == n_minus_1 {
                witness = false;
                break;
            }
            if x == one {
                return false;
            }
        }
        if witness {
            return false;
        }
    }
    true
}

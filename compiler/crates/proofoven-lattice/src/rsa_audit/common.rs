use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RsaFactorsWitness {
    pub p: BigInt,
    pub q: BigInt,
    pub d: BigInt,
}

pub(super) fn isqrt(n: &BigInt) -> Option<BigInt> {
    if n.is_negative() {
        return None;
    }
    if n.is_zero() {
        return Some(BigInt::zero());
    }
    let root = n.sqrt();
    if &root * &root == *n {
        Some(root)
    } else {
        None
    }
}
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
// ---------------------------------------------------------------------------
// Additional deterministic factoring / key-recovery primitives
// ---------------------------------------------------------------------------

pub(super) fn verify_factor_pair(n: &BigInt, p: BigInt) -> Option<(BigInt, BigInt)> {
    if p > BigInt::one() && &p < n && (n % &p).is_zero() {
        let q = n / &p;
        if q > BigInt::one() && &p * &q == *n {
            return if p <= q { Some((p, q)) } else { Some((q, p)) };
        }
    }
    None
}

pub(super) fn sieve_primes(limit: u64) -> Vec<u64> {
    if limit < 2 {
        return Vec::new();
    }
    let mut is_prime = vec![true; (limit + 1) as usize];
    is_prime[0] = false;
    is_prime[1] = false;
    let mut p = 2u64;
    while p * p <= limit {
        if is_prime[p as usize] {
            let mut m = p * p;
            while m <= limit {
                is_prime[m as usize] = false;
                m += p;
            }
        }
        p += 1;
    }
    (2..=limit).filter(|&i| is_prime[i as usize]).collect()
}

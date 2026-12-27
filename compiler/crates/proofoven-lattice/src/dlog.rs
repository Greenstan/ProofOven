use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use std::collections::HashMap;

fn mod_norm(a: &BigInt, n: &BigInt) -> BigInt {
    let r = a % n;
    if r.is_negative() { r + n } else { r }
}

fn mod_inv(a: &BigInt, n: &BigInt) -> Option<BigInt> {
    let eg = mod_norm(a, n).extended_gcd(n);
    if eg.gcd.is_one() {
        Some(mod_norm(&eg.x, n))
    } else {
        None
    }
}

/// Baby-Step Giant-Step discrete logarithm in `Z_p^*`: finds `0 <= x < order_bound`
/// such that `g^x == h (mod p)`, concretely verified before returning.
pub fn bsgs_mod_p(g: &BigInt, h: &BigInt, p: &BigInt, order_bound: u64) -> Option<u64> {
    if p <= &BigInt::one() || order_bound == 0 {
        return None;
    }
    let g = mod_norm(g, p);
    let h = mod_norm(h, p);
    let m = ((order_bound as f64).sqrt().ceil() as u64).max(1);
    if m > 2_000_000 {
        return None; // memory safety cap
    }

    let mut table: HashMap<BigInt, u64> = HashMap::with_capacity(m as usize);
    let mut cur = BigInt::one();
    for j in 0..m {
        table.entry(cur.clone()).or_insert(j);
        cur = (&cur * &g) % p;
    }

    let g_m = g.modpow(&BigInt::from(m), p);
    let factor = mod_inv(&g_m, p)?;
    let mut gamma = h.clone();
    for i in 0..=m {
        if let Some(&j) = table.get(&gamma) {
            let x = i * m + j;
            if x < order_bound && g.modpow(&BigInt::from(x), p) == h {
                return Some(x);
            }
        }
        gamma = (&gamma * &factor) % p;
    }
    None
}

/// Pollard's rho discrete logarithm in a subgroup of known prime `order` inside `Z_p^*`.
/// Concretely verifies `g^x == h (mod p)`.
pub fn pollard_rho_mod_p(
    g: &BigInt,
    h: &BigInt,
    p: &BigInt,
    order: &BigInt,
    max_steps: usize,
) -> Option<BigInt> {
    if p <= &BigInt::one() || order <= &BigInt::one() {
        return None;
    }
    let g = mod_norm(g, p);
    let h = mod_norm(h, p);
    if h.is_one() {
        return Some(BigInt::zero());
    }

    let step = |x: &BigInt, a: &BigInt, b: &BigInt| -> (BigInt, BigInt, BigInt) {
        let bucket = (x % 3u32).to_bytes_le().1.first().copied().unwrap_or(0) % 3;
        match bucket {
            0 => ((x * &g) % p, (a + 1) % order, b.clone()),
            1 => ((x * x) % p, (a * 2) % order, (b * 2) % order),
            _ => ((x * &h) % p, a.clone(), (b + 1) % order),
        }
    };

    for attempt in 0..8u64 {
        let mut x1 = g.modpow(&BigInt::from(attempt), p);
        let mut a1 = BigInt::from(attempt) % order;
        let mut b1 = BigInt::zero();

        let (mut x2, mut a2, mut b2) = (x1.clone(), a1.clone(), b1.clone());

        for _ in 0..max_steps {
            (x1, a1, b1) = step(&x1, &a1, &b1);
            (x2, a2, b2) = step(&x2, &a2, &b2);
            (x2, a2, b2) = step(&x2, &a2, &b2);

            if x1 == x2 {
                let num = mod_norm(&(&a1 - &a2), order);
                let den = mod_norm(&(&b2 - &b1), order);
                if den.is_zero() {
                    break;
                }
                if let Some(inv) = mod_inv(&den, order) {
                    let x = mod_norm(&(num * inv), order);
                    if g.modpow(&x, p) == h {
                        return Some(x);
                    }
                }
                break;
            }
        }
    }
    None
}

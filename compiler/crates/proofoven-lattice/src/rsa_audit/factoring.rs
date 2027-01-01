use super::common::{mod_inv, mod_norm, sieve_primes, verify_factor_pair};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};

/// Pollard's p-1 factorization with explicit B1/B2 bounds and a caller-owned
/// operation budget. Deterministic (fixed base `2`).
pub fn pollard_pm1_factor(
    n: &BigInt,
    b1: u64,
    b2: u64,
    max_ops: &mut u64,
) -> Option<(BigInt, BigInt)> {
    if n <= &BigInt::one() || n.is_even() {
        return None;
    }
    let primes = sieve_primes(b2.max(b1));
    let mut a = BigInt::from(2u32);
    for &p in primes.iter().filter(|&&p| p <= b1) {
        if *max_ops == 0 {
            return None;
        }
        *max_ops -= 1;
        let mut pk = p;
        while pk <= b1 / p {
            pk *= p;
        }
        a = a.modpow(&BigInt::from(pk), n);
        let g = (&a - BigInt::one()).gcd(n);
        if g > BigInt::one() && &g < n {
            return verify_factor_pair(n, g);
        }
        if g == *n {
            return None;
        }
    }
    // Stage 2: test primes in (b1, b2].
    for &p in primes.iter().filter(|&&p| p > b1) {
        if *max_ops == 0 {
            return None;
        }
        *max_ops -= 1;
        let ap = a.modpow(&BigInt::from(p), n);
        let g = (&ap - BigInt::one()).gcd(n);
        if g > BigInt::one() && &g < n {
            return verify_factor_pair(n, g);
        }
    }
    None
}

fn lucas_v_mod(p_val: &BigInt, k: &BigInt, n: &BigInt, max_ops: &mut u64) -> Option<BigInt> {
    // Companion matrix M = [[P, -1], [1, 0]]; V_k = trace(M^k).
    let mut result = [[BigInt::one(), BigInt::zero()], [BigInt::zero(), BigInt::one()]];
    let mut base = [
        [mod_norm(p_val, n), mod_norm(&(-BigInt::one()), n)],
        [BigInt::one(), BigInt::zero()],
    ];
    let mut e = k.clone();
    let mul = |x: &[[BigInt; 2]; 2], y: &[[BigInt; 2]; 2]| -> [[BigInt; 2]; 2] {
        [
            [
                mod_norm(&(&x[0][0] * &y[0][0] + &x[0][1] * &y[1][0]), n),
                mod_norm(&(&x[0][0] * &y[0][1] + &x[0][1] * &y[1][1]), n),
            ],
            [
                mod_norm(&(&x[1][0] * &y[0][0] + &x[1][1] * &y[1][0]), n),
                mod_norm(&(&x[1][0] * &y[0][1] + &x[1][1] * &y[1][1]), n),
            ],
        ]
    };
    while e.is_positive() {
        if *max_ops == 0 {
            return None;
        }
        *max_ops -= 1;
        if (&e & BigInt::one()) == BigInt::one() {
            result = mul(&result, &base);
        }
        base = mul(&base, &base);
        e >>= 1usize;
    }
    Some(mod_norm(&(&result[0][0] + &result[1][1]), n))
}

/// Williams' p+1 factorization with explicit B bound, deterministic parameter
/// seeds, and budget accounting. Returns verified factors.
pub fn williams_pp1_factor(
    n: &BigInt,
    b1: u64,
    max_ops: &mut u64,
) -> Option<(BigInt, BigInt)> {
    if n <= &BigInt::one() || n.is_even() {
        return None;
    }
    let primes = sieve_primes(b1);
    let mut m = BigInt::one();
    for &p in &primes {
        let mut pk = p;
        while pk <= b1 / p {
            pk *= p;
        }
        m *= BigInt::from(pk);
    }
    for seed in [3u64, 5, 7, 11, 13, 17, 19, 23] {
        if *max_ops == 0 {
            return None;
        }
        *max_ops -= 1;
        let v = lucas_v_mod(&BigInt::from(seed), &m, n, max_ops)?;
        let g = (&v - BigInt::from(2u32)).gcd(n);
        if g > BigInt::one() && &g < n {
            return verify_factor_pair(n, g);
        }
    }
    None
}

fn rho_f(x: &BigInt, c: &BigInt, n: &BigInt) -> BigInt {
    (x * x + c) % n
}

/// deterministic Pollard rho (Brent cycle detection) with one explicit seed.
pub fn pollard_rho_factor(
    n: &BigInt,
    seed: u64,
    max_ops: &mut u64,
) -> Option<(BigInt, BigInt)> {
    if n <= &BigInt::one() || n.is_even() {
        return None;
    }
    if n.sqrt() * n.sqrt() == *n {
        return verify_factor_pair(n, n.sqrt());
    }
    let c = BigInt::from((seed % 1000) + 1);
    let mut y = BigInt::from(2u64 + (seed % 17));
    let mut r = 1u64;
    let mut q = BigInt::one();
    let mut g = BigInt::one();
    let mut x = y.clone();
    let mut ys = y.clone();
    let max_rounds = 64u64;
    while g.is_one() {
        x = y.clone();
        for _ in 0..r {
            if *max_ops == 0 {
                return None;
            }
            *max_ops -= 1;
            y = rho_f(&y, &c, n);
        }
        let mut k = 0u64;
        while k < r && g.is_one() {
            ys = y.clone();
            let lim = (r - k).min(128);
            for _ in 0..lim {
                if *max_ops == 0 {
                    return None;
                }
                *max_ops -= 1;
                y = rho_f(&y, &c, n);
                let diff = if x >= y { &x - &y } else { &y - &x };
                q = (q * diff) % n;
            }
            g = q.gcd(n);
            k += lim;
        }
        if r >= (1u64 << 40) || r > max_rounds * (1u64 << 20) {
            return None;
        }
        r <<= 1;
    }
    if g == *n {
        loop {
            if *max_ops == 0 {
                return None;
            }
            *max_ops -= 1;
            ys = rho_f(&ys, &c, n);
            let diff = if x >= ys { &x - &ys } else { &ys - &x };
            g = diff.gcd(n);
            if g > BigInt::one() {
                break;
            }
        }
    }
    if g > BigInt::one() && &g < n {
        verify_factor_pair(n, g)
    } else {
        None
    }
}

// Montgomery x-only ECM arithmetic ------------------------------------------------

fn ecm_xdbl(x: &BigInt, z: &BigInt, a24: &BigInt, n: &BigInt) -> (BigInt, BigInt) {
    let t1 = mod_norm(&(x + z), n);
    let t2 = mod_norm(&(x - z), n);
    let t1sq = (&t1 * &t1) % n;
    let t2sq = (&t2 * &t2) % n;
    let xz = (&t1sq * &t2sq) % n;
    let four_xz = (BigInt::from(4) * (x * z % n)) % n;
    let z2 = (&four_xz * mod_norm(&(&t2sq + a24 * &four_xz), n)) % n;
    (xz, z2)
}

fn ecm_xadd(
    xp: &BigInt,
    zp: &BigInt,
    xq: &BigInt,
    zq: &BigInt,
    xdiff: &BigInt,
    zdiff: &BigInt,
    n: &BigInt,
) -> (BigInt, BigInt) {
    let a = mod_norm(&(xp + zp), n);
    let b = mod_norm(&(xp - zp), n);
    let c = mod_norm(&(xq + zq), n);
    let d = mod_norm(&(xq - zq), n);
    let da = (d * &a) % n;
    let cb = (&c * &b) % n;
    let sum = mod_norm(&(&da + &cb), n);
    let diff = mod_norm(&(&da - &cb), n);
    let x = mod_norm(&(zdiff * &sum * &sum), n);
    let z = mod_norm(&(xdiff * &diff * &diff), n);
    (x, z)
}

#[allow(clippy::too_many_arguments)]
fn ecm_mul(
    k: &BigInt,
    x: &BigInt,
    z: &BigInt,
    a24: &BigInt,
    n: &BigInt,
    max_ops: &mut u64,
) -> Option<(BigInt, BigInt)> {
    if k <= &BigInt::one() {
        return Some((x.clone(), z.clone()));
    }
    let bits = k.bits();
    let (mut r0x, mut r0z) = (x.clone(), z.clone());
    let (mut r1x, mut r1z) = ecm_xdbl(x, z, a24, n);
    for i in (0..bits - 1).rev() {
        if *max_ops == 0 {
            return None;
        }
        *max_ops -= 1;
        let bit = ((k >> i as usize) & BigInt::one()) == BigInt::one();
        if !bit {
            let (nx, nz) = ecm_xadd(&r0x, &r0z, &r1x, &r1z, x, z, n);
            let (dx, dz) = ecm_xdbl(&r0x, &r0z, a24, n);
            r0x = dx;
            r0z = dz;
            r1x = nx;
            r1z = nz;
        } else {
            let (nx, nz) = ecm_xadd(&r0x, &r0z, &r1x, &r1z, x, z, n);
            let (dx, dz) = ecm_xdbl(&r1x, &r1z, a24, n);
            r0x = nx;
            r0z = nz;
            r1x = dx;
            r1z = dz;
        }
    }
    Some((r0x, r0z))
}

/// Deterministic Lenstra ECM using Montgomery curves (Suyama parameterization)
/// with explicit bound B1, curve count, and budget. Returns verified factors.
pub fn ecm_factor(
    n: &BigInt,
    b1: u64,
    max_curves: u64,
    max_ops: &mut u64,
) -> Option<(BigInt, BigInt)> {
    if n <= &BigInt::one() || n.is_even() {
        return None;
    }
    let primes = sieve_primes(b1);
    let mut l = BigInt::one();
    for &p in &primes {
        let mut pk = p;
        while pk <= b1 / p {
            pk *= p;
        }
        l *= BigInt::from(pk);
    }
    for curve in 0..max_curves {
        if *max_ops == 0 {
            return None;
        }
        let sigma = BigInt::from(6u64 + curve);
        let u = (&sigma * &sigma - BigInt::from(5u32)) % n;
        let v = (BigInt::from(4u32) * &sigma) % n;
        let u3 = (&u * &u % n) * &u % n;
        let v3 = (&v * &v % n) * &v % n;
        let x = u3.clone();
        let z = v3.clone();
        if z.is_zero() || x.is_zero() {
            continue;
        }
        // A = (v-u)^3 (3u+v) / (4 u^3 v) - 2 ; A24 = (A+2)/4 = (v-u)^3(3u+v)/(16 u^3 v)
        let vu = mod_norm(&(&v - &u), n);
        let vu3 = (&vu * &vu % n) * &vu % n;
        let three_u_plus_v = mod_norm(&(BigInt::from(3u32) * &u + &v), n);
        let numerator = (vu3 * three_u_plus_v) % n;
        let denominator = (BigInt::from(16u32) * &u3 % n * &v) % n;
        let Some(den_inv) = mod_inv(&denominator, n) else {
            let g = denominator.gcd(n);
            if let Some(pair) = verify_factor_pair(n, g) {
                return Some(pair);
            }
            continue;
        };
        // (A+2)/4 = (v-u)^3(3u+v) / (16 u^3 v)
        let a24 = (numerator * den_inv) % n;
        let Some((_, rz)) = ecm_mul(&l, &x, &z, &a24, n, max_ops) else {
            return None;
        };
        let g = rz.gcd(n);
        if g > BigInt::one() && &g < n {
            return verify_factor_pair(n, g);
        }
    }
    None
}

use crate::lll::{lll_reduce, lll_reduce_with_transform_budget_deadline};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RsaFactorsWitness {
    pub p: BigInt,
    pub q: BigInt,
    pub d: BigInt,
}

fn isqrt(n: &BigInt) -> Option<BigInt> {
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

/// Wiener's continued-fraction check for small RSA private exponents (`d < (1/3) N^(1/4)`).
/// Concretely verifies `p * q == n` and `e * d == 1 (mod phi(n))`.
pub fn wiener_continued_fraction_check(n: &BigInt, e: &BigInt) -> Option<RsaFactorsWitness> {
    if n <= &BigInt::one() || e <= &BigInt::one() {
        return None;
    }
    let mut num = e.clone();
    let mut den = n.clone();
    let mut k_prev2 = BigInt::zero();
    let mut k_prev1 = BigInt::one();
    let mut d_prev2 = BigInt::one();
    let mut d_prev1 = BigInt::zero();

    while !den.is_zero() {
        let (q, r) = num.div_rem(&den);
        let k = &q * &k_prev1 + &k_prev2;
        let d = &q * &d_prev1 + &d_prev2;

        if !k.is_zero() && !d.is_zero() && (&d % 2) == BigInt::one() {
            let ed_minus_1 = e * &d - BigInt::one();
            if (&ed_minus_1 % &k).is_zero() {
                let phi = &ed_minus_1 / &k;
                // p + q = n - phi + 1
                let s = n - &phi + BigInt::one();
                if s.is_positive() {
                    let disc = &s * &s - BigInt::from(4) * n;
                    if let Some(sqrt_disc) = isqrt(&disc) {
                        if ((&s + &sqrt_disc) % 2u32).is_zero() {
                            let p = (&s + &sqrt_disc) / 2u32;
                            let q_fac = (&s - &sqrt_disc) / 2u32;
                            if p > BigInt::one()
                                && q_fac > BigInt::one()
                                && &p * &q_fac == *n
                                && (e * &d) % ((&p - 1) * (&q_fac - 1)) == BigInt::one()
                            {
                                return Some(RsaFactorsWitness { p, q: q_fac, d });
                            }
                        }
                    }
                }
            }
        }

        k_prev2 = k_prev1;
        k_prev1 = k;
        d_prev2 = d_prev1;
        d_prev1 = d;
        num = den;
        den = r;
    }

    None
}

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

fn iroot_exact(val: &BigInt, e: u32) -> Option<BigInt> {
    if e == 0 || val.is_negative() {
        return None;
    }
    if val.is_zero() || e == 1 {
        return Some(val.clone());
    }
    let bits = val.bits() as usize;
    let hi_bits = (bits + (e as usize) - 1) / (e as usize) + 1;
    let mut lo = BigInt::zero();
    let mut hi = BigInt::one() << hi_bits;

    while lo <= hi {
        let mid: BigInt = (&lo + &hi) >> 1usize;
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

/// Håstad's broadcast check for small public exponent `e`: combines `(c_i, n_i)`
/// via CRT and checks for an exact integer `e`-th root `m` satisfying `m^e == c_i (mod n_i)`.
pub fn hastad_crt_root_check(e: u32, congruences: &[(BigInt, BigInt)]) -> Option<BigInt> {
    if e < 2 || congruences.len() < (e as usize) {
        return None;
    }
    let mut x = BigInt::zero();
    let mut prod = BigInt::one();
    for (ci, ni) in congruences {
        if ni <= &BigInt::one() {
            return None;
        }
        let inv = mod_inv(&prod, ni)?;
        let diff = mod_norm(&(ci - &x), ni);
        let k = mod_norm(&(diff * inv), ni);
        x += k * &prod;
        prod *= ni;
    }
    let m = iroot_exact(&x, e)?;
    // Concrete verification
    for (ci, ni) in congruences {
        if m.modpow(&BigInt::from(e), ni) != mod_norm(ci, ni) {
            return None;
        }
    }
    Some(m)
}

fn poly_mul(a: &[BigInt], b: &[BigInt]) -> Vec<BigInt> {
    if a.is_empty() || b.is_empty() {
        return vec![];
    }
    let mut out = vec![BigInt::zero(); a.len() + b.len() - 1];
    for (i, ai) in a.iter().enumerate() {
        if ai.is_zero() {
            continue;
        }
        for (j, bj) in b.iter().enumerate() {
            out[i + j] += ai * bj;
        }
    }
    out
}

fn poly_pow(base: &[BigInt], exp: usize) -> Vec<BigInt> {
    let mut acc = vec![BigInt::one()];
    for _ in 0..exp {
        acc = poly_mul(&acc, base);
    }
    acc
}

fn eval_poly_int(coeffs: &[BigInt], x: &BigInt) -> BigInt {
    let mut acc = BigInt::zero();
    for c in coeffs.iter().rev() {
        acc = acc * x + c;
    }
    acc
}

fn eval_poly_mod(coeffs: &[BigInt], x: &BigInt, n: &BigInt) -> BigInt {
    let mut acc = BigInt::zero();
    for c in coeffs.iter().rev() {
        acc = mod_norm(&(acc * x + c), n);
    }
    acc
}

/// Find integer roots of `h(x) = 0` in `[-x_bound, x_bound]` using bisection on
/// monotone segments + Newton steps + small-root scan.
fn find_integer_roots_bounded(coeffs: &[BigInt], x_bound: &BigInt) -> Vec<BigInt> {
    let mut c = coeffs.to_vec();
    while c.len() > 1 && c.last().is_some_and(Zero::is_zero) {
        c.pop();
    }
    if c.len() <= 1 {
        return vec![];
    }
    let mut roots = Vec::new();
    let deg = c.len() - 1;

    // Degree 1: c[0] + c[1]*x = 0
    if deg == 1 {
        if (&c[0] % &c[1]).is_zero() {
            let r = -&c[0] / &c[1];
            if r.abs() <= *x_bound {
                roots.push(r);
            }
        }
        return roots;
    }

    // Factor out x = 0 roots
    if c[0].is_zero() {
        roots.push(BigInt::zero());
        while c.len() > 1 && c[0].is_zero() {
            c.remove(0);
        }
        if c.len() <= 1 {
            return roots;
        }
    }

    // Integer Newton-Raphson from multiple starting points across [-x_bound, x_bound]
    let deriv: Vec<BigInt> = c
        .iter()
        .enumerate()
        .skip(1)
        .map(|(i, ci)| ci * BigInt::from(i))
        .collect();

    let mut seeds = vec![
        BigInt::zero(),
        BigInt::one(),
        -BigInt::one(),
        x_bound.clone(),
        -x_bound.clone(),
        x_bound / BigInt::from(2),
        -(x_bound / BigInt::from(2)),
        x_bound / BigInt::from(4),
        -(x_bound / BigInt::from(4)),
        (x_bound * BigInt::from(3)) / BigInt::from(4),
        -((x_bound * BigInt::from(3)) / BigInt::from(4)),
    ];
    // Add 32 evenly spaced seeds
    for k in -16..=16i64 {
        seeds.push((x_bound * BigInt::from(k)) / BigInt::from(16));
    }

    for seed in seeds {
        let mut x = seed;
        for _ in 0..80 {
            let fx = eval_poly_int(&c, &x);
            if fx.is_zero() {
                if x.abs() <= *x_bound && !roots.contains(&x) {
                    roots.push(x.clone());
                }
                break;
            }
            let dfx = eval_poly_int(&deriv, &x);
            if dfx.is_zero() {
                break;
            }
            let step = &fx / &dfx;
            if step.is_zero() {
                // Check immediate neighbors
                for delta in [-1i64, 1, -2, 2] {
                    let cand = &x + BigInt::from(delta);
                    if eval_poly_int(&c, &cand).is_zero()
                        && cand.abs() <= *x_bound
                        && !roots.contains(&cand)
                    {
                        roots.push(cand);
                    }
                }
                break;
            }
            x -= step;
            if x.abs() > x_bound * BigInt::from(4) {
                break;
            }
        }
    }

    roots.sort();
    roots.dedup();
    roots
}

/// Coppersmith's univariate small-root finder (Howgrave-Graham lattice):
/// given modulus `n`, a monic polynomial `f(x) = sum monic_coeffs[i] * x^i`
/// (with `monic_coeffs.last() == 1`), root bound `x_bound`, and multiplicity `m`,
/// returns all verified roots `x0` in `[-x_bound, x_bound]` with `f(x0) == 0 (mod n)`.
pub fn coppersmith_small_root(
    n: &BigInt,
    monic_coeffs: &[BigInt],
    x_bound: &BigInt,
    m: usize,
) -> Vec<BigInt> {
    let mut ops = u64::MAX;
    coppersmith_small_root_with_budget(n, monic_coeffs, x_bound, m, 200_000, &mut ops, None)
}

/// Budget- and deadline-bounded variant of [`coppersmith_small_root`].
/// Enforces `max_swaps`, `max_ops`, and optional wall-clock `deadline` inside LLL
/// reduction (including high-precision/exact GSO fallback), returning `vec![]`
/// cleanly on exhaustion without hanging.
pub fn coppersmith_small_root_with_budget(
    n: &BigInt,
    monic_coeffs: &[BigInt],
    x_bound: &BigInt,
    m: usize,
    max_swaps: usize,
    max_ops: &mut u64,
    deadline: Option<std::time::Instant>,
) -> Vec<BigInt> {
    if n <= &BigInt::one() || monic_coeffs.len() < 2 || x_bound.is_negative() || m == 0 {
        return vec![];
    }
    if x_bound.is_zero() {
        return if eval_poly_mod(monic_coeffs, &BigInt::zero(), n).is_zero() {
            vec![BigInt::zero()]
        } else {
            vec![]
        };
    }
    if *max_ops == 0 || deadline.is_some_and(|dl| std::time::Instant::now() >= dl) {
        return vec![];
    }
    let d = monic_coeffs.len() - 1;
    let t = (m * d).min(6);
    let dim = m * d + t;
    if dim > 48 {
        return vec![];
    }

    // Precompute X^k for k = 0..dim
    let mut x_pows = Vec::with_capacity(dim);
    let mut cur = BigInt::one();
    for _ in 0..dim {
        x_pows.push(cur.clone());
        cur *= x_bound;
    }

    // Build shift polynomials:
    // g_{i,j}(X) = N^(m-i) * X^j * f(X)^i  for i in 0..m, j in 0..d
    // h_j(X)     = X^j * f(X)^m            for j in 0..t
    let mut basis: Vec<Vec<BigInt>> = Vec::with_capacity(dim);
    for i in 0..m {
        let f_i = poly_pow(monic_coeffs, i);
        let n_pow = n.pow((m - i) as u32);
        for j in 0..d {
            let mut row = vec![BigInt::zero(); dim];
            for (k, ck) in f_i.iter().enumerate() {
                if k + j < dim {
                    row[k + j] = ck * &n_pow * &x_pows[k + j];
                }
            }
            basis.push(row);
        }
    }
    let f_m = poly_pow(monic_coeffs, m);
    for j in 0..t {
        let mut row = vec![BigInt::zero(); dim];
        for (k, ck) in f_m.iter().enumerate() {
            if k + j < dim {
                row[k + j] = ck * &x_pows[k + j];
            }
        }
        basis.push(row);
    }

    let (reduced, _, budget_hit) =
        lll_reduce_with_transform_budget_deadline(&basis, 0.99, max_swaps, max_ops, deadline);
    if budget_hit {
        return vec![];
    }
    let mut verified = Vec::new();
    for row in reduced.iter().take(4) {
        if deadline.is_some_and(|dl| std::time::Instant::now() >= dl) {
            break;
        }
        // Unscale by X^k to recover h(x)
        let mut poly = Vec::with_capacity(dim);
        let mut valid = true;
        for (k, entry) in row.iter().enumerate() {
            if x_pows[k].is_zero() {
                valid = false;
                break;
            }
            if (entry % &x_pows[k]).is_zero() {
                poly.push(entry / &x_pows[k]);
            } else {
                valid = false;
                break;
            }
        }
        if !valid {
            continue;
        }
        for r in find_integer_roots_bounded(&poly, x_bound) {
            if eval_poly_mod(monic_coeffs, &r, n).is_zero() && !verified.contains(&r) {
                verified.push(r);
            }
        }
    }
    verified
}

/// Coppersmith/Howgrave-Graham small-root finder for a root modulo an unknown
/// factor `p | n` (e.g. partial RSA prime bits), with explicit lattice parameters.
///
/// `monic_coeffs` must describe a monic polynomial `f(x)` that has a small root
/// `x0` modulo the unknown factor `p | n`. Returns candidate integer roots
/// `x0` in `[-x_bound, x_bound]`; the caller must independently verify how the
/// root maps back to a divisor of `n`.
pub fn coppersmith_factor_roots(
    n: &BigInt,
    monic_coeffs: &[BigInt],
    x_bound: &BigInt,
    m: usize,
    t: usize,
) -> Vec<BigInt> {
    if n <= &BigInt::one() || monic_coeffs.len() < 2 || x_bound.is_negative() || m == 0 {
        return vec![];
    }
    if x_bound.is_zero() {
        return if monic_coeffs[0].gcd(n) > BigInt::one() {
            vec![BigInt::zero()]
        } else {
            vec![]
        };
    }
    let d = monic_coeffs.len() - 1;
    let dim = m * d + t;
    if dim == 0 || dim > 48 {
        return vec![];
    }

    let mut x_pows = Vec::with_capacity(dim);
    let mut cur = BigInt::one();
    for _ in 0..dim {
        x_pows.push(cur.clone());
        cur *= x_bound;
    }

    let mut basis: Vec<Vec<BigInt>> = Vec::with_capacity(dim);
    for i in 0..m {
        let f_i = poly_pow(monic_coeffs, i);
        let n_pow = n.pow((m - i) as u32);
        for j in 0..d {
            let mut row = vec![BigInt::zero(); dim];
            for (k, ck) in f_i.iter().enumerate() {
                if k + j < dim {
                    row[k + j] = ck * &n_pow * &x_pows[k + j];
                }
            }
            basis.push(row);
        }
    }
    let f_m = poly_pow(monic_coeffs, m);
    for j in 0..t {
        let mut row = vec![BigInt::zero(); dim];
        for (k, ck) in f_m.iter().enumerate() {
            if k + j < dim {
                row[k + j] = ck * &x_pows[k + j];
            }
        }
        basis.push(row);
    }

    let reduced = lll_reduce(&basis, 0.99);
    let mut verified = Vec::new();
    for row in reduced.iter().take(8) {
        let mut poly = Vec::with_capacity(dim);
        let mut valid = true;
        for (k, entry) in row.iter().enumerate() {
            if x_pows[k].is_zero() || !(entry % &x_pows[k]).is_zero() {
                valid = false;
                break;
            }
            poly.push(entry / &x_pows[k]);
        }
        if !valid {
            continue;
        }
        for r in find_integer_roots_bounded(&poly, x_bound) {
            if !verified.contains(&r) {
                verified.push(r);
            }
        }
    }
    verified
}

// ---------------------------------------------------------------------------
// Additional deterministic factoring / key-recovery primitives
// ---------------------------------------------------------------------------

fn verify_factor_pair(n: &BigInt, p: BigInt) -> Option<(BigInt, BigInt)> {
    if p > BigInt::one() && &p < n && (n % &p).is_zero() {
        let q = n / &p;
        if q > BigInt::one() && &p * &q == *n {
            return if p <= q { Some((p, q)) } else { Some((q, p)) };
        }
    }
    None
}

fn sieve_primes(limit: u64) -> Vec<u64> {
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

/// Recover RSA factors deterministically from a private exponent `d` using
/// Miller's square-root-of-1 splitting with fixed bases.
pub fn factor_from_private_exponent(n: &BigInt, e: &BigInt, d: &BigInt) -> Option<(BigInt, BigInt)> {
    if n <= &BigInt::one() || d <= &BigInt::zero() {
        return None;
    }
    let t = e * d - BigInt::one();
    if !t.is_positive() {
        return None;
    }
    let mut r = t.clone();
    let mut s = 0u32;
    while r.is_even() {
        r >>= 1usize;
        s += 1;
    }
    for base in [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        let a = BigInt::from(base);
        let g = a.gcd(n);
        if g > BigInt::one() && &g < n {
            return verify_factor_pair(n, g);
        }
        let mut x = a.modpow(&r, n);
        if x == BigInt::one() || x == n - BigInt::one() {
            continue;
        }
        for _ in 0..s {
            let y = (&x * &x) % n;
            if y == BigInt::one() {
                if x != BigInt::one() && x != n - BigInt::one() {
                    let g = (&x - BigInt::one()).gcd(n);
                    if let Some(pair) = verify_factor_pair(n, g) {
                        return Some(pair);
                    }
                }
                break;
            }
            if y == n - BigInt::one() {
                break;
            }
            x = y;
        }
    }
    None
}

/// Recover a factor from a CRT exponent `dp` or `dq` (with `e*dp == 1 mod p-1`)
/// using fixed bases: `gcd(a^(e*dp-1) - 1, n)` exposes the corresponding prime.
pub fn factor_from_crt_exponent(n: &BigInt, e: &BigInt, crt_exp: &BigInt) -> Option<(BigInt, BigInt)> {
    if n <= &BigInt::one() || crt_exp <= &BigInt::zero() {
        return None;
    }
    let t = e * crt_exp - BigInt::one();
    if !t.is_positive() {
        return None;
    }
    for base in [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        let a = BigInt::from(base);
        let g0 = a.gcd(n);
        if g0 > BigInt::one() && &g0 < n {
            return verify_factor_pair(n, g0);
        }
        let x = a.modpow(&t, n);
        let g = (&x - BigInt::one()).gcd(n);
        if g > BigInt::one() && &g < n {
            return verify_factor_pair(n, g);
        }
    }
    None
}

/// Bellcore CRT fault attack: given a faulty signature `s_faulty` over message
/// `m` (or hash representative), `gcd(s_faulty^e - m, n)` exposes the prime
/// whose CRT branch was not faulted.
pub fn bellcore_fault_factor(
    n: &BigInt,
    e: &BigInt,
    faulty_s: &BigInt,
    message: &BigInt,
) -> Option<(BigInt, BigInt)> {
    if n <= &BigInt::one() || e <= &BigInt::one() {
        return None;
    }
    let v = faulty_s.modpow(e, n) - mod_norm(message, n);
    let g = v.gcd(n);
    if g > BigInt::one() && &g < n {
        return verify_factor_pair(n, g);
    }
    None
}

/// Detect the exact ROCA/Infineon RSALib residue condition modulo the primorial
/// `M = prod_{p <= 47} p`: returns `true` iff `n mod M` lies in the subgroup
/// generated by `65537` in `(Z/MZ)^*`.
///
/// Checked exactly via per-prime discrete logarithms and generalized CRT
/// consistency across the odd prime factors of `M` (works identically for all
/// RSA modulus sizes, zero false negatives across the entire order
/// `ord_M(65537) = 637_560`, false-positive rate `~7.5e-12`).
/// This is a heuristic policy warning only.
pub fn roca_fingerprint(n: &BigInt) -> bool {
    if n <= &BigInt::one() || n.is_even() {
        return false;
    }
    let odd_primes = [3u64, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47];
    let mut a_acc: u128 = 0;
    let mut o_acc: u128 = 1;
    let mut m = BigInt::from(2u64);

    for &p in &odd_primes {
        m *= BigInt::from(p);
        let p_u = p;
        let g = 65537u64 % p_u;
        let target = (n % BigInt::from(p_u)).to_u64().unwrap_or(0);
        if target == 0 || g == 0 {
            return false;
        }
        // Compute ord_p(g) and discrete log a_p such that g^{a_p} == target (mod p)
        let mut cur = 1u64;
        let mut order: u64 = 0;
        let mut found_a: Option<u64> = None;
        for step in 0..p_u {
            if cur == target && found_a.is_none() {
                found_a = Some(step);
            }
            if step > 0 && cur == 1 {
                order = step;
                break;
            }
            cur = (cur * g) % p_u;
        }
        let Some(a_p) = found_a else {
            return false;
        };
        if order == 0 {
            return false;
        }
        // Merge a == a_acc (mod o_acc) and a == a_p (mod order) via generalized CRT
        let o_p = order as u128;
        let a_p_u = a_p as u128;
        let g_d = Integer::gcd(&o_acc, &o_p);
        if a_acc % g_d != a_p_u % g_d {
            return false;
        }
        let m_step = o_p / g_d;
        if m_step > 1 {
            let rhs = ((a_p_u as i128 - a_acc as i128) / (g_d as i128))
                .rem_euclid(m_step as i128) as u128;
            let step_mod = (o_acc / g_d) % m_step;
            let eg = (step_mod as i128).extended_gcd(&(m_step as i128));
            if eg.gcd != 1 {
                return false;
            }
            let inv = eg.x.rem_euclid(m_step as i128) as u128;
            let k = (rhs * inv) % m_step;
            let new_o = o_acc * m_step;
            a_acc = (a_acc + o_acc * k) % new_o;
            o_acc = new_o;
        }
    }

    // Final exact verification modulo M.
    BigInt::from(65537u64).modpow(&BigInt::from(a_acc), &m) == (n % &m)
}

// ---------------------------------------------------------------------------
// Related-message (Franklin-Reiter) polynomial root extraction
// ---------------------------------------------------------------------------

fn poly_trim(p: &mut Vec<BigInt>, n: &BigInt) {
    for c in p.iter_mut() {
        *c = mod_norm(c, n);
    }
    while p.len() > 1 && p.last().is_some_and(Zero::is_zero) {
        p.pop();
    }
}


/// Compute `gcd(f, g)` over `Z_n[x]` assuming leading coefficients are
/// invertible modulo `n`. Returns `Err(Some(factor))` when an inversion exposes
/// a non-trivial factor of `n`.
fn poly_gcd_mod(
    f: &[BigInt],
    g: &[BigInt],
    n: &BigInt,
) -> Result<Vec<BigInt>, Option<(BigInt, BigInt)>> {
    let mut a = f.to_vec();
    let mut b = g.to_vec();
    poly_trim(&mut a, n);
    poly_trim(&mut b, n);
    if a.len() < b.len() {
        std::mem::swap(&mut a, &mut b);
    }
    while !(b.len() == 1 && b[0].is_zero()) {
        let Some(lc) = b.last() else {
            return Err(None);
        };
        let Some(lc_inv) = mod_inv(lc, n) else {
            let g = lc.gcd(n);
            return Err(verify_factor_pair(n, g));
        };
        let mut r = a.clone();
        while r.len() >= b.len() && !(r.len() == 1 && r[0].is_zero()) {
            let Some(r_last) = r.last() else {
                break;
            };
            let shift = r.len() - b.len();
            let lead = mod_norm(r_last, n);
            let q = mod_norm(&(lead * &lc_inv), n);
            if q.is_zero() {
                break;
            }
            for (i, bi) in b.iter().enumerate() {
                r[shift + i] = mod_norm(&(&r[shift + i] - &q * bi), n);
            }
            poly_trim(&mut r, n);
        }
        a = b;
        b = r;
    }
    Ok(a)
}

pub enum RelatedMessageResult {
    Message(BigInt),
    Factor(BigInt, BigInt),
}

/// Franklin-Reiter related-message attack: given `c1 = m^e mod n` and
/// `c2 = (m + delta)^e mod n`, recovers `m` (or a factor of `n` if a leading
/// coefficient is non-invertible).
pub fn franklin_reiter_related(
    n: &BigInt,
    e: u32,
    c1: &BigInt,
    c2: &BigInt,
    delta: &BigInt,
) -> Option<RelatedMessageResult> {
    if e < 2 || e > 16 || n <= &BigInt::one() {
        return None;
    }
    let mut f = vec![BigInt::zero(); e as usize + 1];
    f[0] = mod_norm(&(-c1), n);
    f[e as usize] = BigInt::one();

    // g(x) = (x + delta)^e - c2
    let mut g = vec![BigInt::zero(); e as usize + 1];
    let mut binom = BigInt::one();
    for i in 0..=e as usize {
        // C(e, i) * delta^(e-i)
        let coeff = &binom * delta.pow((e as usize - i) as u32);
        g[i] = mod_norm(&coeff, n);
        if i < e as usize {
            binom = binom * BigInt::from(e as usize - i) / BigInt::from(i + 1);
        }
    }
    g[0] = mod_norm(&(&g[0] - c2), n);

    let h = match poly_gcd_mod(&f, &g, n) {
        Ok(h) => h,
        Err(Some((p, q))) => return Some(RelatedMessageResult::Factor(p, q)),
        Err(None) => return None,
    };
    if h.len() == 2 {
        let Some(lc_inv) = mod_inv(&h[1], n) else { return None };
        let root = mod_norm(&(-&h[0] * lc_inv), n);
        if root.modpow(&BigInt::from(e), n) == mod_norm(c1, n)
            && (&root + mod_norm(delta, n)).modpow(&BigInt::from(e), n)
                == mod_norm(c2, n)
        {
            return Some(RelatedMessageResult::Message(root));
        }
    }
    None
}

// ---------------------------------------------------------------------------
// SQUFOF (Shanks square forms factorization) for 64-bit moduli
// ---------------------------------------------------------------------------

fn isqrt_u64(x: u64) -> u64 {
    let mut r = (x as f64).sqrt() as u64;
    while r > 0 && r * r > x {
        r -= 1;
    }
    while (r as u128 + 1) * (r as u128 + 1) <= x as u128 {
        r += 1;
    }
    r
}

fn squfof_u64(n: u64, max_ops: &mut u64) -> Option<u64> {
    if n < 4 || n % 2 == 0 {
        return None;
    }
    let s = isqrt_u64(n);
    if s * s == n {
        return Some(s);
    }
    const MULT: [u64; 15] = [
        1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385,
    ];
    for &k in &MULT {
        let Some(d_val) = k.checked_mul(n) else {
            continue;
        };
        let po = isqrt_u64(d_val);
        let mut pprev = po;
        let mut p = po;
        let mut qprev: u64 = 1;
        let Some(mut q) = d_val.checked_sub(po.checked_mul(po)?) else {
            continue;
        };
        if q == 0 {
            return Some(po);
        }
        let l = 2 * isqrt_u64(2 * isqrt_u64(d_val));
        let b_bound = 3 * l;
        let mut i: u64 = 2;
        let mut phase1_ok = false;
        let mut r_sq: u64 = 0;
        while i < b_bound {
            if *max_ops == 0 {
                return None;
            }
            *max_ops -= 1;
            let b = (po + p) / q;
            let Some(new_p) = b.checked_mul(q).and_then(|x| x.checked_sub(p)) else {
                break;
            };
            p = new_p;
            let qold = q;
            let delta = pprev as i128 - p as i128;
            let next_q = qprev as i128 + b as i128 * delta;
            if next_q <= 0 || next_q > u64::MAX as i128 {
                break;
            }
            q = next_q as u64;
            if i % 2 == 0 {
                let r = isqrt_u64(q);
                if r.checked_mul(r) == Some(q) {
                    r_sq = r;
                    phase1_ok = true;
                    break;
                }
            }
            qprev = qold;
            pprev = p;
            i += 1;
        }
        if !phase1_ok || r_sq == 0 {
            continue;
        }
        // Phase 2 reverse cycle.
        let Some(b0_u) = (po as i128 - p as i128)
            .checked_div(r_sq as i128)
            .filter(|v| *v >= 0)
        else {
            continue;
        };
        let b0 = b0_u as u64;
        let Some(mut pprev2) = b0.checked_mul(r_sq).and_then(|x| x.checked_add(p)) else {
            continue;
        };
        let mut p2 = pprev2;
        let mut qprev2 = r_sq;
        let Some(diff2) = d_val.checked_sub(pprev2.checked_mul(pprev2)?) else {
            continue;
        };
        let mut q2 = diff2 / qprev2;
        for _ in 0..b_bound.saturating_mul(2) {
            if *max_ops == 0 {
                return None;
            }
            *max_ops -= 1;
            if q2 == 0 {
                break;
            }
            let b2 = (po + p2) / q2;
            let Some(new_p2) = b2.checked_mul(q2).and_then(|x| x.checked_sub(p2)) else {
                break;
            };
            pprev2 = p2;
            p2 = new_p2;
            let qold = q2;
            let delta2 = pprev2 as i128 - p2 as i128;
            let next_q2 = qprev2 as i128 + b2 as i128 * delta2;
            if next_q2 <= 0 || next_q2 > u64::MAX as i128 {
                break;
            }
            q2 = next_q2 as u64;
            qprev2 = qold;
            if p2 == pprev2 {
                let g = n.gcd(&qprev2);
                if g > 1 && g < n {
                    return Some(g);
                }
                break;
            }
        }
    }
    None
}

/// Deterministic SQUFOF factoring for moduli that fit in 64 bits.
/// Returns sorted verified factors `(p, q)` with `p*q == n`.
pub fn squfof_factor(n: &BigInt, max_ops: &mut u64) -> Option<(BigInt, BigInt)> {
    if n <= &BigInt::one() || n.is_even() {
        return None;
    }
    let n_u64 = n.to_u64()?;
    let g = squfof_u64(n_u64, max_ops)?;
    if g <= 1 || g >= n_u64 || n_u64 % g != 0 {
        return None;
    }
    let h = n_u64 / g;
    verify_factor_pair(n, BigInt::from(g)).filter(|_| {
        let gb = BigInt::from(g);
        let hb = BigInt::from(h);
        gb > BigInt::one() && hb > BigInt::one() && &gb * &hb == *n
    })
}

// ---------------------------------------------------------------------------
// CFRAC (continued fraction factorization) with deterministic budget
// ---------------------------------------------------------------------------

struct CfracRelation {
    p_mod: BigInt,
    signed_d: BigInt,
}

/// Deterministic continued-fraction factorization (CFRAC) over a fixed factor
/// base. Returns independently verified factors `(p, q)` with `p*q == n`.
pub fn cfrac_factor(n: &BigInt, max_ops: &mut u64) -> Option<(BigInt, BigInt)> {
    if n <= &BigInt::one() || n.is_even() {
        return None;
    }
    let root = n.sqrt();
    if &root * &root == *n {
        return verify_factor_pair(n, root);
    }
    let a0 = root;
    // Fixed deterministic factor base primes <= 2000.
    let primes = sieve_primes(2000);
    let base_len = primes.len();
    let mut relations: Vec<CfracRelation> = Vec::new();
    let mut basis: BTreeMap<usize, (Vec<bool>, BTreeSet<usize>)> = BTreeMap::new();
    let mut m = BigInt::zero();
    let mut d = BigInt::one();
    let mut a = a0.clone();
    let mut p_prev2 = BigInt::zero();
    let mut p_prev1 = BigInt::one();
    let max_steps = 20_000u64;
    for step in 0..max_steps {
        if *max_ops == 0 {
            return None;
        }
        *max_ops -= 1;
        let p_i = &a * &p_prev1 + &p_prev2;
        // Compute next multiple/sqrt state: m' = d*a - m, d' = (n - m'^2)/d
        let m_next = &d * &a - &m;
        let d_next = (n - &m_next * &m_next) / &d;
        if d_next <= BigInt::zero() {
            return None;
        }
        // Convergent p_i satisfies p_i^2 ≡ (-1)^(step+1) * d_next (mod n).
        let sign_negative = step % 2 == 0;
        let abs_d = d_next.abs();
        let mut rem = abs_d.clone();
        let mut parity = vec![false; base_len + 1];
        if sign_negative {
            parity[0] = true;
        }
        let mut smooth = true;
        for (idx, &pr) in primes.iter().enumerate() {
            if *max_ops == 0 {
                return None;
            }
            *max_ops -= 1;
            let pr_big = BigInt::from(pr);
            let mut cnt = 0u32;
            while (&rem % &pr_big).is_zero() {
                rem /= &pr_big;
                cnt += 1;
                if *max_ops == 0 {
                    return None;
                }
                *max_ops -= 1;
            }
            if cnt % 2 == 1 {
                parity[idx + 1] = true;
            }
            if rem.is_one() {
                break;
            }
        }
        if !rem.is_one() {
            smooth = false;
        }
        // Advance continued fraction state.
        m = m_next;
        d = d_next;
        a = (&a0 + &m) / &d;
        p_prev2 = p_prev1;
        p_prev1 = p_i.clone();
        if !smooth {
            continue;
        }
        let rel_idx = relations.len();
        let signed_d = if sign_negative {
            -abs_d
        } else {
            abs_d
        };
        relations.push(CfracRelation {
            p_mod: mod_norm(&p_i, n),
            signed_d,
        });

        // Insert into GF(2) elimination basis.
        let mut row = parity;
        let mut combo: BTreeSet<usize> = BTreeSet::new();
        combo.insert(rel_idx);
        let dependency = loop {
            let pivot = match row.iter().position(|&b| b) {
                Some(p) => p,
                None => break Some(combo.clone()),
            };
            if let Some((basis_row, basis_combo)) = basis.get(&pivot) {
                for (r, br) in row.iter_mut().zip(basis_row.iter()) {
                    if *br {
                        *r = !*r;
                    }
                }
                for &idx in basis_combo {
                    if !combo.remove(&idx) {
                        combo.insert(idx);
                    }
                }
            } else {
                basis.insert(pivot, (row, combo));
                break None;
            }
        };
        if let Some(sel) = dependency {
            let mut x = BigInt::one();
            let mut prod = BigInt::one();
            for idx in sel {
                if let Some(rel) = relations.get(idx) {
                    x = (&x * &rel.p_mod) % n;
                    prod *= &rel.signed_d;
                }
            }
            if prod.is_negative() {
                continue;
            }
            let y = prod.sqrt();
            if &y * &y != prod {
                continue;
            }
            let y_mod = mod_norm(&y, n);
            for diff in [mod_norm(&(&x - &y_mod), n), mod_norm(&(&x + &y_mod), n)] {
                let g = diff.gcd(n);
                if g > BigInt::one() && &g < n {
                    if let Some(pair) = verify_factor_pair(n, g) {
                        return Some(pair);
                    }
                }
            }
        }
    }
    None
}

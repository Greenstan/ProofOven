use crate::lll::lll_reduce;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};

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
        x_bound / 2,
        -(x_bound / 2),
        x_bound / 4,
        -(x_bound / 4),
        (x_bound * 3) / 4,
        -((x_bound * 3) / 4),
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
    if n <= &BigInt::one() || monic_coeffs.len() < 2 || x_bound.is_negative() || m == 0 {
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

    let reduced = lll_reduce(&basis, 0.99);
    let mut verified = Vec::new();
    for row in reduced.iter().take(4) {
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

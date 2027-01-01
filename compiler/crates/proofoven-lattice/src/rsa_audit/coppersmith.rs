use super::common::mod_norm;
use crate::lll::{lll_reduce, lll_reduce_with_transform_budget_deadline};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};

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

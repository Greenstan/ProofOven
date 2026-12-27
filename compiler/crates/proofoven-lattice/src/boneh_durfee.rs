//! Boneh–Durfee small-private-exponent RSA attack (`d < N^0.292`) via the
//! Herrmann–May bivariate modular polynomial construction and a pure-Rust
//! high-precision LLL implementation.
//!
//! The lattice is built from shifts of `f(x,y) = 1 + x*(N + 1 + y)` modulo the
//! public exponent `e`, using the substitution `u = x*y + 1` so shifts stay
//! linear in `u` and `x`. The homogeneous degree-1 sublattice yields a short
//! integer relation `a*u + b*x = 0` at the root `(u0,x0)`; since
//! `u0/x0 = y0 + 1/x0 = -(p+q) + 1/k`, the integer `y0 = -(p+q)` is recovered
//! as the nearest integer to `-b/a`, and every candidate factorization is
//! independently verified (`p*q == n`, `e*d == 1 mod lcm(p-1,q-1)`).

use crate::rsa_audit::RsaFactorsWitness;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};
use std::collections::BTreeMap;

type Mono = (usize, usize, usize); // (u_pow, x_pow, y_pow)
type UPoly = BTreeMap<Mono, BigInt>;

fn upoly_add_term(p: &mut UPoly, m: Mono, c: BigInt) {
    if c.is_zero() {
        return;
    }
    let e = p.entry(m).or_insert_with(BigInt::zero);
    *e += c;
    if e.is_zero() {
        p.remove(&m);
    }
}

fn pow_f(base: &BigInt, exp: usize) -> BigInt {
    base.pow(exp as u32)
}

/// Expand `(u + A*x)^k * mult * x^i * y^j` in variables (u,x,y).
fn shift_poly(a: &BigInt, k: usize, x_shift: usize, y_shift: usize, mult: &BigInt) -> UPoly {
    let mut out = UPoly::new();
    let mut binom = BigInt::one();
    for t in 0..=k {
        let xp = (k - t) + x_shift;
        let coeff = &binom * &pow_f(a, k - t) * mult;
        upoly_add_term(&mut out, (t, xp, y_shift), coeff);
        if t < k {
            binom = binom * BigInt::from(k - t) / BigInt::from(t + 1);
        }
    }
    out
}

/// Evaluate monomial `u^a x^b y^c` at `u = X*Y+1, x = X, y = Y`.
fn mono_eval(m: Mono, x_bound: &BigInt, y_bound: &BigInt, u_bound: &BigInt) -> BigInt {
    pow_f(u_bound, m.0) * pow_f(x_bound, m.1) * pow_f(y_bound, m.2)
}

// ---------------------------------------------------------------------------
// Higher-precision fixed-point LLL for lattices with large dynamic range
// ---------------------------------------------------------------------------

const HP_PREC: u32 = 320;

fn hp_fdot(a: &[BigInt], b: &[BigInt], prec: u32) -> BigInt {
    let mut sum = BigInt::zero();
    for (x, y) in a.iter().zip(b.iter()) {
        if !x.is_zero() && !y.is_zero() {
            sum += x * y;
        }
    }
    sum >> prec
}

fn hp_fdiv(a: &BigInt, b: &BigInt, prec: u32) -> BigInt {
    if b.is_zero() {
        return BigInt::zero();
    }
    let num = a << prec;
    if b.is_negative() {
        -(num / (-b))
    } else {
        num / b
    }
}

fn hp_fmul(a: &BigInt, b: &BigInt, prec: u32) -> BigInt {
    (a * b) >> prec
}

fn hp_round_scaled(v: &BigInt, prec: u32) -> BigInt {
    let scale = BigInt::one() << prec;
    let half = BigInt::one() << (prec - 1);
    if v.is_negative() {
        -((-v + &half) / &scale)
    } else {
        (v + &half) / &scale
    }
}

fn hp_update_gso_row(
    i: usize,
    bf: &[Vec<BigInt>],
    mu: &mut [Vec<BigInt>],
    b_star: &mut [Vec<BigInt>],
    norm_sq: &mut [BigInt],
    prec: u32,
) {
    b_star[i].clone_from(&bf[i]);
    for j in 0..i {
        let denom = &norm_sq[j];
        let dot = hp_fdot(&bf[i], &b_star[j], prec);
        let mij = hp_fdiv(&dot, denom, prec);
        mu[i][j] = mij.clone();
        if !mij.is_zero() {
            for l in 0..bf[i].len() {
                let proj = hp_fmul(&mij, &b_star[j][l], prec);
                b_star[i][l] -= proj;
            }
        }
    }
    norm_sq[i] = hp_fdot(&b_star[i], &b_star[i], prec);
}

fn lll_reduce_hp(basis: &[Vec<BigInt>], delta_num: i64, delta_den: i64) -> Vec<Vec<BigInt>> {
    let prec = HP_PREC;
    let scale = BigInt::one() << prec;
    let delta_fixed = (BigInt::from(delta_num) * &scale) / BigInt::from(delta_den);
    let eps = BigInt::one() << (prec.saturating_sub(16));

    let mut b: Vec<Vec<BigInt>> = basis.to_vec();
    let n = b.len();
    if n <= 1 {
        return b;
    }
    let d = b.first().map_or(0, Vec::len);
    let mut bf: Vec<Vec<BigInt>> = b
        .iter()
        .map(|row| row.iter().map(|x| x << prec).collect())
        .collect();
    let mut mu = vec![vec![BigInt::zero(); n]; n];
    let mut b_star = vec![vec![BigInt::zero(); d]; n];
    let mut norm_sq = vec![BigInt::zero(); n];
    let mut valid_gso: usize = 0;
    let mut swaps = 0usize;
    let max_swaps = 500_000usize;

    let ensure = |upto: usize,
                  valid: &mut usize,
                  bf: &[Vec<BigInt>],
                  mu: &mut [Vec<BigInt>],
                  b_star: &mut [Vec<BigInt>],
                  norm_sq: &mut [BigInt]| {
        while *valid <= upto && *valid < n {
            hp_update_gso_row(*valid, bf, mu, b_star, norm_sq, prec);
            *valid += 1;
        }
    };

    let mut k = 1usize;
    while k < n && swaps < max_swaps {
        ensure(k, &mut valid_gso, &bf, &mut mu, &mut b_star, &mut norm_sq);

        for j in (0..k).rev() {
            let q = hp_round_scaled(&mu[k][j], prec);
            if q.is_zero() {
                continue;
            }
            let row_j = bf[j].clone();
            for l in 0..d {
                bf[k][l] -= &q * &row_j[l];
            }
            let exact_j = b[j].clone();
            for l in 0..d {
                b[k][l] -= &q * &exact_j[l];
            }
            let q_fixed = &q << prec;
            mu[k][j] -= &q_fixed;
            for l in 0..j {
                let adj = hp_fmul(&q_fixed, &mu[j][l], prec);
                mu[k][l] -= adj;
            }
        }

        let mu_km1_sq = hp_fmul(&mu[k][k - 1], &mu[k][k - 1], prec);
        let factor = &delta_fixed - &mu_km1_sq;
        let rhs = hp_fmul(&factor, &norm_sq[k - 1], prec);
        if &norm_sq[k] + &eps >= rhs
            || (norm_sq[k - 1].is_zero() && norm_sq[k].is_zero())
        {
            k += 1;
        } else {
            b.swap(k, k - 1);
            bf.swap(k, k - 1);
            swaps += 1;
            if valid_gso > k - 1 {
                valid_gso = k - 1;
            }
            if k > 1 {
                k -= 1;
            }
        }
    }

    // Exact final size-reduction pass.
    for i in 1..n {
        for j in (0..i).rev() {
            let denom = crate::lll::vec_norm_sq(&b[j]);
            if denom.is_zero() {
                continue;
            }
            let dot: BigInt = b[i].iter().zip(&b[j]).map(|(x, y)| x * y).sum();
            let twice_dot = &dot * 2i32;
            if twice_dot.abs() > denom {
                let q = if dot.is_negative() {
                    (&twice_dot - &denom) / (&denom * 2i32)
                } else {
                    (&twice_dot + &denom) / (&denom * 2i32)
                };
                if !q.is_zero() {
                    let row_j = b[j].clone();
                    for l in 0..d {
                        b[i][l] -= &q * &row_j[l];
                    }
                }
            }
        }
    }
    b
}

fn round_div_nearest(num: &BigInt, den: &BigInt) -> Option<BigInt> {
    if den.is_zero() {
        return None;
    }
    let (n, d) = if den.is_negative() {
        (-num, -den)
    } else {
        (num.clone(), den.clone())
    };
    let half: BigInt = &d / BigInt::from(2);
    if n.is_negative() {
        Some(-((-n + half) / d))
    } else {
        Some((n + half) / d)
    }
}

/// Given a linear polynomial `a*u + b*x` that vanishes at the Boneh–Durfee
/// root, recover `y0 = -(p+q)` as the nearest integer to `-b/a` (since
/// `u0/x0 = y0 + 1/x0`) and verify the resulting RSA factorization.
fn factor_from_linear_relation(
    a: &BigInt,
    b: &BigInt,
    n: &BigInt,
    e: &BigInt,
) -> Option<RsaFactorsWitness> {
    if a.is_zero() {
        return None;
    }
    let y_est = round_div_nearest(&(-b), a)?;
    for delta in [0i32, -1, 1] {
        let y0 = &y_est + BigInt::from(delta);
        if y0 >= BigInt::zero() {
            continue;
        }
        let s = -y0; // p + q
        if s <= BigInt::zero() {
            continue;
        }
        let disc = &s * &s - BigInt::from(4) * n;
        if disc.is_negative() {
            continue;
        }
        let root = disc.sqrt();
        if &root * &root != disc {
            continue;
        }
        if (&s + &root) % 2u32 != BigInt::zero() {
            continue;
        }
        let p = (&s + &root) / 2u32;
        let q = (&s - &root) / 2u32;
        if p > BigInt::one() && q > BigInt::one() && &p * &q == *n {
            let phi = (&p - BigInt::one()) * (&q - BigInt::one());
            let eg = e.extended_gcd(&phi);
            if !eg.gcd.is_one() {
                continue;
            }
            let mut d = eg.x % &phi;
            if d.is_negative() {
                d += &phi;
            }
            return Some(RsaFactorsWitness { p, q, d });
        }
    }
    None
}

/// Attempt a Boneh–Durfee attack for `d < N^delta` using lattice parameters
/// `(m, t)`. Returns independently verified RSA factors.
pub fn boneh_durfee_factor(
    n: &BigInt,
    e: &BigInt,
    delta: f64,
    m: usize,
    t: usize,
    max_ops: &mut u64,
) -> Option<RsaFactorsWitness> {
    if n <= &BigInt::one() || e <= &BigInt::one() || delta <= 0.0 || m == 0 {
        return None;
    }
    let x_bits = ((e.bits() as f64) * delta).ceil() as usize;
    let x_bound = BigInt::one() << x_bits.max(1);
    let y_bits = ((n.bits() + 1) / 2) as usize + 2;
    let y_bound = BigInt::one() << y_bits.min(2048);
    let a_coeff = n + BigInt::one();
    let u_bound = &x_bound * &y_bound + BigInt::one();

    let mut shifts: Vec<UPoly> = Vec::new();
    for k in 0..=m {
        let mult = pow_f(e, m - k);
        for i in 0..=(m - k) {
            shifts.push(shift_poly(&a_coeff, k, i, 0, &mult));
        }
    }
    if t > 0 {
        for j in 1..=t {
            let start = (m / t) * j;
            for k in start..=m {
                let mult = pow_f(e, m - k);
                shifts.push(shift_poly(&a_coeff, k, 0, j, &mult));
            }
        }
    }

    let mut monos: Vec<Mono> = Vec::new();
    for sh in &shifts {
        for mkey in sh.keys() {
            if !monos.contains(mkey) {
                monos.push(*mkey);
            }
        }
    }
    monos.sort();
    let rows = shifts.len();
    let cols = monos.len();
    if rows == 0 || cols == 0 || cols > 160 {
        return None;
    }
    let estimated = (rows as u64)
        .saturating_mul(cols as u64)
        .saturating_mul((cols as u64).max(1))
        .saturating_mul(2);
    if *max_ops < estimated {
        return None;
    }
    *max_ops -= estimated;

    let mut basis: Vec<Vec<BigInt>> = vec![vec![BigInt::zero(); cols]; rows];
    for (r, sh) in shifts.iter().enumerate() {
        for (mkey, coeff) in sh {
            if let Some(c) = monos.iter().position(|x| x == mkey) {
                basis[r][c] = coeff * mono_eval(*mkey, &x_bound, &y_bound, &u_bound);
            }
        }
    }
    let reduced = lll_reduce_hp(&basis, 99, 100);

    // Recover the homogeneous degree-1 polynomial `a*u + b*x` that vanishes
    // at the root.
    for row in &reduced {
        let mut up = UPoly::new();
        for (c, &mkey) in monos.iter().enumerate() {
            if row[c].is_zero() {
                continue;
            }
            let scale = mono_eval(mkey, &x_bound, &y_bound, &u_bound);
            if scale.is_zero() || !(&row[c] % &scale).is_zero() {
                continue;
            }
            let coeff = &row[c] / &scale;
            upoly_add_term(&mut up, mkey, coeff);
        }
        let mut a_coeff: Option<BigInt> = None;
        let mut b_coeff: Option<BigInt> = None;
        let mut linear_ok = !up.is_empty();
        for (mkey, coeff) in &up {
            match *mkey {
                (1, 0, 0) => a_coeff = Some(coeff.clone()),
                (0, 1, 0) => b_coeff = Some(coeff.clone()),
                _ => {
                    linear_ok = false;
                    break;
                }
            }
        }
        if linear_ok
            && let (Some(a), Some(b)) = (&a_coeff, &b_coeff)
            && let Some(w) = factor_from_linear_relation(a, b, n, e)
        {
            return Some(w);
        }
    }
    None
}

//! Boneh–Durfee small-private-exponent RSA attack (`d < N^0.292`) via the
//! Herrmann–May unravelled linearization of `f(x, y) = 1 + x*(N + 1 + y) (mod e)`,
//! pure-Rust adaptive high-precision LLL, exact bivariate resultant `Res_y(P, Q)`
//! over `Z[x]` via Collins' subresultant PRS, and exact modular root enumeration
//! with quadratic Hensel lifting.
//!
//! Substitution `u = 1 + x*y` reduces `f(x, y)` to `u + A*x` (with `A = N + 1`)
//! and enforces the relation `x*y = u - 1` throughout all `y`-shifts so the
//! shift matrix stays strictly triangular in `(u, x, y)`. After LLL reduction:
//! 1. Short homogeneous degree-1 vectors `a*u + b*x` are checked directly
//!    (fast path for the Wiener regime `d < N^0.25`).
//! 2. Short lattice vectors passing the Howgrave-Graham norm condition are
//!    unscaled, mapped back to exact primitive bivariate polynomials `P(x, y)`
//!    in `Z[x, y]` via `u = 1 + x*y`, and paired to compute `R(x) = Res_y(P, Q)`.
//! 3. Positive integer roots `x0 = k` of `R(x)` in `[1, x_bound]` are recovered
//!    exactly (square-free reduction + small-prime scan + quadratic Hensel lifting),
//!    then `y0 = -(p + q)` is recovered via the modular relation `k*y0 == -(1+k*A) (mod e)`
//!    and/or exact roots of `P(x0, y) = 0`.
//! 4. Every candidate `(p, q, d)` is independently verified against `p > 1`, `q > 1`,
//!    `p * q == n`, `gcd(e, phi(n)) == 1`, and `e * d == 1 (mod phi(n))`.

use crate::rsa_audit::RsaFactorsWitness;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::collections::BTreeMap;

type Mono = (usize, usize, usize); // (u_pow, x_pow, y_pow)
type UPoly = BTreeMap<Mono, BigInt>;
type ZPoly = Vec<BigInt>; // coeffs[i] * x^i, trimmed
type BPoly = Vec<ZPoly>; // coeffs[j] * y^j in Z[x][y], trimmed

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

/// Multiply two `(u, x, y)` polynomials while reducing every `x*y` factor to `u - 1`
/// (Herrmann–May unravelled linearization).
fn upoly_mul_unravel(a: &UPoly, b: &UPoly) -> UPoly {
    let mut out = UPoly::new();
    for (&(u1, x1, y1), c1) in a {
        for (&(u2, x2, y2), c2) in b {
            let prod = c1 * c2;
            if prod.is_zero() {
                continue;
            }
            let u = u1 + u2;
            let x = x1 + x2;
            let y = y1 + y2;
            let cancel = x.min(y);
            if cancel == 0 {
                upoly_add_term(&mut out, (u, x, y), prod);
            } else {
                let xr = x - cancel;
                let yr = y - cancel;
                // (u - 1)^cancel = sum_{s=0..=cancel} C(cancel, s) * (-1)^(cancel - s) * u^s
                let mut binom = BigInt::one();
                for s in 0..=cancel {
                    let term = if (cancel - s) % 2 == 0 {
                        &prod * &binom
                    } else {
                        -(&prod * &binom)
                    };
                    upoly_add_term(&mut out, (u + s, xr, yr), term);
                    if s < cancel {
                        binom = binom * BigInt::from(cancel - s) / BigInt::from(s + 1);
                    }
                }
            }
        }
    }
    out
}

fn upoly_scale(p: &UPoly, mult: &BigInt) -> UPoly {
    if mult.is_zero() {
        return UPoly::new();
    }
    let mut out = UPoly::new();
    for (&m, c) in p {
        upoly_add_term(&mut out, m, c * mult);
    }
    out
}

fn pow_f(base: &BigInt, exp: usize) -> BigInt {
    base.pow(exp as u32)
}

/// Evaluate monomial `u^a x^b y^c` at scaling bounds `(U, X, Y)`.
fn mono_eval(m: Mono, x_bound: &BigInt, y_bound: &BigInt, u_bound: &BigInt) -> BigInt {
    pow_f(u_bound, m.0) * pow_f(x_bound, m.1) * pow_f(y_bound, m.2)
}

// ---------------------------------------------------------------------------
// Exact univariate Z[x] and bivariate Z[x][y] arithmetic + subresultant PRS
// ---------------------------------------------------------------------------

fn zpoly_trim(p: &mut ZPoly) {
    while p.last().is_some_and(Zero::is_zero) {
        p.pop();
    }
}

fn zpoly_sub(a: &[BigInt], b: &[BigInt]) -> ZPoly {
    let n = a.len().max(b.len());
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        let ai = a.get(i).cloned().unwrap_or_else(BigInt::zero);
        let bi = b.get(i).cloned().unwrap_or_else(BigInt::zero);
        out.push(ai - bi);
    }
    zpoly_trim(&mut out);
    out
}

fn zpoly_neg(a: &[BigInt]) -> ZPoly {
    a.iter().map(|c| -c).collect()
}

fn zpoly_mul(a: &[BigInt], b: &[BigInt]) -> ZPoly {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let mut out = vec![BigInt::zero(); a.len() + b.len() - 1];
    for (i, ai) in a.iter().enumerate() {
        if ai.is_zero() {
            continue;
        }
        for (j, bj) in b.iter().enumerate() {
            if !bj.is_zero() {
                out[i + j] += ai * bj;
            }
        }
    }
    zpoly_trim(&mut out);
    out
}

fn zpoly_pow(base: &[BigInt], exp: usize) -> ZPoly {
    let mut acc = vec![BigInt::one()];
    let mut b = base.to_vec();
    let mut e = exp;
    while e > 0 {
        if (e & 1) == 1 {
            acc = zpoly_mul(&acc, &b);
        }
        e >>= 1;
        if e > 0 {
            b = zpoly_mul(&b, &b);
        }
    }
    acc
}

fn zpoly_content(p: &[BigInt]) -> BigInt {
    let mut g = BigInt::zero();
    for c in p {
        if !c.is_zero() {
            g = g.gcd(&c.abs());
            if g.is_one() {
                return g;
            }
        }
    }
    g
}

fn zpoly_primitive_part(p: &[BigInt]) -> ZPoly {
    let mut out = p.to_vec();
    zpoly_trim(&mut out);
    if out.is_empty() {
        return out;
    }
    let cont = zpoly_content(&out);
    if cont > BigInt::one() {
        for c in &mut out {
            *c /= &cont;
        }
    }
    if out.last().is_some_and(Signed::is_negative) {
        for c in &mut out {
            *c = -c.clone();
        }
    }
    out
}

/// Exact division in `Z[x]`. Returns `None` if `b` does not divide `a` exactly in `Z[x]`.
fn zpoly_div_exact(a: &[BigInt], b: &[BigInt]) -> Option<ZPoly> {
    let mut rem = a.to_vec();
    zpoly_trim(&mut rem);
    let mut div = b.to_vec();
    zpoly_trim(&mut div);
    if rem.is_empty() {
        return Some(Vec::new());
    }
    if div.is_empty() || rem.len() < div.len() {
        return None;
    }
    let da = rem.len() - 1;
    let db = div.len() - 1;
    let lb = &div[db];
    let mut q = vec![BigInt::zero(); da - db + 1];
    for i in (0..=(da - db)).rev() {
        let c = rem[i + db].clone();
        if c.is_zero() {
            continue;
        }
        if !(&c % lb).is_zero() {
            return None;
        }
        let qi = c / lb;
        for j in 0..=db {
            rem[i + j] -= &qi * &div[j];
        }
        q[i] = qi;
    }
    zpoly_trim(&mut rem);
    if !rem.is_empty() {
        return None;
    }
    zpoly_trim(&mut q);
    Some(q)
}

fn zpoly_deriv(p: &[BigInt]) -> ZPoly {
    if p.len() <= 1 {
        return Vec::new();
    }
    let mut out = Vec::with_capacity(p.len() - 1);
    for (i, c) in p.iter().enumerate().skip(1) {
        out.push(c * BigInt::from(i));
    }
    zpoly_trim(&mut out);
    out
}

fn zpoly_eval(p: &[BigInt], x: &BigInt) -> BigInt {
    let mut acc = BigInt::zero();
    for c in p.iter().rev() {
        acc = acc * x + c;
    }
    acc
}

fn zpoly_pseudo_rem(a: &[BigInt], b: &[BigInt]) -> ZPoly {
    let mut rem = a.to_vec();
    zpoly_trim(&mut rem);
    let mut div = b.to_vec();
    zpoly_trim(&mut div);
    if div.is_empty() || rem.len() < div.len() {
        return rem;
    }
    let db = div.len() - 1;
    let lb = &div[db];
    while rem.len() >= div.len() {
        let Some(lead) = rem.last().cloned() else {
            break;
        };
        let shift = rem.len() - div.len();
        for c in &mut rem {
            *c *= lb;
        }
        for (j, bj) in div.iter().enumerate() {
            rem[shift + j] -= &lead * bj;
        }
        zpoly_trim(&mut rem);
    }
    rem
}

/// Exact primitive GCD in `Z[x]`.
fn zpoly_gcd(a: &[BigInt], b: &[BigInt]) -> ZPoly {
    let mut x = zpoly_primitive_part(a);
    let mut y = zpoly_primitive_part(b);
    if x.is_empty() {
        return y;
    }
    if y.is_empty() {
        return x;
    }
    if x.len() < y.len() {
        std::mem::swap(&mut x, &mut y);
    }
    while !y.is_empty() {
        let r = zpoly_pseudo_rem(&x, &y);
        x = y;
        y = zpoly_primitive_part(&r);
    }
    zpoly_primitive_part(&x)
}

/// Square-free part of `p` in `Z[x]`: `p / gcd(p, p')`.
fn zpoly_sqfree(p: &[BigInt]) -> ZPoly {
    let pp = zpoly_primitive_part(p);
    if pp.len() <= 2 {
        return pp;
    }
    let dp = zpoly_deriv(&pp);
    let g = zpoly_gcd(&pp, &dp);
    if g.len() <= 1 {
        pp
    } else {
        zpoly_div_exact(&pp, &g).map(|q| zpoly_primitive_part(&q)).unwrap_or(pp)
    }
}

fn bpoly_trim(p: &mut BPoly) {
    for c in p.iter_mut() {
        zpoly_trim(c);
    }
    while p.last().is_some_and(Vec::is_empty) {
        p.pop();
    }
}

fn bpoly_add_term(p: &mut BPoly, xp: usize, yp: usize, coeff: BigInt) {
    if coeff.is_zero() {
        return;
    }
    if p.len() <= yp {
        p.resize_with(yp + 1, Vec::new);
    }
    let row = &mut p[yp];
    if row.len() <= xp {
        row.resize_with(xp + 1, BigInt::zero);
    }
    row[xp] += coeff;
}

/// Convert an unravelled `(u, x, y)` polynomial back into a primitive bivariate
/// polynomial in `Z[x][y]` by substituting `u = 1 + x*y`, stripping trivial
/// monomial factors `x^a` and `y^b` (since `x0 = k >= 1` and `y0 = -(p+q) < 0`).
fn upoly_to_bpoly(up: &UPoly) -> BPoly {
    let mut bp = BPoly::new();
    for (&(u_pow, x_pow, y_pow), coeff) in up {
        if coeff.is_zero() {
            continue;
        }
        // (1 + x*y)^u_pow = sum_{s=0..=u_pow} C(u_pow, s) * x^s * y^s
        let mut binom = BigInt::one();
        for s in 0..=u_pow {
            bpoly_add_term(&mut bp, x_pow + s, y_pow + s, coeff * &binom);
            if s < u_pow {
                binom = binom * BigInt::from(u_pow - s) / BigInt::from(s + 1);
            }
        }
    }
    bpoly_trim(&mut bp);
    if bp.is_empty() {
        return bp;
    }
    // Strip common factor of y
    let min_y = bp.iter().position(|c| !c.is_empty()).unwrap_or(0);
    if min_y > 0 {
        bp.drain(0..min_y);
    }
    // Strip common factor of x
    let min_x = bp
        .iter()
        .filter_map(|c| c.iter().position(|v| !v.is_zero()))
        .min()
        .unwrap_or(0);
    if min_x > 0 {
        for c in &mut bp {
            if c.len() > min_x {
                c.drain(0..min_x);
            }
        }
    }
    // Divide out global integer content
    let mut cont = BigInt::zero();
    for c in &bp {
        for v in c {
            if !v.is_zero() {
                cont = cont.gcd(&v.abs());
                if cont.is_one() {
                    break;
                }
            }
        }
        if cont.is_one() {
            break;
        }
    }
    if cont > BigInt::one() {
        for c in &mut bp {
            for v in c {
                *v /= &cont;
            }
        }
    }
    // Canonical sign: positive leading coefficient of highest-y term
    if let Some(lc_y) = bp.last()
        && lc_y.last().is_some_and(Signed::is_negative)
    {
        for c in &mut bp {
            for v in c {
                *v = -v.clone();
            }
        }
    }
    bpoly_trim(&mut bp);
    bp
}

/// Pseudo-remainder in `(Z[x])[y]`, computing `lc_y(b)^(deg_y(a) - deg_y(b) + 1) * a mod b`.
fn bpoly_pseudo_rem(a: &[ZPoly], b: &[ZPoly]) -> BPoly {
    let mut rem = a.to_vec();
    bpoly_trim(&mut rem);
    let mut div = b.to_vec();
    bpoly_trim(&mut div);
    if div.is_empty() || rem.len() < div.len() {
        return rem;
    }
    let da = rem.len() - 1;
    let db = div.len() - 1;
    let lb = div[db].clone();
    for i in (db..=da).rev() {
        let lead = if i < rem.len() {
            rem[i].clone()
        } else {
            Vec::new()
        };
        for c in &mut rem {
            *c = zpoly_mul(c, &lb);
        }
        if !lead.is_empty() {
            let shift = i - db;
            for (j, bj) in div.iter().enumerate() {
                if !bj.is_empty() {
                    let sub = zpoly_mul(&lead, bj);
                    rem[shift + j] = zpoly_sub(&rem[shift + j], &sub);
                }
            }
        }
        bpoly_trim(&mut rem);
    }
    rem
}

/// Exact resultant `Res_y(a, b)` in `Z[x]` via Collins' subresultant PRS
/// (Cohen Algorithm 3.3.7). Returns an empty `ZPoly` if `Res_y(a, b) == 0`.
fn bpoly_resultant_y(a_in: &[ZPoly], b_in: &[ZPoly]) -> ZPoly {
    let mut a = a_in.to_vec();
    let mut b = b_in.to_vec();
    bpoly_trim(&mut a);
    bpoly_trim(&mut b);
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let mut sign = 1i32;
    if a.len() < b.len() {
        if ((a.len() - 1) & 1) == 1 && ((b.len() - 1) & 1) == 1 {
            sign = -sign;
        }
        std::mem::swap(&mut a, &mut b);
    }
    if b.len() == 1 {
        let res = zpoly_pow(&b[0], a.len() - 1);
        return if sign < 0 { zpoly_neg(&res) } else { res };
    }

    let mut g = vec![BigInt::one()];
    let mut h = vec![BigInt::one()];

    loop {
        let da = a.len() - 1;
        let db = b.len() - 1;
        let delta = da - db;
        if (da & 1) == 1 && (db & 1) == 1 {
            sign = -sign;
        }
        let r = bpoly_pseudo_rem(&a, &b);
        if r.is_empty() {
            return Vec::new();
        }
        a = b;
        let denom = zpoly_mul(&g, &zpoly_pow(&h, delta));
        let mut next_b = Vec::with_capacity(r.len());
        for c in &r {
            match zpoly_div_exact(c, &denom) {
                Some(q) => next_b.push(q),
                None => return Vec::new(),
            }
        }
        bpoly_trim(&mut next_b);
        b = next_b;
        g = a.last().cloned().unwrap_or_default();
        if delta == 1 {
            h = g.clone();
        } else if delta > 1 {
            match zpoly_div_exact(&zpoly_pow(&g, delta), &zpoly_pow(&h, delta - 1)) {
                Some(nh) => h = nh,
                None => return Vec::new(),
            }
        }
        if b.len() <= 1 {
            break;
        }
    }

    if b.is_empty() {
        return Vec::new();
    }
    let d = a.len() - 1;
    let num = zpoly_pow(&b[0], d);
    let den = zpoly_pow(&h, d.saturating_sub(1));
    let Some(res) = zpoly_div_exact(&num, &den) else {
        return Vec::new();
    };
    if sign < 0 { zpoly_neg(&res) } else { res }
}

// ---------------------------------------------------------------------------
// Exact integer root finder in [1, x_bound] via small-prime scan + Hensel lift
// ---------------------------------------------------------------------------

fn mod_inv_u64(a: u64, p: u64) -> Option<u64> {
    let eg = (a as i128).extended_gcd(&(p as i128));
    if eg.gcd == 1 {
        Some(eg.x.rem_euclid(p as i128) as u64)
    } else {
        None
    }
}

fn fp_poly_trim(p: &mut Vec<u64>) {
    while p.last() == Some(&0) {
        p.pop();
    }
}

fn fp_poly_gcd(a_in: &[u64], b_in: &[u64], p: u64) -> Vec<u64> {
    let mut a = a_in.to_vec();
    let mut b = b_in.to_vec();
    fp_poly_trim(&mut a);
    fp_poly_trim(&mut b);
    while !b.is_empty() {
        let mut r = a;
        let db = b.len() - 1;
        let Some(lc_inv) = mod_inv_u64(b[db], p) else {
            return vec![1];
        };
        while r.len() >= b.len() {
            let shift = r.len() - b.len();
            let q = ((r.last().copied().unwrap_or(0) as u128 * lc_inv as u128) % p as u128) as u64;
            for (j, &bj) in b.iter().enumerate() {
                let sub = ((q as u128 * bj as u128) % p as u128) as u64;
                r[shift + j] = (r[shift + j] + p - sub) % p;
            }
            fp_poly_trim(&mut r);
        }
        a = b;
        b = r;
    }
    a
}

fn fp_poly_eval(p: &[u64], x: u64, p_mod: u64) -> u64 {
    let mut acc = 0u128;
    let pm = p_mod as u128;
    let xu = x as u128;
    for &c in p.iter().rev() {
        acc = (acc * xu + c as u128) % pm;
    }
    acc as u64
}

fn zpoly_eval_mod(p: &[BigInt], x: &BigInt, m: &BigInt) -> BigInt {
    let mut acc = BigInt::zero();
    for c in p.iter().rev() {
        acc = (acc * x + c) % m;
    }
    if acc.is_negative() { acc + m } else { acc }
}

fn find_good_sqfree_prime(p: &[BigInt]) -> Option<(u64, Vec<u64>)> {
    let lc = p.last()?;
    let dp = zpoly_deriv(p);
    let mut cand = 1009u64;
    for _ in 0..256 {
        // Simple primality check for small u64 candidates
        let mut is_prime = cand >= 2 && cand % 2 == 1;
        let mut d = 3u64;
        while is_prime && d * d <= cand {
            if cand % d == 0 {
                is_prime = false;
            }
            d += 2;
        }
        if is_prime {
            let p_bi = BigInt::from(cand);
            if !(lc % &p_bi).is_zero() {
                let f_fp: Vec<u64> = p
                    .iter()
                    .map(|c| {
                        let r = c % &p_bi;
                        let r = if r.is_negative() { r + &p_bi } else { r };
                        r.to_u64().unwrap_or(0)
                    })
                    .collect();
                let df_fp: Vec<u64> = dp
                    .iter()
                    .map(|c| {
                        let r = c % &p_bi;
                        let r = if r.is_negative() { r + &p_bi } else { r };
                        r.to_u64().unwrap_or(0)
                    })
                    .collect();
                let g = fp_poly_gcd(&f_fp, &df_fp, cand);
                if g.len() == 1 {
                    return Some((cand, f_fp));
                }
            }
        }
        cand += 2;
    }
    None
}

/// Find ALL exact integer roots of `poly` in `[1, x_bound]` using square-free
/// reduction (when needed), exhaustive small-prime root finding, quadratic Hensel
/// lifting past `x_bound`, and exact `BigInt` verification `poly(r) == 0`.
fn find_pos_int_roots_zpoly(poly: &[BigInt], x_bound: &BigInt) -> Vec<BigInt> {
    if !x_bound.is_positive() {
        return Vec::new();
    }
    let mut f = zpoly_primitive_part(poly);
    // Strip x^k factor (since we only want positive roots)
    let min_x = f.iter().position(|c| !c.is_zero()).unwrap_or(0);
    if min_x > 0 {
        f.drain(0..min_x);
    }
    if f.len() <= 1 {
        return Vec::new();
    }
    if f.len() == 2 {
        if (&f[0] % &f[1]).is_zero() {
            let r = -&f[0] / &f[1];
            if r.is_positive() && r <= *x_bound {
                return vec![r];
            }
        }
        return Vec::new();
    }

    // Try finding a prime where `f mod p` is square-free immediately; if not, compute exact sqfree part in Z[x].
    let (prime, f_fp, work_f) = if let Some((p, ffp)) = find_good_sqfree_prime(&f) {
        (p, ffp, f)
    } else {
        let sf = zpoly_sqfree(&f);
        if sf.len() <= 1 {
            return Vec::new();
        }
        if sf.len() == 2 {
            if (&sf[0] % &sf[1]).is_zero() {
                let r = -&sf[0] / &sf[1];
                if r.is_positive() && r <= *x_bound {
                    return vec![r];
                }
            }
            return Vec::new();
        }
        let Some((p, ffp)) = find_good_sqfree_prime(&sf) else {
            return Vec::new();
        };
        (p, ffp, sf)
    };

    let df = zpoly_deriv(&work_f);
    let mut roots = Vec::new();
    for r0 in 0..prime {
        if fp_poly_eval(&f_fp, r0, prime) != 0 {
            continue;
        }
        // Quadratic Hensel lift from mod prime to mod modulus > x_bound
        let mut cur_r = BigInt::from(r0);
        let mut modulus = BigInt::from(prime);
        let mut ok = true;
        while modulus <= *x_bound {
            let next_mod = &modulus * &modulus;
            let f_val = zpoly_eval_mod(&work_f, &cur_r, &next_mod);
            let df_val = zpoly_eval_mod(&df, &cur_r, &next_mod);
            let eg = df_val.extended_gcd(&next_mod);
            if !eg.gcd.is_one() {
                ok = false;
                break;
            }
            let mut inv = eg.x % &next_mod;
            if inv.is_negative() {
                inv += &next_mod;
            }
            let mut next_r = (&cur_r - &f_val * &inv) % &next_mod;
            if next_r.is_negative() {
                next_r += &next_mod;
            }
            cur_r = next_r;
            modulus = next_mod;
        }
        if ok && cur_r.is_positive() && cur_r <= *x_bound && zpoly_eval(&work_f, &cur_r).is_zero() {
            if !roots.contains(&cur_r) {
                roots.push(cur_r);
            }
        }
    }
    roots.sort();
    roots
}

fn bpoly_eval_x(bp: &[ZPoly], x0: &BigInt) -> ZPoly {
    let mut out: ZPoly = bp.iter().map(|c| zpoly_eval(c, x0)).collect();
    zpoly_trim(&mut out);
    out
}

// ---------------------------------------------------------------------------
// Higher-precision fixed-point LLL for lattices with large dynamic range
// ---------------------------------------------------------------------------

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

#[inline]
fn bd_tick_budget(
    max_ops: &mut u64,
    deadline: Option<std::time::Instant>,
    tick: &mut u64,
    cost: u64,
) -> bool {
    if *max_ops < cost {
        *max_ops = 0;
        return false;
    }
    *max_ops -= cost;
    *tick = tick.wrapping_add(1);
    if (*tick & 63) == 0 && deadline.is_some_and(|dl| std::time::Instant::now() >= dl) {
        return false;
    }
    true
}

#[allow(clippy::too_many_arguments)]
fn hp_update_gso_row(
    i: usize,
    bf: &[Vec<BigInt>],
    mu: &mut [Vec<BigInt>],
    b_star: &mut [Vec<BigInt>],
    norm_sq: &mut [BigInt],
    prec: u32,
    max_ops: &mut u64,
    deadline: Option<std::time::Instant>,
    tick: &mut u64,
) -> bool {
    b_star[i].clone_from(&bf[i]);
    for j in 0..i {
        if !bd_tick_budget(max_ops, deadline, tick, 1) {
            return false;
        }
        let denom = &norm_sq[j];
        if denom.is_zero() {
            mu[i][j] = BigInt::zero();
            continue;
        }
        let dot = hp_fdot(&bf[i], &b_star[j], prec);
        if dot.is_zero() {
            mu[i][j] = BigInt::zero();
            continue;
        }
        let mij = hp_fdiv(&dot, denom, prec);
        mu[i][j] = mij.clone();
        if !mij.is_zero() {
            for l in 0..bf[i].len() {
                if !b_star[j][l].is_zero() {
                    let proj = hp_fmul(&mij, &b_star[j][l], prec);
                    b_star[i][l] -= proj;
                }
            }
        }
    }
    norm_sq[i] = hp_fdot(&b_star[i], &b_star[i], prec);
    true
}

fn lll_reduce_hp(
    basis: &[Vec<BigInt>],
    delta_num: i64,
    delta_den: i64,
    prec: u32,
    max_ops: &mut u64,
    deadline: Option<std::time::Instant>,
) -> Option<Vec<Vec<BigInt>>> {
    let scale = BigInt::one() << prec;
    let delta_fixed = (BigInt::from(delta_num) * &scale) / BigInt::from(delta_den);
    let eps = BigInt::one() << (prec.saturating_sub(16));

    let mut b: Vec<Vec<BigInt>> = basis.to_vec();
    let n = b.len();
    if n <= 1 {
        return Some(b);
    }
    if *max_ops == 0 || deadline.is_some_and(|dl| std::time::Instant::now() >= dl) {
        return None;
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
    let max_swaps = 500_000usize.min((*max_ops as usize).max(1));
    let mut tick = 0u64;

    let mut k = 1usize;
    while k < n {
        if swaps >= max_swaps || !bd_tick_budget(max_ops, deadline, &mut tick, 1) {
            return None;
        }
        while valid_gso <= k && valid_gso < n {
            if !hp_update_gso_row(
                valid_gso,
                &bf,
                &mut mu,
                &mut b_star,
                &mut norm_sq,
                prec,
                max_ops,
                deadline,
                &mut tick,
            ) {
                return None;
            }
            valid_gso += 1;
        }

        for j in (0..k).rev() {
            let q = hp_round_scaled(&mu[k][j], prec);
            if q.is_zero() {
                continue;
            }
            if !bd_tick_budget(max_ops, deadline, &mut tick, 1) {
                return None;
            }
            let row_j = bf[j].clone();
            let exact_j = b[j].clone();
            for l in 0..d {
                if !exact_j[l].is_zero() {
                    bf[k][l] -= &q * &row_j[l];
                    b[k][l] -= &q * &exact_j[l];
                }
            }
            let q_fixed = &q << prec;
            mu[k][j] -= &q_fixed;
            for l in 0..j {
                if !mu[j][l].is_zero() {
                    let adj = hp_fmul(&q_fixed, &mu[j][l], prec);
                    mu[k][l] -= adj;
                }
            }
        }

        let mu_km1_sq = hp_fmul(&mu[k][k - 1], &mu[k][k - 1], prec);
        let factor = &delta_fixed - &mu_km1_sq;
        let rhs = hp_fmul(&factor, &norm_sq[k - 1], prec);
        if &norm_sq[k] + &eps >= rhs || (norm_sq[k - 1].is_zero() && norm_sq[k].is_zero()) {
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
            if !bd_tick_budget(max_ops, deadline, &mut tick, 1) {
                return None;
            }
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
    Some(b)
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

/// Strictly verify `p + q = s`, `p * q = n`, `1 < p, q < n`, and `e * d == 1 (mod phi(n))`.
fn factor_from_pq_sum(s: &BigInt, n: &BigInt, e: &BigInt) -> Option<RsaFactorsWitness> {
    if !s.is_positive() {
        return None;
    }
    let disc = s * s - BigInt::from(4) * n;
    if disc.is_negative() {
        return None;
    }
    let root = disc.sqrt();
    if &root * &root != disc {
        return None;
    }
    if ((s + &root) % 2u32) != BigInt::zero() {
        return None;
    }
    let p = (s + &root) / 2u32;
    let q = (s - &root) / 2u32;
    if p > BigInt::one() && q > BigInt::one() && &p * &q == *n {
        let phi = (&p - BigInt::one()) * (&q - BigInt::one());
        let eg = e.extended_gcd(&phi);
        if !eg.gcd.is_one() {
            return None;
        }
        let mut d = eg.x % &phi;
        if d.is_negative() {
            d += &phi;
        }
        if (e * &d) % &phi == BigInt::one() {
            return Some(RsaFactorsWitness { p, q, d });
        }
    }
    None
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
        if !y0.is_negative() {
            continue;
        }
        if let Some(w) = factor_from_pq_sum(&(-y0), n, e) {
            return Some(w);
        }
    }
    None
}

/// Attempt to recover RSA factors given candidate `x0 = k` (where `e*d = 1 + k*(N+1-(p+q))`).
fn try_candidate_x0(
    k: &BigInt,
    p1: &[ZPoly],
    p2: Option<&[ZPoly]>,
    n: &BigInt,
    e: &BigInt,
    a_param: &BigInt,
    y_bound: &BigInt,
) -> Option<RsaFactorsWitness> {
    if !k.is_positive() {
        return None;
    }
    // 1. Direct modular congruence: k * (p + q) == k * (N + 1) + 1 (mod e)
    let eg = k.extended_gcd(e);
    if eg.gcd.is_one() {
        let mut k_inv = eg.x % e;
        if k_inv.is_negative() {
            k_inv += e;
        }
        let mut s_mod = ((k * a_param + BigInt::one()) * &k_inv) % e;
        if s_mod.is_negative() {
            s_mod += e;
        }
        // Handle rare cases where p + q >= e by checking s_mod + j*e within y_bound
        if let Some(w) = factor_from_pq_sum(&s_mod, n, e) {
            return Some(w);
        }
        if s_mod.is_zero() && e <= y_bound {
            let mut s = e.clone();
            for _ in 0..4 {
                if let Some(w) = factor_from_pq_sum(&s, n, e) {
                    return Some(w);
                }
                s += e;
            }
        }
    }

    // 2. Exact substitution x = k into P(x, y) and rooting in y0 = -s in [-y_bound, -1].
    let q1 = bpoly_eval_x(p1, k);
    let target_y = if let Some(p2_bp) = p2 {
        let q2 = bpoly_eval_x(p2_bp, k);
        let g = zpoly_gcd(&q1, &q2);
        if g.len() >= 2 { g } else { q1 }
    } else {
        q1
    };
    if target_y.len() >= 2 {
        // Flip y -> -s so positive roots give s = p + q in [1, y_bound].
        let flipped: ZPoly = target_y
            .iter()
            .enumerate()
            .map(|(j, c)| if j % 2 == 1 { -c } else { c.clone() })
            .collect();
        for s in find_pos_int_roots_zpoly(&flipped, y_bound) {
            if let Some(w) = factor_from_pq_sum(&s, n, e) {
                return Some(w);
            }
        }
    }
    None
}

/// Attempt a Boneh–Durfee attack for `d < N^delta` using Herrmann–May unravelled
/// linearization lattice parameters `(m, t)`. Returns independently verified RSA factors.
pub fn boneh_durfee_factor(
    n: &BigInt,
    e: &BigInt,
    delta: f64,
    m: usize,
    t: usize,
    max_ops: &mut u64,
) -> Option<RsaFactorsWitness> {
    boneh_durfee_factor_with_deadline(n, e, delta, m, t, max_ops, None)
}

/// Attempt a Boneh–Durfee attack for `d < N^delta` with both an operation budget
/// (`max_ops`, strictly accounted inside `lll_reduce_hp`) and an optional wall-clock
/// `deadline`. Returns independently verified RSA factors, or `None` if exhausted.
pub fn boneh_durfee_factor_with_deadline(
    n: &BigInt,
    e: &BigInt,
    delta: f64,
    m: usize,
    t: usize,
    max_ops: &mut u64,
    deadline: Option<std::time::Instant>,
) -> Option<RsaFactorsWitness> {
    if n <= &BigInt::one() || e <= &BigInt::one() || !delta.is_finite() || delta <= 0.0 || m == 0 {
        return None;
    }
    if *max_ops == 0 || deadline.is_some_and(|dl| std::time::Instant::now() >= dl) {
        return None;
    }
    // Tight non-power-of-two bounds:
    //   x = k = (e*d - 1) / phi(N) <= e * N^(delta - 1) * (1 + o(1))
    //   |y| = p + q <= 2.5 * sqrt(N) (covers primes up to 4:1 imbalance)
    let log2_x = crate::lll::log2_bigint(e) + (delta - 1.0) * crate::lll::log2_bigint(n) + 0.15;
    let x_exp = log2_x.floor().max(1.0).min(2048.0) as i64;
    let x_frac = (log2_x - (x_exp as f64)).clamp(0.0, 1.0);
    let x_bound = crate::lll::round_scaled_f64_to_bigint(2.0f64.powf(x_frac), x_exp)
        .max(BigInt::from(2u32));
    let y_bound = ((n.sqrt() * BigInt::from(5u32)) / BigInt::from(2u32)) + BigInt::one();
    let a_param = n + BigInt::one();
    let u_bound = &x_bound * &y_bound + BigInt::one();

    // f_lin = u + A * x
    let mut f_lin = UPoly::new();
    upoly_add_term(&mut f_lin, (1, 0, 0), BigInt::one());
    upoly_add_term(&mut f_lin, (0, 1, 0), a_param.clone());

    let mut f_pows: Vec<UPoly> = Vec::with_capacity(m + 1);
    let mut one_poly = UPoly::new();
    upoly_add_term(&mut one_poly, (0, 0, 0), BigInt::one());
    f_pows.push(one_poly);
    for k in 1..=m {
        let next = upoly_mul_unravel(&f_pows[k - 1], &f_lin);
        f_pows.push(next);
    }

    let mut shifts: Vec<UPoly> = Vec::new();
    for k in 0..=m {
        let mult = pow_f(e, m - k);
        for i in 0..=(m - k) {
            let mut x_mono = UPoly::new();
            upoly_add_term(&mut x_mono, (0, i, 0), BigInt::one());
            let shifted = upoly_mul_unravel(&x_mono, &f_pows[k]);
            shifts.push(upoly_scale(&shifted, &mult));
        }
    }
    if t > 0 {
        for j in 1..=t {
            // Ceiling start ensures strictly improving diagonal margin across y-shifts.
            let start = ((m * j) + t - 1) / t;
            let start = start.max(j).min(m);
            for k in start..=m {
                let mult = pow_f(e, m - k);
                let mut y_mono = UPoly::new();
                upoly_add_term(&mut y_mono, (0, 0, j), BigInt::one());
                let shifted = upoly_mul_unravel(&y_mono, &f_pows[k]);
                shifts.push(upoly_scale(&shifted, &mult));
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
    // Order by (y_pow, u_pow, x_pow) so the shift matrix is strictly lower-triangular.
    monos.sort_by_key(|&(u, x, y)| (y, u, x));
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

    let scales: Vec<BigInt> = monos
        .iter()
        .map(|&mkey| mono_eval(mkey, &x_bound, &y_bound, &u_bound))
        .collect();
    let mut basis: Vec<Vec<BigInt>> = vec![vec![BigInt::zero(); cols]; rows];
    for (r, sh) in shifts.iter().enumerate() {
        for (mkey, coeff) in sh {
            if let Some(c) = monos.iter().position(|x| x == mkey) {
                basis[r][c] = coeff * &scales[c];
            }
        }
    }

    let prec = 320u32.max((cols as u32) * 20).min(1280);
    let reduced = lll_reduce_hp(&basis, 99, 100, prec, max_ops, deadline)?;

    // Sort reduced rows by squared Euclidean norm ascending.
    let mut row_order: Vec<(BigInt, usize)> = reduced
        .iter()
        .enumerate()
        .map(|(i, row)| (crate::lll::vec_norm_sq(row), i))
        .collect();
    row_order.sort_by(|a, b| a.0.cmp(&b.0));

    let em = pow_f(e, m);
    let em_sq = &em * &em;

    // Extract unscaled polynomials from short rows; check linear fast path and collect bivariate polys.
    let mut bpolys: Vec<BPoly> = Vec::new();
    let mut lin_vecs: Vec<(BigInt, BigInt)> = Vec::new();
    for (norm_sq, idx) in &row_order {
        let row = &reduced[*idx];
        if norm_sq.is_zero() {
            continue;
        }
        let mut up = UPoly::new();
        let mut exact_unscale = true;
        for (c, &mkey) in monos.iter().enumerate() {
            if row[c].is_zero() {
                continue;
            }
            if scales[c].is_zero() || !(&row[c] % &scales[c]).is_zero() {
                exact_unscale = false;
                break;
            }
            upoly_add_term(&mut up, mkey, &row[c] / &scales[c]);
        }
        if !exact_unscale || up.is_empty() {
            continue;
        }

        // Fast path: homogeneous degree-1 relation `a*u + b*x` (Wiener regime).
        let mut a_lin: Option<BigInt> = None;
        let mut b_lin: Option<BigInt> = None;
        let mut linear_ok = true;
        for (mkey, coeff) in &up {
            match *mkey {
                (1, 0, 0) => a_lin = Some(coeff.clone()),
                (0, 1, 0) => b_lin = Some(coeff.clone()),
                _ => {
                    linear_ok = false;
                    break;
                }
            }
        }
        if linear_ok
            && let (Some(a), Some(b)) = (&a_lin, &b_lin)
        {
            if let Some(w) = factor_from_linear_relation(a, b, n, e) {
                return Some(w);
            }
            if lin_vecs.len() < 4 {
                lin_vecs.push((a.clone(), b.clone()));
            }
        }

        // Only consider bivariate polynomials from rows meeting Howgrave-Graham (norm < e^m).
        if *norm_sq >= em_sq {
            continue;
        }

        let bp = upoly_to_bpoly(&up);
        if bp.is_empty() {
            continue;
        }
        // Univariate polynomial directly in x (deg_y == 0)
        if bp.len() == 1 {
            if bp[0].len() >= 2 {
                for x0 in find_pos_int_roots_zpoly(&bp[0], &x_bound) {
                    if let Some(w) = try_candidate_x0(&x0, &bp, None, n, e, &a_param, &y_bound) {
                        return Some(w);
                    }
                }
            }
            continue;
        }
        if !bpolys.contains(&bp) {
            bpolys.push(bp);
            if bpolys.len() >= 10 {
                break;
            }
        }
    }

    // Check simple +/- combinations of short degree-1 vectors (handles Wiener-boundary aspect flips).
    for i in 0..lin_vecs.len() {
        for j in (i + 1)..lin_vecs.len() {
            let (a1, b1) = &lin_vecs[i];
            let (a2, b2) = &lin_vecs[j];
            for (ca, cb) in [(a1 + a2, b1 + b2), (a1 - a2, b1 - b2)] {
                if let Some(w) = factor_from_linear_relation(&ca, &cb, n, e) {
                    return Some(w);
                }
            }
        }
    }

    // Compute exact resultants Res_y(P_i, P_j) in Z[x] over pairs of independent short polynomials.
    let mut pairs_tried = 0usize;
    for i in 0..bpolys.len() {
        for j in (i + 1)..bpolys.len() {
            if pairs_tried >= 24 || deadline.is_some_and(|dl| std::time::Instant::now() >= dl) {
                return None;
            }
            pairs_tried += 1;
            let res = bpoly_resultant_y(&bpolys[i], &bpolys[j]);
            if res.len() < 2 {
                continue;
            }
            for x0 in find_pos_int_roots_zpoly(&res, &x_bound) {
                if let Some(w) = try_candidate_x0(
                    &x0,
                    &bpolys[i],
                    Some(&bpolys[j]),
                    n,
                    e,
                    &a_param,
                    &y_bound,
                ) {
                    return Some(w);
                }
            }
        }
    }

    None
}

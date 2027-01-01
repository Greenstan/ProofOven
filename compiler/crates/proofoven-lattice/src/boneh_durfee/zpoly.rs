use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};

pub(super) type ZPoly = Vec<BigInt>; // coeffs[i] * x^i, trimmed

// ---------------------------------------------------------------------------
// Exact univariate Z[x] and bivariate Z[x][y] arithmetic + subresultant PRS
// ---------------------------------------------------------------------------

pub(super) fn zpoly_trim(p: &mut ZPoly) {
    while p.last().is_some_and(Zero::is_zero) {
        p.pop();
    }
}

pub(super) fn zpoly_sub(a: &[BigInt], b: &[BigInt]) -> ZPoly {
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

pub(super) fn zpoly_neg(a: &[BigInt]) -> ZPoly {
    a.iter().map(|c| -c).collect()
}

pub(super) fn zpoly_mul(a: &[BigInt], b: &[BigInt]) -> ZPoly {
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

pub(super) fn zpoly_pow(base: &[BigInt], exp: usize) -> ZPoly {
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

pub(super) fn zpoly_primitive_part(p: &[BigInt]) -> ZPoly {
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
pub(super) fn zpoly_div_exact(a: &[BigInt], b: &[BigInt]) -> Option<ZPoly> {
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

pub(super) fn zpoly_deriv(p: &[BigInt]) -> ZPoly {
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

pub(super) fn zpoly_eval(p: &[BigInt], x: &BigInt) -> BigInt {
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
pub(super) fn zpoly_gcd(a: &[BigInt], b: &[BigInt]) -> ZPoly {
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
pub(super) fn zpoly_sqfree(p: &[BigInt]) -> ZPoly {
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

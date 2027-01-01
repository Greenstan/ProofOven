use super::upoly::UPoly;
use super::zpoly::{
    zpoly_div_exact, zpoly_eval, zpoly_mul, zpoly_neg, zpoly_pow, zpoly_sub, zpoly_trim, ZPoly,
};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};

pub(super) type BPoly = Vec<ZPoly>; // coeffs[j] * y^j in Z[x][y], trimmed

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
pub(super) fn upoly_to_bpoly(up: &UPoly) -> BPoly {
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
pub(super) fn bpoly_resultant_y(a_in: &[ZPoly], b_in: &[ZPoly]) -> ZPoly {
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

pub(super) fn bpoly_eval_x(bp: &[ZPoly], x0: &BigInt) -> ZPoly {
    let mut out: ZPoly = bp.iter().map(|c| zpoly_eval(c, x0)).collect();
    zpoly_trim(&mut out);
    out
}

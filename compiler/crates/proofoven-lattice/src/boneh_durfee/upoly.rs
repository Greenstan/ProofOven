use num_bigint::BigInt;
use num_traits::{One, Zero};
use std::collections::BTreeMap;

pub(super) type Mono = (usize, usize, usize); // (u_pow, x_pow, y_pow)
pub(super) type UPoly = BTreeMap<Mono, BigInt>;

pub(super) fn upoly_add_term(p: &mut UPoly, m: Mono, c: BigInt) {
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
pub(super) fn upoly_mul_unravel(a: &UPoly, b: &UPoly) -> UPoly {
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

pub(super) fn upoly_scale(p: &UPoly, mult: &BigInt) -> UPoly {
    if mult.is_zero() {
        return UPoly::new();
    }
    let mut out = UPoly::new();
    for (&m, c) in p {
        upoly_add_term(&mut out, m, c * mult);
    }
    out
}

pub(super) fn pow_f(base: &BigInt, exp: usize) -> BigInt {
    base.pow(exp as u32)
}

/// Evaluate monomial `u^a x^b y^c` at scaling bounds `(U, X, Y)`.
pub(super) fn mono_eval(m: Mono, x_bound: &BigInt, y_bound: &BigInt, u_bound: &BigInt) -> BigInt {
    pow_f(u_bound, m.0) * pow_f(x_bound, m.1) * pow_f(y_bound, m.2)
}

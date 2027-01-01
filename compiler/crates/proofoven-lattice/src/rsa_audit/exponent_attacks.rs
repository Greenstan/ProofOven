use super::common::{isqrt, mod_inv, mod_norm, verify_factor_pair, RsaFactorsWitness};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};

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

use super::zpoly::{zpoly_deriv, zpoly_eval, zpoly_primitive_part, zpoly_sqfree};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};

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
pub(super) fn find_pos_int_roots_zpoly(poly: &[BigInt], x_bound: &BigInt) -> Vec<BigInt> {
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

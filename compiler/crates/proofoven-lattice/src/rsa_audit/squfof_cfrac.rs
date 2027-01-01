use super::common::{mod_norm, sieve_primes, verify_factor_pair};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, ToPrimitive, Zero};
use std::collections::{BTreeMap, BTreeSet};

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

//! Integer factorization, group-order resolution, and Pohlig-Hellman CRT solving.

use super::math_util::{bsgs_cost, is_probable_prime, mod_inv, mod_norm};
use super::types_report::{AttackBudget, CheckResult};
use super::types_targets::DiscreteLogTarget;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, ToPrimitive, Zero};
use proofoven_lattice::{bsgs_mod_p, pollard_rho_mod_p};
use std::collections::BTreeMap;

fn factor_integer(n: &BigInt, max_ops: &mut u64) -> (BTreeMap<BigInt, u32>, bool) {
    let mut factors = BTreeMap::new();
    let mut x = n.clone();
    if x <= BigInt::one() {
        return (factors, true);
    }
    let mut count = 0u32;
    while x.is_even() {
        x >>= 1usize;
        count += 1;
    }
    if count > 0 {
        factors.insert(BigInt::from(2u64), count);
    }
    let mut d = BigInt::from(3u64);
    while &d * &d <= x {
        if *max_ops == 0 {
            return (factors, false);
        }
        *max_ops -= 1;
        let mut c = 0u32;
        while (&x % &d).is_zero() {
            x /= &d;
            c += 1;
        }
        if c > 0 {
            factors.insert(d.clone(), c);
        }
        d += 2u64;
        if d > BigInt::from(1_000_000u64) {
            break;
        }
    }
    if x > BigInt::one() {
        factors.insert(x, 1);
    }
    // If a large composite residue remains, we cannot trust completeness.
    let complete = factors.keys().all(is_probable_prime);
    (factors, complete)
}


pub(super) struct DlogOrderInfo {
    pub(super) order: Option<BigInt>,
    pub(super) order_factors: BTreeMap<BigInt, u32>,
    pub(super) explicit_order_invalid: bool,
    pub(super) proven_subgroup_order: bool,
}

#[allow(clippy::too_many_arguments)]
pub(super) fn resolve_dlog_order(
    t: &DiscreteLogTarget,
    g: &BigInt,
    p_is_prime: bool,
    budget: &mut AttackBudget,
    budget_limited: &mut bool,
    checks: &mut Vec<CheckResult>,
    searched: &mut Vec<String>,
    bounds: &mut Vec<String>,
) -> DlogOrderInfo {
    let mut order: Option<BigInt> = None;
    let mut order_factors: BTreeMap<BigInt, u32> = BTreeMap::new();
    let mut explicit_order_invalid = false;
    let mut proven_subgroup_order = false;

    if let Some(o) = &t.order {
        if *o <= BigInt::one() {
            bounds.push("DLP explicit order <= 1 skipped".to_string());
            checks.push(CheckResult::skipped(
                "DLP Pohlig-Hellman",
                "explicit order <= 1",
            ));
            explicit_order_invalid = true;
        } else {
            searched.push("DLP Pohlig-Hellman (explicit group order)".to_string());
            let allowed = budget.remaining().min(2_000_000);
            let mut ops_budget = allowed;
            let (of, of_complete) = if allowed == 0 {
                (BTreeMap::new(), false)
            } else {
                factor_integer(o, &mut ops_budget)
            };
            budget.used_ops = budget.used_ops.saturating_add(allowed - ops_budget);
            if allowed == 0 {
                *budget_limited = true;
                bounds.push(
                    "DLP explicit-order factorization skipped: budget exhausted"
                        .to_string(),
                );
            } else if ops_budget == 0 && !of_complete {
                *budget_limited = true;
                bounds.push(
                    "DLP explicit-order factorization stopped at budget limit"
                        .to_string(),
                );
            }
            if !of.is_empty() {
                bounds.push(format!(
                    "factored explicit order into {} candidate factor(s){}",
                    of.len(),
                    if of_complete { "" } else { " (incomplete)" }
                ));
            }
            // Always reduce explicit order to exact ord(g) using known prime factors
            // so quadratic residues with order = p-1 do not hit gamma == 1 in PH.
            let mut ord = o.clone();
            if g.modpow(&ord, &t.p).is_one() {
                for q in of.keys() {
                    if !is_probable_prime(q) {
                        continue;
                    }
                    while (&ord % q).is_zero()
                        && g.modpow(&(&ord / q), &t.p).is_one()
                    {
                        ord /= q;
                    }
                }
                proven_subgroup_order = of_complete;
            }
            order_factors = of;
            order = Some(ord);
        }
    } else if p_is_prime {
        let allowed = budget.remaining().min(2_000_000);
        let mut ops_budget = allowed;
        let (factors, complete) = if allowed == 0 {
            (BTreeMap::new(), false)
        } else {
            factor_integer(&(&t.p - BigInt::one()), &mut ops_budget)
        };
        budget.used_ops = budget.used_ops.saturating_add(allowed - ops_budget);
        if allowed == 0 {
            *budget_limited = true;
            bounds.push("DLP p-1 factorization skipped: budget exhausted".to_string());
        } else if ops_budget == 0 && !complete {
            *budget_limited = true;
            bounds.push("DLP p-1 factorization stopped at budget limit".to_string());
        }
        if !factors.is_empty() {
            bounds.push(format!(
                "factored p-1 into {} candidate factor(s){}",
                factors.len(),
                if complete { "" } else { " (incomplete)" }
            ));
        }
        if complete {
            let mut ord = &t.p - BigInt::one();
            for q in factors.keys() {
                while (&ord % q).is_zero()
                    && g.modpow(&(&ord / q), &t.p).is_one()
                {
                    ord /= q;
                }
            }
            order = Some(ord);
            order_factors = factors;
            proven_subgroup_order = true;
        } else {
            // Check if g already lies in the smooth subgroup found so far.
            let mut smooth_prod = BigInt::one();
            for (q, exp) in &factors {
                if is_probable_prime(q) {
                    smooth_prod *= q.pow(*exp);
                }
            }
            if smooth_prod > BigInt::one() && g.modpow(&smooth_prod, &t.p).is_one() {
                let mut ord = smooth_prod;
                for q in factors.keys() {
                    if !is_probable_prime(q) {
                        continue;
                    }
                    while (&ord % q).is_zero()
                        && g.modpow(&(&ord / q), &t.p).is_one()
                    {
                        ord /= q;
                    }
                }
                order = Some(ord);
                order_factors = factors;
                proven_subgroup_order = true;
            }
        }
    } else {
        // Composite modulus p: never assume group order is p - 1; compute
        // Carmichael's lambda(p) when p factors cleanly.
        bounds.push("DLP modulus p is composite (group order is not p - 1)".to_string());
        let allowed = budget.remaining().min(500_000);
        let mut ops_budget = allowed;
        let (p_factors, p_complete) = if allowed == 0 {
            (BTreeMap::new(), false)
        } else {
            factor_integer(&t.p, &mut ops_budget)
        };
        budget.used_ops = budget.used_ops.saturating_add(allowed - ops_budget);
        if p_complete {
            let mut lambda = BigInt::one();
            for (r, e) in &p_factors {
                let phi_re = if *r == BigInt::from(2u32) && *e >= 3 {
                    BigInt::one() << ((*e - 2) as usize)
                } else {
                    r.pow(*e - 1) * (r - BigInt::one())
                };
                lambda = (&lambda / lambda.gcd(&phi_re)) * &phi_re;
            }
            let mut l_ops = budget.remaining().min(500_000);
            let l_allowed = l_ops;
            let (lf, lf_complete) = factor_integer(&lambda, &mut l_ops);
            budget.used_ops = budget.used_ops.saturating_add(l_allowed - l_ops);
            if lf_complete && g.modpow(&lambda, &t.p).is_one() {
                let mut ord = lambda;
                for q in lf.keys() {
                    while (&ord % q).is_zero()
                        && g.modpow(&(&ord / q), &t.p).is_one()
                    {
                        ord /= q;
                    }
                }
                order = Some(ord);
                order_factors = lf;
                proven_subgroup_order = true;
            }
        }
    }
    DlogOrderInfo {
        order,
        order_factors,
        explicit_order_invalid,
        proven_subgroup_order,
    }
}

pub(super) fn lenient_small_prime_power_solve(
    g: &BigInt,
    h: &BigInt,
    p: &BigInt,
    order: &BigInt,
    factors: &BTreeMap<BigInt, u32>,
    budget: &mut AttackBudget,
    budget_limited: &mut bool,
    searched: &mut Vec<String>,
    bounds: &mut Vec<String>,
) -> Option<BigInt> {
    if *order <= BigInt::one() {
        bounds.push("DLP PH skipped: order <= 1".to_string());
        return None;
    }
    // Only attempt when order factorizes completely into probable primes.
    let mut ord = order.clone();
    let mut prime_powers: Vec<(BigInt, u32)> = Vec::new();
    for (q, _) in factors {
        if ord.is_one() {
            break;
        }
        if !is_probable_prime(q) {
            if (&ord % q).is_zero() {
                bounds.push(format!(
                    "DLP PH skipped: unfactored composite cofactor ({} bits)",
                    q.bits()
                ));
                return None;
            }
            continue;
        }
        let mut e = 0u32;
        while (&ord % q).is_zero() {
            ord /= q;
            e += 1;
        }
        if e > 0 {
            prime_powers.push((q.clone(), e));
        }
    }
    if !ord.is_one() {
        bounds.push(format!(
            "DLP order remaining unfactored cofactor bits {}",
            ord.bits()
        ));
        return None;
    }
    searched.push("DLP Pohlig-Hellman prime-power split + CRT".to_string());
    bounds.push(format!("PH over {} prime-power factor(s)", prime_powers.len()));

    let mut residues: Vec<(BigInt, BigInt)> = Vec::new(); // (x mod q^e, q^e)
    for (q, e) in prime_powers {
        let q_e = q.pow(e);
        let Some(q_u64) = q.to_u64() else {
            bounds.push("DLP PH skipped: prime factor does not fit u64".to_string());
            return None;
        };
        let max_factor = 1u64 << 24;
        if q_u64 > max_factor {
            bounds.push(format!("DLP PH skipped: prime factor {q_u64} > 2^24 budget"));
            return None;
        }
        let gamma = g.modpow(&(order / &q), p); // order q (fixed base for all p-adic digits)
        let mut x_partial = BigInt::zero();
        let mut ok = true;
        for j in 0..e {
            let qj = q.pow(j);
            let qj1 = q.pow(j + 1);
            let g_inv_x = {
                let gx = g.modpow(&x_partial, p);
                mod_inv(&gx, p)?
            };
            let base = mod_norm(&(h * &g_inv_x), p);
            let exp = order / &qj1;
            let hj = base.modpow(&exp, p);
            let digit_cost = if q_u64 <= 1_000_000 {
                bsgs_cost(q_u64)
            } else {
                200_000
            };
            if !budget.charge(digit_cost) {
                *budget_limited = true;
                bounds.push("DLP PH skipped: attack budget exhausted".to_string());
                return None;
            }
            let digit = if q_u64 <= 1_000_000 {
                bsgs_mod_p(&gamma, &hj, p, q_u64)
            } else {
                // Pollard-rho for larger prime-order digits.
                pollard_rho_mod_p(&gamma, &hj, p, &q, 200_000).and_then(|b| b.to_u64())
            };
            let Some(digit) = digit else {
                ok = false;
                break;
            };
            x_partial += BigInt::from(digit) * &qj;
        }
        if !ok {
            return None;
        }
        residues.push((mod_norm(&x_partial, &q_e), q_e));
    }
    // CRT combine: x = sum r_i * M_i * inv(M_i mod m_i) mod order
    let mut x = BigInt::zero();
    let m_total = order;
    for (ri, mi) in &residues {
        let big_m: BigInt = m_total / mi;
        let inv = mod_inv(&big_m, mi)?;
        x += ri * &big_m * inv;
    }
    Some(mod_norm(&x, m_total))
}


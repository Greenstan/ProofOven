//! Partial private-exponent (d MSB/LSB) bounded recovery helpers.

use super::math_util::{mod_inv, mod_norm, verify_rsa_factors};
use super::types_report::AttackBudget;
use super::types_targets::PartialPrimeHint;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, ToPrimitive, Zero};
use proofoven_lattice::factor_from_private_exponent;
use std::collections::BTreeSet;

fn d_probe_matches(n: &BigInt, e: &BigInt, d: &BigInt) -> bool {
    if d <= &BigInt::zero() {
        return false;
    }
    let two = BigInt::from(2u32);
    if !n.gcd(&two).is_one() {
        return false;
    }
    two.modpow(e, n).modpow(d, n) == two
}

fn verify_recovered_private_d(
    n: &BigInt,
    e: &BigInt,
    d: &BigInt,
) -> Option<(BigInt, BigInt)> {
    let (p, q) = factor_from_private_exponent(n, e, d)?;
    if verify_rsa_factors(n, e, &p, &q, Some(d)) { Some((p, q)) } else { None }
}

pub(super) fn try_partial_d_msb(
    n: &BigInt,
    e: &BigInt,
    hint: &PartialPrimeHint,
    budget: &mut AttackBudget,
    exhausted: &mut bool,
) -> Option<(BigInt, BigInt, BigInt)> {
    let total_bits = hint.p_bits.unwrap_or(n.bits() as usize);
    if hint.bits == 0 || hint.bits >= total_bits || total_bits > 4096 {
        return None;
    }
    let shift = total_bits - hint.bits;
    let base = &hint.value << shift;
    let range = BigInt::one() << shift;
    if base.is_zero() {
        return None;
    }
    // Fast exact scan for small unknown suffix widths (works identically for
    // both d = e^-1 mod phi(n) and FIPS/PKCS#1 d = e^-1 mod lcm(p-1, q-1)).
    if shift <= 20 {
        let upper_u64 = 1u64 << shift;
        let start = if base.is_even() { 1u64 } else { 0u64 };
        for x in (start..upper_u64).step_by(2) {
            if budget.remaining() == 0 {
                *exhausted = true;
                return None;
            }
            budget.used_ops += 1;
            let d = &base + BigInt::from(x);
            if d_probe_matches(n, e, &d)
                && let Some((p, q)) = verify_recovered_private_d(n, e, &d)
            {
                return Some((p, q, d));
            }
        }
        if e.is_even() {
            let even_start = if base.is_even() { 0u64 } else { 1u64 };
            for x in (even_start..upper_u64).step_by(2) {
                if budget.remaining() == 0 {
                    *exhausted = true;
                    return None;
                }
                budget.used_ops += 1;
                let d = &base + BigInt::from(x);
                if d_probe_matches(n, e, &d)
                    && let Some((p, q)) = verify_recovered_private_d(n, e, &d)
                {
                    return Some((p, q, d));
                }
            }
        }
        return None;
    }
    let center = ((e * &base - BigInt::one()) / n).to_u64().unwrap_or(0);
    let k_radius = 128u64;
    let upper = range;
    let mut visited: BTreeSet<u64> = BTreeSet::new();
    let mut k_candidates: Vec<u64> = Vec::new();
    let lo = center.saturating_sub(k_radius).max(1);
    let hi = center.saturating_add(k_radius);
    for k_u64 in lo..=hi {
        if visited.insert(k_u64) {
            k_candidates.push(k_u64);
        }
    }
    // Also cover lcm(p-1, q-1) = phi(n) / g where g = gcd(p-1, q-1) >= 2 is even.
    if let Some(e_u64) = e.to_u64()
        && e_u64 <= 65_537
    {
        for mult in (2u64..=64).step_by(2) {
            let c_m = center.saturating_mul(mult);
            for k_u64 in c_m.saturating_sub(16).max(1)..=c_m.saturating_add(16).min(e_u64) {
                if visited.insert(k_u64) {
                    k_candidates.push(k_u64);
                }
            }
        }
        for k_u64 in 1..e_u64 {
            if visited.insert(k_u64) {
                k_candidates.push(k_u64);
            }
        }
    } else {
        for mult in (2u64..=64).step_by(2) {
            let c_m = center.saturating_mul(mult);
            for k_u64 in c_m.saturating_sub(16).max(1)..=c_m.saturating_add(16) {
                if visited.insert(k_u64) {
                    k_candidates.push(k_u64);
                }
            }
        }
    }
    for k_u64 in k_candidates {
        let k = BigInt::from(k_u64);
        // d ≡ e^{-1} (mod k); if gcd(e,k) != 1 no solution exists.
        let Some(residue) = mod_inv(e, &k) else { continue };
        let base_mod_k = mod_norm(&base, &k);
        let x0 = mod_norm(&(&residue - &base_mod_k), &k);
        if x0 >= upper {
            continue;
        }
        let mut x = x0;
        while x < upper {
            if budget.remaining() == 0 {
                *exhausted = true;
                return None;
            }
            budget.used_ops += 1;
            let d = &base + &x;
            if d_probe_matches(n, e, &d)
                && let Some((p, q)) = verify_recovered_private_d(n, e, &d)
            {
                return Some((p, q, d));
            }
            x += &k;
        }
    }
    if budget.remaining() == 0 {
        *exhausted = true;
    }
    None
}

pub(super) fn try_partial_d_lsb(
    n: &BigInt,
    e: &BigInt,
    hint: &PartialPrimeHint,
    budget: &mut AttackBudget,
    exhausted: &mut bool,
) -> Option<(BigInt, BigInt, BigInt)> {
    let total_bits = hint.p_bits.unwrap_or(n.bits() as usize);
    if hint.bits == 0 || hint.bits >= total_bits || total_bits > 4096 {
        return None;
    }
    // Only feasible when e is small enough to enumerate k in [1, e).
    let e_u64 = e.to_u64()?;
    if e_u64 > 65_537 {
        return None;
    }
    let two_l = BigInt::one() << hint.bits;
    let base = mod_norm(&hint.value, &two_l);
    let d_bound = BigInt::one() << total_bits.min(4096);
    for k_u64 in 1..e_u64 {
        if budget.remaining() == 0 {
            *exhausted = true;
            return None;
        }
        let k = BigInt::from(k_u64);
        let Some(residue) = mod_inv(e, &k) else { continue };
        // Solve d = base + 2^l * q ≡ residue (mod k).
        let g = two_l.gcd(&k);
        let diff = &residue - &base;
        if !(&diff % &g).is_zero() {
            continue;
        }
        let mod_k = &k / &g;
        if mod_k.is_zero() {
            continue;
        }
        let lhs = &two_l / &g;
        let rhs = &diff / &g;
        let Some(lhs_inv) = mod_inv(&lhs, &mod_k) else { continue };
        let q0 = mod_norm(&(&rhs * lhs_inv), &mod_k);
        let step = &two_l * &mod_k;
        let mut d = &base + &two_l * &q0;
        while d < d_bound {
            if budget.remaining() == 0 {
                *exhausted = true;
                return None;
            }
            budget.used_ops += 1;
            if d > BigInt::zero()
                && d_probe_matches(n, e, &d)
                && let Some((p, q)) = verify_recovered_private_d(n, e, &d)
            {
                return Some((p, q, d));
            }
            d += &step;
        }
    }
    if budget.remaining() == 0 {
        *exhausted = true;
    }
    None
}


//! Discrete logarithm checks (BSGS, Pohlig-Hellman, and Pollard-rho fallback).

use super::dlog_pohlig::{lenient_small_prime_power_solve, resolve_dlog_order};
use super::math_util::{bsgs_cost, is_probable_prime, mod_norm, verify_dlog};
use super::types_report::{
    AttackBudget, AuditPolicy, CheckResult, CheckStatus, TargetAuditReport,
};
use super::types_targets::DiscreteLogTarget;
use super::witness_helpers::{build_witness, horizon_for, warning_diagnostic};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Zero};
use proofoven_lattice::{bsgs_mod_p, pollard_rho_mod_p};

pub(super) fn audit_dlog(
    t: &DiscreteLogTarget,
    policy: &AuditPolicy,
    budget: &mut AttackBudget,
    fallback_name: &str,
) -> TargetAuditReport {
    let target_name = t.label.clone().unwrap_or_else(|| fallback_name.to_string());
    let mut checks = Vec::new();
    let mut witnesses = Vec::new();
    let mut diagnostics = Vec::new();
    let mut searched = Vec::new();
    let mut bounds = Vec::new();
    let unmodeled = vec![
        "Index calculus / NFS discrete log for large prime fields".to_string(),
        "Elliptic-curve / generic group DLP beyond BSGS/Pollard-rho budget".to_string(),
        "Small-subgroup / invalid-curve attacks".to_string(),
    ];

    let g = if t.p > BigInt::one() {
        mod_norm(&t.g, &t.p)
    } else {
        BigInt::zero()
    };
    let g_gcd = if t.p > BigInt::one() && !g.is_zero() {
        g.gcd(&t.p)
    } else {
        BigInt::zero()
    };
    if t.p <= BigInt::one() {
        let msg = format!("DLP modulus p={} is <= 1 (invalid)", t.p);
        checks.push(CheckResult::warning("DLP input validation", "W_KEY_DLOG_INVALID", &msg));
        diagnostics.push(warning_diagnostic(
            "W_KEY_DLOG_INVALID",
            &msg,
            &["Use a prime modulus p with prime-order subgroup >= policy minimum".to_string()],
        ));
    } else if g.is_zero() {
        let msg = "DLP generator g == 0 mod p (invalid)".to_string();
        checks.push(CheckResult::warning("DLP input validation", "W_KEY_DLOG_INVALID", &msg));
        diagnostics.push(warning_diagnostic(
            "W_KEY_DLOG_INVALID",
            &msg,
            &["Choose a non-zero generator g of a large prime-order subgroup".to_string()],
        ));
    } else if !g_gcd.is_one() {
        let msg = format!(
            "DLP generator g is not coprime to modulus p (gcd(g, p) = {g_gcd} > 1): g is not in Z_p^*"
        );
        checks.push(CheckResult::warning("DLP input validation", "W_KEY_DLOG_INVALID", &msg));
        diagnostics.push(warning_diagnostic(
            "W_KEY_DLOG_INVALID",
            &msg,
            &["Use an odd prime modulus p and a generator g with gcd(g, p) == 1".to_string()],
        ));
    } else if t.p.is_even() {
        let msg = format!(
            "DLP modulus p ({}-bit) is even (invalid DH/DLP modulus; expected an odd prime)",
            t.p.bits()
        );
        checks.push(CheckResult::warning("DLP input validation", "W_KEY_DLOG_INVALID", &msg));
        diagnostics.push(warning_diagnostic(
            "W_KEY_DLOG_INVALID",
            &msg,
            &["Use an odd prime modulus p with a large prime-order subgroup".to_string()],
        ));
    } else {
        let p_bits = t.p.bits();
        let eff_order_bits = t
            .order
            .as_ref()
            .filter(|o| **o > BigInt::one())
            .map(|o| o.bits())
            .unwrap_or(p_bits);
        bounds.push(format!("DLP p = {p_bits} bits"));
        if eff_order_bits < policy.min_ec_order_bits as u64 {
            let msg = format!(
                "DLP group/order size is {eff_order_bits} bits, below policy minimum {} bits",
                policy.min_ec_order_bits
            );
            checks.push(CheckResult::warning("DLP group size policy", "W_KEY_DLOG_SMALL", &msg));
            diagnostics.push(warning_diagnostic(
                "W_KEY_DLOG_SMALL",
                &msg,
                &[format!(
                    "Use a prime-order group of at least {} bits",
                    policy.min_ec_order_bits
                )],
            ));
        }

        let h = mod_norm(&t.h, &t.p);
        let p_is_prime = is_probable_prime(&t.p);
        if !p_is_prime {
            let msg = format!(
                "DLP modulus p ({p_bits}-bit) failed deterministic Miller-Rabin probable-prime check (composite modulus is invalid for prime-field DLP)"
            );
            checks.push(CheckResult::warning(
                "DLP input validation",
                "W_KEY_DLOG_INVALID",
                &msg,
            ));
            diagnostics.push(warning_diagnostic(
                "W_KEY_DLOG_INVALID",
                &msg,
                &["Use an odd prime modulus p with a large prime-order subgroup".to_string()],
            ));
        } else if let Some(o) = &t.order {
            if *o <= BigInt::one() || !((&t.p - BigInt::one()) % o).is_zero() || !g.modpow(o, &t.p).is_one() {
                let msg = format!(
                    "DLP explicit order is inconsistent with prime modulus p (require order > 1, order | p-1, and g^order == 1 mod p)"
                );
                checks.push(CheckResult::warning(
                    "DLP input validation",
                    "W_KEY_DLOG_INVALID",
                    &msg,
                ));
                diagnostics.push(warning_diagnostic(
                    "W_KEY_DLOG_INVALID",
                    &msg,
                    &["Supply a valid subgroup order dividing p - 1 with g^order == 1 (mod p)".to_string()],
                ));
            }
        }
        let mut recovered: Option<BigInt> = None;
        let mut budget_limited = false;

        // Direct bounded BSGS when an explicit bound is given (gcd(g, p) == 1 verified above).
        if let Some(ob) = t.order_bound {
            bounds.push(format!("BSGS order_bound = {ob}"));
            let max_order = 1u64 << policy.max_dlog_order_bits.min(42);
            if ob <= max_order {
                let cost = bsgs_cost(ob);
                if !budget.charge(cost) {
                    budget_limited = true;
                    bounds.push(format!(
                        "DLP BSGS (order_bound={ob}) skipped: budget exhausted"
                    ));
                } else {
                    searched.push(format!("DLP BSGS (order <= {ob})"));
                    if let Some(x) = bsgs_mod_p(&g, &h, &t.p, ob) {
                        let x_big = BigInt::from(x);
                        if verify_dlog(&t.g, &t.h, &t.p, &x_big) {
                            recovered = Some(x_big);
                        }
                    }
                }
            } else {
                checks.push(CheckResult::skipped(
                    "DLP BSGS",
                    format!("order bound {ob} exceeds policy 2^{}", policy.max_dlog_order_bits),
                ));
            }
        }

        // Cheap bounded small-subgroup confinement scan when no explicit order is
        // supplied (handles order-5 etc. even when p-1 factorization is incomplete
        // or p is composite). Respects policy.max_dlog_order_bits.
        let small_bound = (1u64 << policy.max_dlog_order_bits.min(16)).min(65_536);
        if recovered.is_none() && t.order.is_none() && small_bound >= 4 {
            let cost = bsgs_cost(small_bound);
            if budget.charge(cost) {
                searched.push(format!("DLP small-subgroup BSGS (order <= {small_bound})"));
                if let Some(x) = bsgs_mod_p(&g, &h, &t.p, small_bound) {
                    let x_big = BigInt::from(x);
                    if verify_dlog(&t.g, &t.h, &t.p, &x_big) {
                        recovered = Some(x_big);
                    }
                }
            }
        }

        // Smooth group-order Pohlig-Hellman (explicit order, factored p-1 for prime p,
        // or Carmichael lambda(p) for odd composite p with gcd(g, p) == 1).
        if recovered.is_none() {
            let super::dlog_pohlig::DlogOrderInfo {
                order,
                order_factors,
                explicit_order_invalid,
                proven_subgroup_order,
            } = resolve_dlog_order(
                t,
                &g,
                p_is_prime,
                budget,
                &mut budget_limited,
                &mut checks,
                &mut searched,
                &mut bounds,
            );

            match order {
                None => {
                    if !explicit_order_invalid && p_is_prime {
                        checks.push(CheckResult::skipped(
                            "DLP Pohlig-Hellman",
                            "p-1 factorization incomplete and no explicit order supplied",
                        ));
                    } else if !explicit_order_invalid && !p_is_prime {
                        checks.push(CheckResult::skipped(
                            "DLP Pohlig-Hellman",
                            "composite modulus p could not be factored into a complete group order",
                        ));
                    }
                }
                Some(order) => {
                    if proven_subgroup_order && h.modpow(&order, &t.p) != BigInt::one() {
                        checks.push(CheckResult::passed(
                            "DLP subgroup membership",
                            "h is not in the subgroup generated by g (no DLP solution)",
                        ));
                    } else {
                        if let Ok(ord_u64) = u64::try_from(&order) {
                            let max_bsgs = 1u64 << policy.max_dlog_order_bits.min(42);
                            if ord_u64 <= max_bsgs {
                                let cost = bsgs_cost(ord_u64);
                                if !budget.charge(cost) {
                                    budget_limited = true;
                                    bounds.push(format!(
                                        "DLP BSGS over actual order {ord_u64} skipped: budget exhausted"
                                    ));
                                    checks.push(CheckResult::skipped(
                                        "DLP BSGS",
                                        "attack budget exhausted",
                                    ));
                                } else {
                                    searched.push(format!(
                                        "DLP BSGS over actual order <= {ord_u64}"
                                    ));
                                    if let Some(x) = bsgs_mod_p(&g, &h, &t.p, ord_u64) {
                                        let x_big = BigInt::from(x);
                                        if verify_dlog(&t.g, &t.h, &t.p, &x_big) {
                                            recovered = Some(x_big);
                                        }
                                    }
                                }
                            }
                        }
                        if recovered.is_none()
                            && let Some(x) = lenient_small_prime_power_solve(
                                &g,
                                &h,
                                &t.p,
                                &order,
                                &order_factors,
                                budget,
                                &mut budget_limited,
                                &mut searched,
                                &mut bounds,
                            )
                            && verify_dlog(&t.g, &t.h, &t.p, &x)
                        {
                            recovered = Some(x);
                        }
                    }
                }
            }
        }

        // Memoryless Pollard-rho fallback for explicit orders that were not
        // solved by bounded BSGS or Pohlig-Hellman.
        if recovered.is_none()
            && let Some(order) = &t.order
            && *order > BigInt::one()
        {
            let steps = budget.remaining().min(300_000) as usize;
            if steps == 0 {
                budget_limited = true;
                bounds.push("DLP Pollard-rho fallback skipped: budget exhausted".to_string());
            } else if !budget.charge(steps as u64) {
                budget_limited = true;
                bounds.push("DLP Pollard-rho fallback skipped: budget exhausted".to_string());
            } else {
                searched.push(format!(
                    "DLP Pollard-rho memoryless fallback (explicit order bits={}, steps={steps})",
                    order.bits()
                ));
                if let Some(x) = pollard_rho_mod_p(&g, &h, &t.p, order, steps)
                    && verify_dlog(&t.g, &t.h, &t.p, &x)
                {
                    recovered = Some(x);
                }
            }
        }

        if let Some(x) = recovered {
            let summary = format!(
                "Discrete logarithm recovered for target `{target_name}` (g^x == h mod p verified)"
            );
            let w = build_witness(
                "BRK-DLP-SMALL",
                "KeyRecovery",
                &target_name,
                &summary,
                format!("x=0x{:x}", x),
                vec![
                    format!("solved DLP mod p (order bits <= {})", t.p.bits()),
                    "independently verified g^x == h (mod p)".to_string(),
                ],
                vec![format!(
                    "Use a prime-order group of at least {} bits and avoid smooth p-1",
                    policy.min_ec_order_bits
                )],
            );
            checks.push(CheckResult::broken("DLP targeted attacks", "BRK-DLP-SMALL", &summary));
            witnesses.push(w);
        } else if budget_limited {
            checks.push(CheckResult::skipped(
                "DLP targeted attacks",
                "one or more checks skipped: attack budget exhausted",
            ));
        } else if checks.iter().all(|c| !matches!(c.status, CheckStatus::Skipped { .. })) {
            checks.push(CheckResult::passed(
                "DLP targeted attacks",
                "no discrete log recovered within BSGS/Pohlig-Hellman/Pollard-rho budget",
            ));
        }
    }
    let has_witness = !witnesses.is_empty();
    TargetAuditReport {
        target_name,
        target_kind: "discrete_log".to_string(),
        checks,
        witnesses,
        diagnostics,
        horizon: horizon_for(searched, bounds, unmodeled, has_witness),
    }
}



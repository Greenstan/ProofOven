//! Basic RSA factoring checks: trivial/GCD, trial division, Fermat, Wiener,
//! supplied private/CRT exponent leakage, and bounded partial-d recovery.

use super::math_util::{isqrt_big, verify_rsa_factors};
use super::partial_d::{try_partial_d_lsb, try_partial_d_msb};
use super::rsa_validate_multi::rsa_repair;
use super::types_report::{AttackBudget, CheckResult};
use super::types_targets::RsaKeyTarget;
use super::witness_helpers::build_witness;
use crate::witness::AttackWitness;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, ToPrimitive, Zero};
use proofoven_lattice::{
    factor_from_crt_exponent, factor_from_private_exponent, wiener_continued_fraction_check,
};

#[allow(clippy::too_many_arguments)]
pub(super) fn try_supplied_secret_factor(
    t: &RsaKeyTarget,
    name: &str,
    attack_code: &str,
    check_name: &str,
    summary: &str,
    steps: Vec<String>,
    pair: Option<(BigInt, BigInt)>,
    checks: &mut Vec<CheckResult>,
    witnesses: &mut Vec<AttackWitness>,
) {
    if let Some((p, q)) = pair
        && verify_rsa_factors(&t.n, &t.e, &p, &q, None)
        && !witnesses.iter().any(|w| w.attack_id == attack_code)
    {
        let w = build_witness(
            attack_code,
            "KeyRecovery",
            name,
            summary,
            format!("p=0x{:x}, q=0x{:x}", p, q),
            steps,
            rsa_repair(),
        );
        checks.push(CheckResult::broken(check_name, attack_code, summary));
        witnesses.push(w);
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn rsa_factor_basic(
    t: &RsaKeyTarget,
    name: &str,
    n_bits: u64,
    owner_key_validation: bool,
    crt_consistent: bool,
    supplied_private: bool,
    budget: &mut AttackBudget,
    budget_skipped: &mut bool,
    checks: &mut Vec<CheckResult>,
    witnesses: &mut Vec<AttackWitness>,
    searched: &mut Vec<String>,
    bounds: &mut Vec<String>,
) {
    // Trivial / small-factor checks.
    searched.push("RSA trivial factor / gcd(n,e) check".to_string());
    if t.n.is_even() {
        let p = BigInt::from(2u64);
        let q = &t.n / &p;
        if verify_rsa_factors(&t.n, &t.e, &p, &q, None) {
            let summary = format!("RSA modulus for target `{name}` is even and trivially factorable");
            let w = build_witness(
                "BRK-RSA-GCD",
                "KeyRecovery",
                name,
                &summary,
                format!("p=0x{:x}, q=0x{:x}", p, q),
                vec!["checked p=2 divides n and p*q=n".to_string()],
                rsa_repair(),
            );
            checks.push(CheckResult::broken("RSA small factors", "BRK-RSA-GCD", &summary));
            witnesses.push(w);
        }
    }

    let g = t.n.gcd(&t.e);
    if g > BigInt::one() && g < t.n {
        let q = &t.n / &g;
        if verify_rsa_factors(&t.n, &t.e, &g, &q, None) {
            let summary = format!(
                "RSA public exponent shares factor with modulus for target `{name}`"
            );
            let w = build_witness(
                "BRK-RSA-GCD",
                "KeyRecovery",
                name,
                &summary,
                format!("p=0x{:x}, q=0x{:x}", g, q),
                vec!["computed gcd(n, e) > 1 and verified p*q == n".to_string()],
                rsa_repair(),
            );
            checks.push(CheckResult::broken("RSA small factors", "BRK-RSA-GCD", &summary));
            witnesses.push(w);
        }
    }

    // Trial division for small factors (deterministically budget-charged).
    if budget.remaining() == 0 {
        *budget_skipped = true;
        bounds.push("RSA trial division <= 200000 skipped: budget exhausted".to_string());
    } else {
        bounds.push("RSA trial division <= 200000".to_string());
        searched.push("RSA trial division <= 200000".to_string());
        let mut d = BigInt::from(3u64);
        let limit = BigInt::from(200_000u64);
        let mut found = None;
        let mut stopped_at_budget = false;
        while d < limit {
            if !budget.charge(1) {
                stopped_at_budget = true;
                break;
            }
            if (&t.n % &d).is_zero() {
                found = Some(d.clone());
                break;
            }
            d += 2u64;
        }
        if stopped_at_budget {
            *budget_skipped = true;
            bounds.push(format!(
                "RSA trial division stopped at budget limit after divisors < 0x{:x}",
                d
            ));
        }
        if let Some(p) = found {
            let q = &t.n / &p;
            if verify_rsa_factors(&t.n, &t.e, &p, &q, None) {
                let summary = format!(
                    "RSA modulus for target `{name}` has a small factor recovered by trial division"
                );
                let w = build_witness(
                    "BRK-RSA-GCD",
                    "KeyRecovery",
                    name,
                    &summary,
                    format!("p=0x{:x}, q=0x{:x}", p, q),
                    vec![format!("found small factor p=0x{:x} and verified p*q=n", p)],
                    rsa_repair(),
                );
                checks.push(CheckResult::broken("RSA small factors", "BRK-RSA-GCD", &summary));
                witnesses.push(w);
            }
        }
    }

    // Fermat close-prime check.
    if budget.remaining() == 0 {
        *budget_skipped = true;
        bounds.push(
            "RSA Fermat close-prime <= 4096 iterations skipped: budget exhausted".to_string(),
        );
    } else {
        searched.push("RSA Fermat close-prime check (<= 4096 iterations)".to_string());
        let a0 = isqrt_big(&t.n).unwrap_or_else(|| t.n.sqrt() + 1);
        let mut a = a0;
        if &a * &a < t.n {
            a += 1;
        }
        let mut found = None;
        let mut iterations = 0usize;
        let mut stopped_at_budget = false;
        for _ in 0..4096 {
            if !budget.charge(1) {
                stopped_at_budget = true;
                break;
            }
            iterations += 1;
            let a2 = &a * &a;
            if let Some(b) = isqrt_big(&(a2 - &t.n)) {
                let p = &a - &b;
                let q = &a + &b;
                if p > BigInt::one() && q > BigInt::one() && &p * &q == t.n {
                    found = Some((p, q));
                    break;
                }
            }
            a += 1;
        }
        bounds.push(format!("RSA Fermat iterations searched = {iterations}"));
        if stopped_at_budget {
            *budget_skipped = true;
            bounds.push("RSA Fermat close-prime check stopped at budget limit".to_string());
        }
        if let Some((p, q)) = found
            && verify_rsa_factors(&t.n, &t.e, &p, &q, None)
        {
            let summary = format!("RSA close primes for target `{name}` recovered by Fermat check");
            let w = build_witness(
                "BRK-RSA-GCD",
                "KeyRecovery",
                name,
                &summary,
                format!("p=0x{:x}, q=0x{:x}", p, q),
                vec!["searched |p-q| via Fermat a^2 - n = b^2".to_string()],
                rsa_repair(),
            );
            checks.push(CheckResult::broken("RSA small factors", "BRK-RSA-GCD", &summary));
            witnesses.push(w);
        }
    }

    // Wiener small private exponent.
    if budget.remaining() == 0 {
        *budget_skipped = true;
        bounds.push("RSA Wiener continued fractions skipped: budget exhausted".to_string());
    } else if !budget.charge((n_bits / 64).max(1)) {
        *budget_skipped = true;
        bounds.push("RSA Wiener continued fractions skipped: budget exhausted".to_string());
    } else {
        searched.push(format!(
            "RSA Wiener continued fractions (d < (1/3) N^(1/4)) on {n_bits}-bit modulus"
        ));
        if let Some(w) = wiener_continued_fraction_check(&t.n, &t.e)
            && verify_rsa_factors(&t.n, &t.e, &w.p, &w.q, Some(&w.d))
        {
            let summary = format!(
                "RSA small private exponent recovered for target `{name}` via Wiener continued fractions"
            );
            let wit = build_witness(
                "BRK-RSA-WIENER",
                "KeyRecovery",
                name,
                &summary,
                format!("p=0x{:x}, q=0x{:x}, d=0x{:x}", w.p, w.q, w.d),
                vec![
                    "expanded e/N continued fraction convergents k/d".to_string(),
                    "solved quadratic for p,q and verified p*q=n, e*d mod lcm(p-1,q-1)=1".to_string(),
                ],
                rsa_repair(),
            );
            checks.push(CheckResult::broken("RSA Wiener small-d", "BRK-RSA-WIENER", &summary));
            witnesses.push(wit);
        }
    }

    if owner_key_validation && crt_consistent && supplied_private {
        bounds.push(
            "RSA supplied private/CRT components validated for owner key consistency; leak-exploitation checks on full d/dp/dq skipped in key-selection mode"
                .to_string(),
        );
    } else {
        if let Some(d) = &t.d {
            if budget.remaining() == 0 || !budget.charge((n_bits / 64).max(4)) {
                *budget_skipped = true;
                bounds.push("RSA factor recovery from supplied d skipped: budget exhausted".to_string());
            } else {
                searched.push("RSA factor recovery from supplied private exponent d (e*d-1 splitting)".to_string());
                let pair = factor_from_private_exponent(&t.n, &t.e, d);
                try_supplied_secret_factor(
                    t,
                    name,
                    "BRK-RSA-D-LEAK",
                    "RSA factor from private exponent",
                    &format!("RSA factors recovered for target `{name}` from supplied private exponent d"),
                    vec![
                        "used e*d - 1 = 2^s * r and Miller square-root-of-1 splitting with fixed bases".to_string(),
                        "verified recovered p*q == n".to_string(),
                    ],
                    pair,
                    checks,
                    witnesses,
                );
            }
        }
        if let Some(dp) = &t.dp {
            if budget.remaining() == 0 || !budget.charge((n_bits / 64).max(4)) {
                *budget_skipped = true;
                bounds.push("RSA factor recovery from supplied dp skipped: budget exhausted".to_string());
            } else {
                searched.push("RSA factor recovery from supplied dp (gcd(a^(e*dp)-a, n))".to_string());
                let pair = factor_from_crt_exponent(&t.n, &t.e, dp);
                try_supplied_secret_factor(
                    t,
                    name,
                    "BRK-RSA-CRT-EXPONENT-LEAK",
                    "RSA factor from CRT exponent dp",
                    &format!("RSA factors recovered for target `{name}` from supplied dp"),
                    vec![
                        "computed gcd(a^(e*dp) - a, n) with fixed bases".to_string(),
                        "verified recovered p*q == n".to_string(),
                    ],
                    pair,
                    checks,
                    witnesses,
                );
            }
        }
        if let Some(dq) = &t.dq {
            if budget.remaining() == 0 || !budget.charge((n_bits / 64).max(4)) {
                *budget_skipped = true;
                bounds.push("RSA factor recovery from supplied dq skipped: budget exhausted".to_string());
            } else {
                searched.push("RSA factor recovery from supplied dq (gcd(a^(e*dq)-a, n))".to_string());
                let pair = factor_from_crt_exponent(&t.n, &t.e, dq);
                try_supplied_secret_factor(
                    t,
                    name,
                    "BRK-RSA-CRT-EXPONENT-LEAK",
                    "RSA factor from CRT exponent dq",
                    &format!("RSA factors recovered for target `{name}` from supplied dq"),
                    vec![
                        "computed gcd(a^(e*dq) - a, n) with fixed bases".to_string(),
                        "verified recovered p*q == n".to_string(),
                    ],
                    pair,
                    checks,
                    witnesses,
                );
            }
        }
    }

    // Partial private exponent d (MSB or LSB hints).
    for (hint_opt, mode) in [
        (&t.partial_d_msb, "msb"),
        (&t.partial_d_lsb, "lsb"),
    ] {
        let Some(hint) = hint_opt else { continue };
        if budget.remaining() == 0 {
            *budget_skipped = true;
            bounds.push(format!(
                "RSA partial-d ({mode}) bounded search skipped: budget exhausted"
            ));
            continue;
        }
        if !budget.charge(1000) {
            *budget_skipped = true;
            bounds.push(format!(
                "RSA partial-d ({mode}) bounded search skipped: budget exhausted"
            ));
            continue;
        }
        if mode == "lsb" && t.e.to_u64().is_none_or(|v| v > 65_537) {
            bounds.push(
                "RSA partial-d (lsb) bounded k-enumeration skipped: e exceeds supported bound 65537"
                    .to_string(),
            );
            continue;
        }
        searched.push(format!(
            "RSA partial-d ({mode}) bounded modular-residue search over k < e"
        ));
        let mut exhausted = false;
        let found = if mode == "msb" {
            try_partial_d_msb(&t.n, &t.e, hint, budget, &mut exhausted)
        } else {
            try_partial_d_lsb(&t.n, &t.e, hint, budget, &mut exhausted)
        };
        if exhausted {
            *budget_skipped = true;
            bounds.push(format!(
                "RSA partial-d ({mode}) search stopped at budget limit"
            ));
        }
        if let Some((p, q, d)) = found {
            let summary = format!(
                "RSA factors recovered for target `{name}` from partial d ({mode})"
            );
            let w = build_witness(
                "BRK-RSA-D-LEAK",
                "KeyRecovery",
                name,
                &summary,
                format!("p=0x{:x}, q=0x{:x}, d=0x{:x}", p, q, d),
                vec![
                    format!("used partial-d {mode} hint and bounded k/d residue search"),
                    "verified RSA decryption probe and p*q == n".to_string(),
                ],
                rsa_repair(),
            );
            checks.push(CheckResult::broken(
                "RSA partial private exponent",
                "BRK-RSA-D-LEAK",
                &summary,
            ));
            witnesses.push(w);
        }
    }
}

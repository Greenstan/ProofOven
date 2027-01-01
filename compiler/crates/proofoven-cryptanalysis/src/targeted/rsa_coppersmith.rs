//! RSA Coppersmith checks (partial CRT exponents, partial primes) and
//! message-recovery attacks (Franklin-Reiter, stereotyped/short-pad, small-e root).

use super::math_util::{iroot_exact_big, mod_inv, mod_norm, verify_rsa_factors};
use super::rsa_validate_multi::rsa_repair;
use super::types_report::{AttackBudget, CheckResult};
use super::types_targets::{PartialPrimeHint, RsaKeyTarget};
use super::witness_helpers::build_witness;
use crate::witness::AttackWitness;
use num_bigint::BigInt;
use num_traits::{One, Zero};
use proofoven_lattice::{
    coppersmith_factor_roots, coppersmith_small_root, factor_from_crt_exponent,
    franklin_reiter_related, RelatedMessageResult,
};

#[allow(clippy::too_many_arguments)]
pub(super) fn rsa_partial_crt_coppersmith(
    t: &RsaKeyTarget,
    name: &str,
    n_bits: u64,
    budget: &mut AttackBudget,
    budget_skipped: &mut bool,
    checks: &mut Vec<CheckResult>,
    witnesses: &mut Vec<AttackWitness>,
    searched: &mut Vec<String>,
    bounds: &mut Vec<String>,
) {
    // Partial CRT-exponent (dp/dq) hints: small-e direct Coppersmith over k in [1, e).
    for (hint_opt, is_dq) in [
        (&t.partial_dp_msb, false),
        (&t.partial_dp_lsb, false),
        (&t.partial_dq_msb, true),
        (&t.partial_dq_lsb, true),
    ] {
        let Some(hint) = hint_opt else { continue };
        let label = if is_dq { "dq" } else { "dp" };
        let mode = if std::ptr::eq(hint_opt, if is_dq { &t.partial_dq_msb } else { &t.partial_dp_msb }) {
            "msb"
        } else {
            "lsb"
        };
        let e_u32 = u32::try_from(&t.e).ok();
        let Some(e_u32) = e_u32 else {
            bounds.push(format!("RSA partial-{label} Coppersmith skipped: e does not fit u32"));
            continue;
        };
        if !(2..=64).contains(&e_u32) {
            bounds.push(format!(
                "RSA partial-{label} Coppersmith skipped: small-e k-enumeration supports e <= 64 (got {e_u32})"
            ));
            continue;
        }
        let p_bits = hint.p_bits.unwrap_or((n_bits.div_ceil(2)) as usize);
        if hint.bits == 0 || hint.bits >= p_bits || p_bits > 4096 {
            checks.push(CheckResult::skipped(
                "RSA partial CRT exponent hint",
                format!("invalid {label} hint width {} for p_bits {}", hint.bits, p_bits),
            ));
            continue;
        }
        if budget.remaining() == 0 {
            *budget_skipped = true;
            bounds.push(format!("RSA partial-{label} Coppersmith skipped: budget exhausted"));
            continue;
        }
        searched.push(format!(
            "RSA partial-{label} Coppersmith ({mode}, {e_u32}-way k enumeration)"
        ));
        let shift = p_bits - hint.bits;
        let base = if mode == "msb" {
            &hint.value << shift
        } else {
            hint.value.clone()
        };
        let scale = if mode == "msb" {
            BigInt::one()
        } else {
            BigInt::one() << hint.bits
        };
        let x_bound = if mode == "msb" {
            BigInt::one() << shift
        } else {
            BigInt::one() << shift
        };
        let denom = mod_norm(&(&t.e * &scale), &t.n);
        let Some(inv_denom) = mod_inv(&denom, &t.n) else {
            bounds.push(format!("RSA partial-{label} Coppersmith skipped: e*scale not invertible mod n"));
            continue;
        };
        let mut found_pair = None;
        for k in 1..u64::from(e_u32) {
            if !budget.charge(1000) {
                *budget_skipped = true;
                bounds.push(format!("RSA partial-{label} Coppersmith stopped at budget limit (k={k})"));
                break;
            }
            let c0 = mod_norm(
                &((&t.e * &base - BigInt::one() + BigInt::from(k)) * &inv_denom),
                &t.n,
            );
            let coeffs = vec![c0, BigInt::one()];
            let mut roots = Vec::new();
            for (m, tt) in [(3usize, 3usize), (4, 4)] {
                let mut r = coppersmith_factor_roots(&t.n, &coeffs, &x_bound, m, tt);
                roots.append(&mut r);
                roots.sort();
                roots.dedup();
                if !roots.is_empty() {
                    break;
                }
            }
            for r in roots {
                let exp_candidate = &base + &scale * &r;
                if let Some((p, q)) = factor_from_crt_exponent(&t.n, &t.e, &exp_candidate)
                    && verify_rsa_factors(&t.n, &t.e, &p, &q, None)
                {
                    found_pair = Some((p, q));
                    break;
                }
            }
            if found_pair.is_some() {
                break;
            }
        }
        if let Some((p, q)) = found_pair {
            let summary = format!(
                "RSA factors recovered for target `{name}` from partial {label} via Coppersmith"
            );
            let w = build_witness(
                "BRK-RSA-CRT-EXPONENT-LEAK",
                "KeyRecovery",
                name,
                &summary,
                format!("p=0x{:x}, q=0x{:x}", p, q),
                vec![
                    format!("enumerated CRT multiplier k in [1,{e_u32}) with {mode} {label} hint"),
                    "ran Coppersmith factor-root LLL and verified p*q == n".to_string(),
                ],
                rsa_repair(),
            );
            checks.push(CheckResult::broken(
                "RSA partial CRT exponent",
                "BRK-RSA-CRT-EXPONENT-LEAK",
                &summary,
            ));
            witnesses.push(w);
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn rsa_partial_p_and_message_attacks(
    t: &RsaKeyTarget,
    name: &str,
    n_bits: u64,
    budget: &mut AttackBudget,
    budget_skipped: &mut bool,
    checks: &mut Vec<CheckResult>,
    witnesses: &mut Vec<AttackWitness>,
    searched: &mut Vec<String>,
    bounds: &mut Vec<String>,
) {
    // Partial prime bits via Howgrave-Graham/Coppersmith factor roots.
    if t.partial_p_msb.is_some() || t.partial_p_lsb.is_some() {
        let hints: Vec<(&str, &PartialPrimeHint)> = [
            t.partial_p_msb.as_ref().map(|h| ("msb", h)),
            t.partial_p_lsb.as_ref().map(|h| ("lsb", h)),
        ]
        .into_iter()
        .flatten()
        .collect();
        let mut coppersmith_found = false;
        let mut coppersmith_attempted = false;
        let mut coppersmith_budget_stop = false;
        for (mode, hint) in hints {
            if coppersmith_found {
                break;
            }
            if budget.remaining() == 0 {
                coppersmith_budget_stop = true;
                break;
            }
            let p_bits = hint.p_bits.unwrap_or((n_bits.div_ceil(2)) as usize);
            if hint.bits == 0 || hint.bits >= p_bits || p_bits > 4096 {
                checks.push(CheckResult::skipped(
                    "RSA Coppersmith partial p bits",
                    format!("invalid hint width {} for p_bits {}", hint.bits, p_bits),
                ));
                continue;
            }
            if !budget.charge(1000) {
                coppersmith_budget_stop = true;
                *budget_skipped = true;
                break;
            }
            if !coppersmith_attempted {
                searched.push(
                    "RSA Coppersmith/Howgrave-Graham partial prime bits (MSB/LSB hints)"
                        .to_string(),
                );
                coppersmith_attempted = true;
            }
            let (coeffs, x_bound): (Vec<BigInt>, BigInt) = match mode {
                "msb" => {
                    let shift = p_bits - hint.bits;
                    let prefix = &hint.value << shift;
                    let x_bound = BigInt::one() << shift;
                    (vec![prefix, BigInt::one()], x_bound)
                }
                _ => {
                    let l = hint.bits;
                    let two_l = BigInt::one() << l;
                    let Some(inv) = mod_inv(&two_l, &t.n) else {
                        continue;
                    };
                    let c0 = mod_norm(&(&hint.value * inv), &t.n);
                    let x_bound = BigInt::one() << (p_bits - l);
                    (vec![c0, BigInt::one()], x_bound)
                }
            };
            let mut roots = Vec::new();
            for (m, tt) in [(3usize, 3usize), (4, 4), (5, 5)] {
                if budget.remaining() == 0 {
                    coppersmith_budget_stop = true;
                    *budget_skipped = true;
                    break;
                }
                let mut r = coppersmith_factor_roots(&t.n, &coeffs, &x_bound, m, tt);
                roots.append(&mut r);
                roots.sort();
                roots.dedup();
                if !roots.is_empty() {
                    break;
                }
            }
            for r in roots {
                let candidate_p = match mode {
                    "msb" => {
                        let shift = p_bits - hint.bits;
                        (&hint.value << shift) + &r
                    }
                    _ => &hint.value + ((BigInt::one() << hint.bits) * &r),
                };
                if candidate_p > BigInt::one()
                    && candidate_p < t.n
                    && (&t.n % &candidate_p).is_zero()
                {
                    let candidate_q = &t.n / &candidate_p;
                    if verify_rsa_factors(&t.n, &t.e, &candidate_p, &candidate_q, None) {
                        let summary = format!(
                            "RSA factor recovered for target `{name}` from partial prime bits via Coppersmith"
                        );
                        let w = build_witness(
                            "BRK-RSA-COPPERSMITH",
                            "KeyRecovery",
                            name,
                            &summary,
                            format!("p=0x{:x}, q=0x{:x}", candidate_p, candidate_q),
                            vec![
                                format!("built degree-1 monic polynomial from {} prime bits", mode),
                                "ran LLL on Howgrave-Graham lattice and verified p*q=n".to_string(),
                            ],
                            rsa_repair(),
                        );
                        checks.push(CheckResult::broken(
                            "RSA Coppersmith partial p bits",
                            "BRK-RSA-COPPERSMITH",
                            &summary,
                        ));
                        witnesses.push(w);
                        coppersmith_found = true;
                        break;
                    }
                }
            }
        }
        if coppersmith_budget_stop {
            *budget_skipped = true;
            bounds.push(
                "RSA Coppersmith partial-prime-bit recovery skipped/stopped: budget exhausted"
                    .to_string(),
            );
        }
    }

    // Related-message (Franklin-Reiter) and stereotyped/short-pad message recovery.
    if let (Some(c), Some(c2), Some(delta)) = (&t.c, &t.related_c, &t.related_delta)
        && let Ok(e_u32) = u32::try_from(&t.e)
        && (2..=16).contains(&e_u32)
    {
        if budget.remaining() == 0 || !budget.charge(1000) {
            *budget_skipped = true;
            bounds.push("RSA Franklin-Reiter related-message attack skipped: budget exhausted".to_string());
        } else {
            searched.push(format!("RSA Franklin-Reiter related-message attack (e={e_u32}, known delta)"));
            match franklin_reiter_related(&t.n, e_u32, c, c2, delta) {
                Some(RelatedMessageResult::Message(m)) => {
                    let summary = format!(
                        "RSA related-message plaintext recovered for target `{name}` via Franklin-Reiter"
                    );
                    let w = build_witness(
                        "BRK-RSA-FRANKLIN-REITER",
                        "MessageRecovery",
                        name,
                        &summary,
                        format!("m=0x{:x}", m),
                        vec![
                            format!("built f(x)=x^{e_u32}-c1 and g(x)=(x+delta)^{e_u32}-c2"),
                            "computed polynomial gcd over Z_n[x] and verified both ciphertext equations".to_string(),
                        ],
                        vec!["Use randomized OAEP padding so related plaintexts do not share a polynomial relation".to_string()],
                    );
                    checks.push(CheckResult::broken("RSA Franklin-Reiter", "BRK-RSA-FRANKLIN-REITER", &summary));
                    witnesses.push(w);
                }
                Some(RelatedMessageResult::Factor(p, q)) if verify_rsa_factors(&t.n, &t.e, &p, &q, None) => {
                    let summary = format!(
                        "RSA factors recovered for target `{name}` during Franklin-Reiter polynomial gcd"
                    );
                    let w = build_witness(
                        "BRK-RSA-FRANKLIN-REITER",
                        "KeyRecovery",
                        name,
                        &summary,
                        format!("p=0x{:x}, q=0x{:x}", p, q),
                        vec![
                            "leading coefficient inversion exposed a non-trivial factor of n".to_string(),
                            "verified p*q == n".to_string(),
                        ],
                        rsa_repair(),
                    );
                    checks.push(CheckResult::broken("RSA Franklin-Reiter", "BRK-RSA-FRANKLIN-REITER", &summary));
                    witnesses.push(w);
                }
                _ => {}
            }
        }
    }

    // Stereotyped/short-pad recovery: known plaintext prefix + unknown low bits.
    if let Some(c) = &t.c
        && let Ok(e_u32) = u32::try_from(&t.e)
        && (2..=11).contains(&e_u32)
    {
        let (prefix, unknown_bits) = if let (Some(pref), Some(shift)) =
            (&t.message_prefix, t.message_prefix_shift)
        {
            (pref.clone(), shift)
        } else if let Some(pad) = t.pad_bits {
            (BigInt::zero(), pad)
        } else {
            (BigInt::zero(), 0)
        };
        if unknown_bits > 0 && unknown_bits < n_bits as usize {
            if budget.remaining() == 0 || !budget.charge(1500) {
                *budget_skipped = true;
                bounds.push("RSA stereotyped/short-pad Coppersmith attack skipped: budget exhausted".to_string());
            } else {
                searched.push(format!(
                    "RSA stereotyped/short-pad Coppersmith small-root (prefix, {unknown_bits} unknown bits, e={e_u32})"
                ));
                let mut coeffs = Vec::with_capacity(e_u32 as usize + 1);
                let mut binom = BigInt::one();
                for i in 0..=e_u32 as usize {
                    let coeff = &binom * prefix.pow((e_u32 as usize - i) as u32);
                    let coeff = if i == 0 { mod_norm(&(&coeff - c), &t.n) } else { mod_norm(&coeff, &t.n) };
                    coeffs.push(coeff);
                    if i < e_u32 as usize {
                        binom = binom * BigInt::from(e_u32 as usize - i) / BigInt::from(i + 1);
                    }
                }
                let x_bound = (BigInt::one() << unknown_bits) - BigInt::one();
                let mut roots = Vec::new();
                for m in [2usize, 3] {
                    let mut r = coppersmith_small_root(&t.n, &coeffs, &x_bound, m);
                    roots.append(&mut r);
                    roots.sort();
                    roots.dedup();
                    if !roots.is_empty() {
                        break;
                    }
                }
                let mut recovered_msg = None;
                for r in roots {
                    let m = &prefix + &r;
                    if m.modpow(&t.e, &t.n) == mod_norm(c, &t.n) {
                        recovered_msg = Some(m);
                        break;
                    }
                }
                if let Some(m) = recovered_msg {
                    let summary = format!(
                        "RSA stereotyped short-pad message recovered for target `{name}` via Coppersmith"
                    );
                    let w = build_witness(
                        "BRK-RSA-STEREOTYPED",
                        "MessageRecovery",
                        name,
                        &summary,
                        format!("m=0x{:x}", m),
                        vec![
                            format!("built monic polynomial (prefix+x)^{e_u32}-c mod n with {unknown_bits} unknown bits"),
                            "ran Howgrave-Graham LLL small-root search and verified m^e == c (mod n)".to_string(),
                        ],
                        vec!["Use randomized OAEP padding; add full-width random padding to prevent stereotyped plaintext recovery".to_string()],
                    );
                    checks.push(CheckResult::broken("RSA stereo/short-pad", "BRK-RSA-STEREOTYPED", &summary));
                    witnesses.push(w);
                }
            }
        }
    }

    // Small ciphertext / unpadded plaintext e-th root check.
    if let Some(c) = &t.c
        && let Ok(e_u32) = u32::try_from(&t.e)
        && (2..=64).contains(&e_u32)
    {
        if budget.remaining() == 0 || !budget.charge((n_bits / 64).max(1)) {
            *budget_skipped = true;
            bounds.push(
                "RSA unpadded small-message e-th root skipped: budget exhausted".to_string(),
            );
        } else {
            searched.push(format!("RSA unpadded small-message e-th root check (e={e_u32})"));
            if let Some(m) = iroot_exact_big(c, e_u32)
                && m.modpow(&t.e, &t.n) == mod_norm(c, &t.n)
            {
                let summary = format!(
                    "RSA ciphertext for target `{name}` was an unpadded exact {e_u32}-th power (small message)"
                );
                let w = build_witness(
                    "BRK-RSA-COPPERSMITH",
                    "MessageRecovery",
                    name,
                    &summary,
                    format!("m=0x{:x}", m),
                    vec![
                        format!("computed exact integer {e_u32}-th root of c"),
                        "verified m^e == c (mod n)".to_string(),
                    ],
                    vec!["Use randomized OAEP/PSS padding; never encrypt unpadded short messages with small e".to_string()],
                );
                checks.push(CheckResult::broken(
                    "RSA unpadded small-message root",
                    "BRK-RSA-COPPERSMITH",
                    &summary,
                ));
                witnesses.push(w);
            }
        }
    }
}

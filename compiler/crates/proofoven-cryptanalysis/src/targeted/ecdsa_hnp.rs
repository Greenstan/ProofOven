//! ECDSA/Schnorr Hidden Number Problem (HNP) biased-nonce lattice checks.

use super::ecdsa_reuse::{check_nonce_reuse, NonceReuseOutcome};
use super::math_util::{is_probable_prime, mod_norm};
use super::types_report::{
    AttackBudget, AuditPolicy, CheckResult, CheckStatus, TargetAuditReport,
};
use super::types_targets::EcdsaHnpTarget;
use super::verify_ecdsa::{verify_ecdsa_hnp_candidate, LeakMode};
use super::witness_helpers::{build_witness, horizon_for, warning_diagnostic};
use num_bigint::BigInt;
use num_traits::{One, Zero};
use proofoven_lattice::{solve_hnp_lattice_with_block, HnpSample};

pub(super) fn audit_hnp(
    t: &EcdsaHnpTarget,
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
    let mut unmodeled = vec![
        "P256/P384 etc. public-key point verification when no public_key is supplied".to_string(),
        "Implicit-elimination/dual-attack HNP variants for very small biases".to_string(),
        "Lattice estimator exact BKZ/sieving cost beyond the built-in BKZ block cap (20)".to_string(),
    ];

    if t.curve_order_q <= BigInt::one() {
        let msg = format!("ECDSA/Schnorr curve_order_q={} is <= 1 (invalid)", t.curve_order_q);
        checks.push(CheckResult::warning("ECDSA/Schnorr HNP", "W_KEY_EC_INVALID", &msg));
        diagnostics.push(warning_diagnostic(
            "W_KEY_EC_INVALID",
            &msg,
            &[format!(
                "Use a standardized prime-order curve with order >= {} bits",
                policy.min_ec_order_bits
            )],
        ));
        return TargetAuditReport {
            target_name,
            target_kind: "ecdsa_hnp".to_string(),
            checks,
            witnesses,
            diagnostics,
            horizon: horizon_for(searched, bounds, unmodeled, false),
        };
    }
    if !is_probable_prime(&t.curve_order_q) {
        let msg = format!(
            "ECDSA/Schnorr curve_order_q ({}-bit) is composite (failed deterministic Miller-Rabin probable-prime check)",
            t.curve_order_q.bits()
        );
        checks.push(CheckResult::warning(
            "ECDSA/Schnorr curve order validation",
            "W_KEY_EC_INVALID",
            &msg,
        ));
        diagnostics.push(warning_diagnostic(
            "W_KEY_EC_INVALID",
            &msg,
            &[format!(
                "Use a standardized prime-order curve with prime order >= {} bits (e.g. P-256/P-384)",
                policy.min_ec_order_bits
            )],
        ));
        return TargetAuditReport {
            target_name,
            target_kind: "ecdsa_hnp".to_string(),
            checks,
            witnesses,
            diagnostics,
            horizon: horizon_for(searched, bounds, unmodeled, false),
        };
    }
    let q_bits = t.curve_order_q.bits();
    bounds.push(format!("curve order bits = {q_bits}, samples = {}", t.samples.len()));
    if q_bits < policy.min_ec_order_bits as u64 {
        let msg = format!(
            "ECDSA/Schnorr curve order is {q_bits} bits, below policy minimum {} bits",
            policy.min_ec_order_bits
        );
        checks.push(CheckResult::warning("ECDSA/Schnorr curve order policy", "W_KEY_EC_SMALL", &msg));
        diagnostics.push(warning_diagnostic(
            "W_KEY_EC_SMALL",
            &msg,
            &[format!(
                "Use a standardized prime-order curve with order >= {} bits (e.g. P-256/P-384)",
                policy.min_ec_order_bits
            )],
        ));
    }
    let leak_spec = match (t.leaked_msb_bits, t.leaked_lsb_bits) {
        (Some(msb), None) => Some((LeakMode::Msb, msb)),
        (None, Some(lsb)) => Some((LeakMode::Lsb, lsb)),
        (Some(_), Some(_)) => {
            checks.push(CheckResult::skipped(
                "ECDSA/Schnorr HNP",
                "specify only one of leaked_msb_bits / leaked_lsb_bits",
            ));
            return TargetAuditReport {
                target_name,
                target_kind: "ecdsa_hnp".to_string(),
                checks,
                witnesses,
                diagnostics,
                horizon: horizon_for(searched, bounds, unmodeled, false),
            };
        }
        (None, None) => None,
    };
    if let Some((_, leaked_bits)) = leak_spec
        && leaked_bits > 0
        && leaked_bits < q_bits as usize
    {
        let limit = BigInt::one() << leaked_bits;
        if let Some((idx, smp)) = t.samples.iter().enumerate().find(|(_, smp)| {
            let v = smp.leaked_value.clone().unwrap_or_else(BigInt::zero);
            v < BigInt::zero() || v >= limit
        }) {
            let v = smp.leaked_value.clone().unwrap_or_else(BigInt::zero);
            let msg = format!(
                "sample {idx} leaked_value=0x{:x} outside {}-bit leak range [0, 2^{})",
                v, leaked_bits, leaked_bits
            );
            bounds.push(format!("ECDSA/Schnorr HNP skipped: {msg}"));
            checks.push(CheckResult::skipped("ECDSA/Schnorr HNP", msg));
            return TargetAuditReport {
                target_name,
                target_kind: "ecdsa_hnp".to_string(),
                checks,
                witnesses,
                diagnostics,
                horizon: horizon_for(searched, bounds, unmodeled, false),
            };
        }
    }

    if t.samples.len() < 2 {
        checks.push(CheckResult::skipped(
            "ECDSA/Schnorr HNP",
            "need at least 2 samples",
        ));
    } else {
        let mut recovered: Option<(BigInt, bool)> = None;
        let mut budget_limited = false;

        // 1) Nonce reuse is O(m log m) via grouping by r and works regardless of
        //    max_hnp_samples or leaked-bit hints (never let a lattice cap hide an
        //    exact nonce-reuse break). Only emit verified KeyRecovery when confirmed
        //    by the curve equation ((k*G).x mod q == r) or public_key (d*G == pk).
        let NonceReuseOutcome {
            recovered: reuse_recovered,
            group_verified: reuse_group_verified,
        } = check_nonce_reuse(
            t,
            budget,
            &mut budget_limited,
            &mut checks,
            &mut diagnostics,
            &mut searched,
            &mut bounds,
        );
        if let Some(d) = reuse_recovered {
            recovered = Some((d, true));
        }

        // 2) HNP lattice attack when a leak width is supplied (gated by max_hnp_samples).
        let effective_bkz = t.bkz_block_size.map(|b| b.clamp(2, 20));
        if recovered.is_none() && t.samples.len() > policy.max_hnp_samples {
            checks.push(CheckResult::skipped(
                "ECDSA/Schnorr HNP",
                format!(
                    "sample count {} exceeds policy max {}",
                    t.samples.len(),
                    policy.max_hnp_samples
                ),
            ));
            unmodeled.push(
                "BKZ block sizes above the pure-Rust cap (20) or more samples than policy max".to_string(),
            );
        } else if recovered.is_none() && budget_limited {
            checks.push(CheckResult::skipped(
                "ECDSA/Schnorr HNP",
                "attack budget exhausted before HNP lattice",
            ));
        } else if recovered.is_none() {
            match leak_spec {
                None => {
                    checks.push(CheckResult::skipped(
                        "ECDSA/Schnorr HNP",
                        "no nonce reuse found and no leak width supplied (leaked_msb_bits / leaked_lsb_bits)",
                    ));
                    unmodeled.push(
                        "Unbiased ECDSA/Schnorr signatures (no nonce leak specified)".to_string(),
                    );
                }
                Some((_, leaked_bits)) if leaked_bits == 0 || leaked_bits >= q_bits as usize => {
                    checks.push(CheckResult::skipped(
                        "ECDSA/Schnorr HNP",
                        format!("invalid leak width {leaked_bits} for {q_bits}-bit order"),
                    ));
                }
                Some((_, leaked_bits))
                    if t.public_key.is_none()
                        && t.samples.len().saturating_mul(leaked_bits) < q_bits as usize =>
                {
                    checks.push(CheckResult::skipped(
                        "ECDSA/Schnorr HNP",
                        format!(
                            "HNP instance is underdetermined without public_key ({} samples * {} leaked bits < {}-bit curve order); cannot uniquely verify recovered secret",
                            t.samples.len(),
                            leaked_bits,
                            q_bits
                        ),
                    ));
                }
                Some((leak_mode, leaked_bits)) => {
                    if let Some(bs) = t.bkz_block_size
                        && bs != effective_bkz.unwrap_or(10)
                    {
                        bounds.push(format!(
                            "requested bkz_block_size={bs}; clamped to supported BKZ range 2..=20 (using {})",
                            effective_bkz.unwrap_or(10)
                        ));
                    }
                    let hnp_cost = (t.samples.len() as u64).saturating_mul(1000).max(1);
                    if !budget.charge(hnp_cost) {
                        bounds.push(format!(
                            "ECDSA/Schnorr HNP lattice (m={}) skipped: budget exhausted",
                            t.samples.len()
                        ));
                        checks.push(CheckResult::skipped(
                            "ECDSA/Schnorr HNP",
                            "attack budget exhausted before lattice reduction",
                        ));
                    } else {
                        searched.push(format!(
                            "ECDSA/Schnorr HNP lattice (LLL -> BKZ-{}, leak={:?} {} bits, m={})",
                            effective_bkz.unwrap_or(10),
                            leak_mode,
                            leaked_bits,
                            t.samples.len()
                        ));
                        let mut lattice_samples = Vec::with_capacity(t.samples.len());
                        if leak_mode == LeakMode::Msb {
                            for smp in &t.samples {
                                lattice_samples.push(HnpSample {
                                    r: smp.r.clone(),
                                    s: smp.s.clone(),
                                    h: smp.z.clone(),
                                    known_msb_bits: leaked_bits,
                                    known_msb_val: smp
                                        .leaked_value
                                        .clone()
                                        .unwrap_or_else(BigInt::zero),
                                });
                            }
                        } else {
                            let two_l = BigInt::one() << leaked_bits;
                            for smp in &t.samples {
                                let a = mod_norm(
                                    &smp.leaked_value.clone().unwrap_or_else(BigInt::zero),
                                    &two_l,
                                );
                                let s_prime = mod_norm(&(&smp.s * &two_l), &t.curve_order_q);
                                let h_prime =
                                    mod_norm(&(&smp.z - &smp.s * &a), &t.curve_order_q);
                                lattice_samples.push(HnpSample {
                                    r: smp.r.clone(),
                                    s: s_prime,
                                    h: h_prime,
                                    known_msb_bits: leaked_bits,
                                    known_msb_val: BigInt::zero(),
                                });
                            }
                            bounds.push(format!(
                                "LSB leak transformed to MSB-zero bias via s'=2^{leaked_bits} s, h'=z-s*a"
                            ));
                        }
                        let verifier =
                            |d: &BigInt| verify_ecdsa_hnp_candidate(t, leak_mode, leaked_bits, d);
                        if let Some(d) = solve_hnp_lattice_with_block(
                            &t.curve_order_q,
                            &lattice_samples,
                            Some(&verifier),
                            effective_bkz,
                        ) && verify_ecdsa_hnp_candidate(t, leak_mode, leaked_bits, &d)
                        {
                            recovered = Some((d, false));
                        }
                    }
                }
            }
        } else if recovered.is_some() {
            // A verified nonce-reuse break already settles the target.
            bounds.push(
                "ECDSA/Schnorr HNP lattice not attempted: nonce reuse already recovered the secret"
                    .to_string(),
            );
        }

        if let Some((d, via_reuse)) = recovered {
            let summary = if via_reuse {
                format!("ECDSA/Schnorr nonce reuse recovered secret for target `{target_name}`")
            } else {
                format!(
                    "ECDSA/Schnorr biased-nonce HNP recovered secret for target `{target_name}`"
                )
            };
            let trace_steps = if via_reuse {
                if reuse_group_verified {
                    vec![
                        "detected repeated r across signatures and solved for nonce k (same-sign or low-S negated)".to_string(),
                        "verified group equation ((k*G).x mod q == r and/or sk*G == pk) and nonce consistency".to_string(),
                    ]
                } else {
                    vec![
                        "detected repeated r across signatures and solved for nonce k".to_string(),
                        "verified algebraic nonce consistency across repeated-r samples (no public_key or known curve order supplied)".to_string(),
                    ]
                }
            } else {
                let (leak_mode, leaked_bits) = leak_spec.unwrap_or((LeakMode::Msb, 0));
                vec![
                    format!(
                        "used {} samples with {:?} leak of {} bits",
                        t.samples.len(),
                        leak_mode,
                        leaked_bits
                    ),
                    "verified every signature equation, nonce leak constraint, and optional public key".to_string(),
                ]
            };
            let w = build_witness(
                "BRK-ECDSA-HNP",
                "KeyRecovery",
                &target_name,
                &summary,
                format!("sk=0x{:x}", d),
                trace_steps,
                vec![
                    "Use RFC 6979 deterministic nonces or fresh CSPRNG nonces with full width".to_string(),
                    "Never expose top/bottom bits of ECDSA/Schnorr nonces".to_string(),
                ],
            );
            checks.push(CheckResult::broken("ECDSA/Schnorr HNP", "BRK-ECDSA-HNP", &summary));
            witnesses.push(w);
        } else if !checks.iter().any(|c| matches!(c.status, CheckStatus::Skipped { .. })) {
            checks.push(CheckResult::passed(
                "ECDSA/Schnorr HNP",
                format!(
                    "no secret scalar recovered within LLL/BKZ-{} budget",
                    effective_bkz.unwrap_or(10)
                ),
            ));
            unmodeled.push(
                "BKZ block sizes above the pure-Rust cap (20) or more samples than policy max".to_string(),
            );
        }
    }

    if t.public_key.is_some() {
        searched.push("ECDSA/Schnorr public key verification sk*G == pk".to_string());
    } else {
        unmodeled.push("Public key equation sk*G == pk (no public_key supplied)".to_string());
    }
    let has_witness = !witnesses.is_empty();
    TargetAuditReport {
        target_name,
        target_kind: "ecdsa_hnp".to_string(),
        checks,
        witnesses,
        diagnostics,
        horizon: horizon_for(searched, bounds, unmodeled, has_witness),
    }
}


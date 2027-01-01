//! ECDSA/Schnorr repeated-nonce (same `r`) key recovery checks.

use super::math_util::{mod_inv, mod_norm};
use super::types_report::{AttackBudget, CheckResult};
use super::types_targets::EcdsaHnpTarget;
use super::verify_ecdsa::{
    is_well_formed_ecdsa_sample, verify_ecdsa_nonce_reuse_candidate,
    verify_schnorr_nonce_reuse_candidate,
};
use super::witness_helpers::warning_diagnostic;
use num_bigint::BigInt;
use num_traits::Zero;
use proofoven_ir::DiagnosticEnvelope;
use std::collections::BTreeMap;

pub(super) struct NonceReuseOutcome {
    pub(super) recovered: Option<BigInt>,
    pub(super) group_verified: bool,
}

#[allow(clippy::too_many_arguments)]
pub(super) fn check_nonce_reuse(
    t: &EcdsaHnpTarget,
    budget: &mut AttackBudget,
    budget_limited: &mut bool,
    checks: &mut Vec<CheckResult>,
    diagnostics: &mut Vec<DiagnosticEnvelope>,
    searched: &mut Vec<String>,
    bounds: &mut Vec<String>,
) -> NonceReuseOutcome {
    let mut recovered: Option<BigInt> = None;
    let mut reuse_group_verified = false;
    let mut unverified_reuse = false;
    let mut r_buckets: BTreeMap<&BigInt, Vec<usize>> = BTreeMap::new();
    for (idx, smp) in t.samples.iter().enumerate() {
        r_buckets.entry(&smp.r).or_default().push(idx);
    }
    let reuse_cost = (t.samples.len() as u64).max(1);
    if budget.charge(reuse_cost) {
        searched.push(
            "ECDSA/Schnorr nonce reuse (repeated r, incl. low-S k2 = q - k1 and Schnorr ±k)".to_string(),
        );
        let q = &t.curve_order_q;
        let malformed_ecdsa_count = t
            .samples
            .iter()
            .filter(|s| !is_well_formed_ecdsa_sample(s, q))
            .count();
        if malformed_ecdsa_count > 0 {
            let msg = format!(
                "skipped {malformed_ecdsa_count} malformed ECDSA sample(s) (r or s outside (0, q)) during nonce-reuse cross-check"
            );
            bounds.push(msg.clone());
            checks.push(CheckResult::warning(
                "ECDSA/Schnorr sample validation",
                "W_KEY_EC_INVALID",
                &msg,
            ));
            diagnostics.push(warning_diagnostic(
                "W_KEY_EC_INVALID",
                &msg,
                &["Ensure every signature sample satisfies 0 < r < q and 0 < s < q".to_string()],
            ));
        }
        'reuse: for indices in r_buckets.values() {
            if indices.len() < 2 {
                continue;
            }
            for p1 in 0..indices.len() {
                let i = indices[p1];
                for &j in &indices[(p1 + 1)..] {
                    let a = &t.samples[i];
                    let b = &t.samples[j];
                    let Some(r_inv) = mod_inv(&a.r, q) else {
                        continue;
                    };
                    let dz = mod_norm(&(&a.z - &b.z), q);
                    if is_well_formed_ecdsa_sample(a, q) && is_well_formed_ecdsa_sample(b, q) {
                        let sign_variants = [
                            mod_norm(&(&a.s - &b.s), q),
                            mod_norm(&(&a.s + &b.s), q),
                        ];
                        for ds in sign_variants {
                            if ds.is_zero() {
                                continue;
                            }
                            if let Some(inv_ds) = mod_inv(&ds, q) {
                                let k_candidate = mod_norm(&(&dz * inv_ds), q);
                                let d_candidate =
                                    mod_norm(&((&a.s * &k_candidate - &a.z) * &r_inv), q);
                                if let Some(group_ok) =
                                    verify_ecdsa_nonce_reuse_candidate(t, i, j, &d_candidate)
                                {
                                    if group_ok {
                                        reuse_group_verified = true;
                                        recovered = Some(d_candidate);
                                        break 'reuse;
                                    } else {
                                        unverified_reuse = true;
                                    }
                                }
                            }
                        }
                    }
                    // (c) Schnorr nonce reuse: s = ±k ± z*d mod q (incl. BIP-340 even-Y
                    //     negated nonce s1 = k + z1*d, s2 = -k + z2*d). Strictly requires
                    //     public_key or known-curve (k*G).x == r verification.
                    let schnorr_variants = [
                        (mod_norm(&(&a.s - &b.s), q), mod_norm(&(&a.z - &b.z), q)),
                        (mod_norm(&(&a.s + &b.s), q), mod_norm(&(&a.z + &b.z), q)),
                    ];
                    for (ds_schnorr, dz_schnorr) in schnorr_variants {
                        if dz_schnorr.is_zero() {
                            continue;
                        }
                        if let Some(inv_dz) = mod_inv(&dz_schnorr, q) {
                            for negate_challenge in [false, true] {
                                let d_cand = if negate_challenge {
                                    mod_norm(&(-&ds_schnorr * &inv_dz), q)
                                } else {
                                    mod_norm(&(&ds_schnorr * &inv_dz), q)
                                };
                                if verify_schnorr_nonce_reuse_candidate(
                                    t,
                                    &d_cand,
                                    negate_challenge,
                                ) {
                                    reuse_group_verified = true;
                                    recovered = Some(d_cand);
                                    break 'reuse;
                                }
                            }
                        }
                    }
                }
            }
        }
        if recovered.is_none() && unverified_reuse {
            let msg = "repeated r detected, but cannot verify curve equation ((k*G).x mod q == r) or public key (d*G == pk) on unknown curve without public_key; refusing unverified KeyRecovery";
            checks.push(CheckResult::warning(
                "ECDSA/Schnorr nonce reuse",
                "W_KEY_EC_UNVERIFIED",
                msg,
            ));
            diagnostics.push(warning_diagnostic(
                "W_KEY_EC_UNVERIFIED",
                msg,
                &[
                    "Supply public_key or use a known curve order (P-256, P-384, secp256k1) so nonce reuse can be cryptographically verified".to_string(),
                ],
            ));
        }
    } else {
        *budget_limited = true;
        bounds.push(
            "ECDSA/Schnorr nonce-reuse check skipped: budget exhausted".to_string(),
        );
    }
    NonceReuseOutcome {
        recovered,
        group_verified: reuse_group_verified,
    }
}

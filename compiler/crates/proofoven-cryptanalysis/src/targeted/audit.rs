//! Public audit entry points across concrete Mode-B target sets.

use super::dlog::audit_dlog;
use super::ecdsa_hnp::audit_hnp;
use super::lwe::audit_lwe;
use super::rsa_broadcast::audit_rsa_broadcast;
use super::rsa_key::audit_rsa_key;
use super::rsa_multi::{audit_common_modulus, audit_rsa_moduli, batch_gcd_shared_factors};
use super::rsa_validate_multi::rsa_repair;
use super::sbox::audit_sbox;
use super::types_report::{
    AttackBudget, AuditPolicy, CheckResult, ConcreteAuditReport, TargetAuditReport,
};
use super::types_targets::ConcreteTarget;
use super::witness_helpers::{build_witness, horizon_for, warning_diagnostic};
use crate::witness::{AttackWitness, ATTACK_FOUND_VERDICT_LABEL};
use num_bigint::BigInt;
use num_traits::One;
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict};

fn audit_one(
    target: &ConcreteTarget,
    policy: &AuditPolicy,
    budget: &mut AttackBudget,
    fallback_name: &str,
    owner_key_validation: bool,
) -> TargetAuditReport {
    match target {
        ConcreteTarget::RsaKey(t) => audit_rsa_key(t, policy, budget, fallback_name, owner_key_validation),
        ConcreteTarget::RsaBroadcast(t) => audit_rsa_broadcast(t, budget),
        ConcreteTarget::RsaCommonModulus(t) => audit_common_modulus(t, budget),
        ConcreteTarget::RsaModuli(t) => audit_rsa_moduli(t, budget),
        ConcreteTarget::DiscreteLog(t) => audit_dlog(t, policy, budget, fallback_name),
        ConcreteTarget::EcdsaHnp(t) => audit_hnp(t, policy, budget, fallback_name),
        ConcreteTarget::SmallLwe(t) => audit_lwe(t, policy, budget, fallback_name),
        ConcreteTarget::CustomSBox(t) => audit_sbox(t, policy, fallback_name),
    }
}

pub fn audit_targets(
    targets: &[ConcreteTarget],
    policy: &AuditPolicy,
    budget: &mut AttackBudget,
) -> ConcreteAuditReport {
    audit_targets_inner(targets, policy, budget, false)
}

pub(super) fn audit_targets_inner(
    targets: &[ConcreteTarget],
    policy: &AuditPolicy,
    budget: &mut AttackBudget,
    owner_key_validation: bool,
) -> ConcreteAuditReport {
    let mut target_reports = Vec::new();
    // Batch-GCD across all RSA-key moduli supplied in one invocation.
    let rsa_indices: Vec<(usize, BigInt)> = targets
        .iter()
        .enumerate()
        .filter_map(|(i, t)| match t {
            ConcreteTarget::RsaKey(k) if k.n > BigInt::one() && k.e > BigInt::one() => {
                Some((i, k.n.clone()))
            }
            _ => None,
        })
        .collect();
    let mut batch_witnesses: Vec<(usize, AttackWitness, CheckResult)> = Vec::new();
    let mut batch_warnings: Vec<(usize, CheckResult, DiagnosticEnvelope)> = Vec::new();
    let mut batch_gcd_ran = false;
    let mut batch_gcd_skipped_budget = false;
    if rsa_indices.len() >= 2 {
        let gcd_cost = (rsa_indices.len().saturating_mul(16).max(1)) as u64;
        if budget.charge(gcd_cost) {
            batch_gcd_ran = true;
            let moduli: Vec<BigInt> = rsa_indices.iter().map(|(_, n)| n.clone()).collect();
            let shared = batch_gcd_shared_factors(&moduli);
            for (pos, g_opt) in shared.into_iter().enumerate() {
                let (idx, n) = &rsa_indices[pos];
                if let Some(p) = g_opt {
                    if p > BigInt::one() && &p < n {
                        let q = n / &p;
                        if &p * &q == *n {
                            let name = targets[*idx].target_name(&format!("target[{idx}]"));
                            let summary = format!(
                                "Shared RSA prime recovered across targets for `{name}`"
                            );
                            let w = build_witness(
                                "BRK-RSA-GCD",
                                "KeyRecovery",
                                &name,
                                &summary,
                                format!("shared_p=0x{:x}, q=0x{:x}", p, q),
                                vec![
                                    "computed remainder-tree batch-GCD against other supplied targets"
                                        .to_string(),
                                    "verified shared factor * cofactor == n".to_string(),
                                ],
                                rsa_repair(),
                            );
                            let check = CheckResult::broken(
                                "RSA cross-target batch-GCD",
                                "BRK-RSA-GCD",
                                &summary,
                            );
                            batch_witnesses.push((*idx, w, check));
                        }
                    } else if &p == n && *n > BigInt::one() {
                        let name = targets[*idx].target_name(&format!("target[{idx}]"));
                        let summary = format!(
                            "Duplicate or dividing RSA modulus detected across targets for `{name}` (not a factoring/key-recovery break: gcd(n_i, n_j) == n_i)"
                        );
                        let check = CheckResult::warning(
                            "RSA cross-target batch-GCD",
                            "W_KEY_RSA_DUPLICATE",
                            &summary,
                        );
                        let diag = warning_diagnostic(
                            "W_KEY_RSA_DUPLICATE",
                            &summary,
                            &rsa_repair(),
                        );
                        batch_warnings.push((*idx, check, diag));
                    }
                }
            }
        } else {
            batch_gcd_skipped_budget = true;
        }
    }

    for (i, target) in targets.iter().enumerate() {
        let mut rep = audit_one(target, policy, budget, &format!("target[{i}]"), owner_key_validation);
        if matches!(target, ConcreteTarget::RsaKey(_)) {
            if batch_gcd_ran && !rep.horizon.searched_attacks.iter().any(|s| s.contains("cross-target batch-GCD")) {
                rep.horizon
                    .searched_attacks
                    .push("RSA cross-target batch-GCD".to_string());
            } else if batch_gcd_skipped_budget {
                if !rep.horizon.horizon_bounds.is_empty() {
                    rep.horizon.horizon_bounds.push_str("; ");
                }
                rep.horizon
                    .horizon_bounds
                    .push_str("RSA cross-target batch-GCD skipped: budget exhausted");
                rep.checks.push(CheckResult::skipped(
                    "RSA cross-target batch-GCD",
                    "attack budget exhausted",
                ));
            }
        }
        for (idx, w, check) in &batch_witnesses {
            if *idx == i {
                rep.witnesses.push(w.clone());
                rep.checks.push(check.clone());
                rep.horizon.verdict_label = ATTACK_FOUND_VERDICT_LABEL.to_string();
            }
        }
        for (idx, check, diag) in &batch_warnings {
            if *idx == i {
                rep.checks.push(check.clone());
                rep.diagnostics.push(diag.clone());
            }
        }
        if !rep.has_broken() && rep.has_skipped() {
            rep.horizon.verdict_label = "INCONCLUSIVE (CHECKS SKIPPED)".to_string();
        }
        target_reports.push(rep);
    }

    let mut witnesses = Vec::new();
    let mut diagnostics = Vec::new();
    let mut searched = Vec::new();
    let mut unmodeled = Vec::new();
    let mut bounds = Vec::new();
    for rep in &target_reports {
        witnesses.extend(rep.witnesses.clone());
        diagnostics.extend(rep.diagnostics.clone());
        for w in &rep.witnesses {
            if !diagnostics
                .iter()
                .any(|d| d.code == w.diagnostic.code && d.message == w.diagnostic.message)
            {
                diagnostics.push(w.diagnostic.clone());
            }
        }
        for s in &rep.horizon.searched_attacks {
            if !searched.contains(s) {
                searched.push(s.clone());
            }
        }
        for u in &rep.horizon.unmodeled_classes {
            if !unmodeled.contains(u) {
                unmodeled.push(u.clone());
            }
        }
        if !rep.horizon.horizon_bounds.is_empty() {
            bounds.push(format!("{}: {}", rep.target_name, rep.horizon.horizon_bounds));
        }
    }
    let has_witness = !witnesses.is_empty();
    let has_warning = diagnostics.iter().any(|d| d.verdict_impact == OvenVerdict::BurntWeak);
    let has_skipped = target_reports.iter().any(TargetAuditReport::has_skipped);
    let verdict = if has_witness {
        OvenVerdict::Burnt
    } else if has_warning {
        OvenVerdict::BurntWeak
    } else if has_skipped {
        OvenVerdict::Underbaked
    } else {
        OvenVerdict::Baked
    };
    let mut horizon = horizon_for(searched, bounds, unmodeled, has_witness);
    if !has_witness && has_skipped {
        horizon.verdict_label = "INCONCLUSIVE (CHECKS SKIPPED)".to_string();
    }
    ConcreteAuditReport {
        verdict,
        targets: target_reports,
        witnesses,
        diagnostics,
        horizon,
        selection: None,
    }
}


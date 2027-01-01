//! RSA key target auditor coordinating validation, factoring, and Coppersmith checks.

use super::rsa_coppersmith::{rsa_partial_crt_coppersmith, rsa_partial_p_and_message_attacks};
use super::rsa_factor_advanced::rsa_factor_advanced;
use super::rsa_factor_basic::rsa_factor_basic;
use super::rsa_validate::{validate_rsa_crt, validate_rsa_structure};
use super::types_report::{AttackBudget, AuditPolicy, CheckResult, TargetAuditReport};
use super::types_targets::RsaKeyTarget;
use super::witness_helpers::horizon_for;
use crate::witness::AttackWitness;
use proofoven_ir::DiagnosticEnvelope;

#[allow(clippy::too_many_arguments)]
fn rsa_crt_checks(
    t: &RsaKeyTarget,
    policy: &AuditPolicy,
    budget: &mut AttackBudget,
    owner_key_validation: bool,
    checks: &mut Vec<CheckResult>,
    witnesses: &mut Vec<AttackWitness>,
    diagnostics: &mut Vec<DiagnosticEnvelope>,
    searched: &mut Vec<String>,
    bounds: &mut Vec<String>,
) -> bool {
    let name = t.label.clone().unwrap_or_else(|| "rsa_key".to_string());
    if !validate_rsa_structure(t, &name, policy, checks, witnesses, diagnostics) {
        return false;
    }
    let n_bits = t.n.bits();
    let mut budget_skipped = false;
    let supplied_private = t.p.is_some()
        || t.q.is_some()
        || t.d.is_some()
        || t.dp.is_some()
        || t.dq.is_some()
        || t.qinv.is_some();

    let crt_consistent = validate_rsa_crt(
        t,
        &name,
        supplied_private,
        policy,
        checks,
        witnesses,
        diagnostics,
        searched,
    );
    rsa_factor_basic(
        t,
        &name,
        n_bits,
        owner_key_validation,
        crt_consistent,
        supplied_private,
        budget,
        &mut budget_skipped,
        checks,
        witnesses,
        searched,
        bounds,
    );
    rsa_partial_crt_coppersmith(
        t,
        &name,
        n_bits,
        budget,
        &mut budget_skipped,
        checks,
        witnesses,
        searched,
        bounds,
    );
    rsa_factor_advanced(
        t,
        &name,
        n_bits,
        budget,
        &mut budget_skipped,
        checks,
        witnesses,
        diagnostics,
        searched,
        bounds,
    );
    rsa_partial_p_and_message_attacks(
        t,
        &name,
        n_bits,
        budget,
        &mut budget_skipped,
        checks,
        witnesses,
        searched,
        bounds,
    );

    if witnesses.is_empty() && !budget_skipped {
        checks.push(CheckResult::passed(
            "RSA targeted attacks",
            "no break found within Wiener / Coppersmith / small-factor / CRT model",
        ));
    }
    budget_skipped
}

pub(super) fn audit_rsa_key(
    t: &RsaKeyTarget,
    policy: &AuditPolicy,
    budget: &mut AttackBudget,
    fallback_name: &str,
    owner_key_validation: bool,
) -> TargetAuditReport {
    let target_name = t.label.clone().unwrap_or_else(|| fallback_name.to_string());
    let mut checks = Vec::new();
    let mut witnesses = Vec::new();
    let mut diagnostics = Vec::new();
    let mut searched = Vec::new();
    let mut bounds = Vec::new();
    let mut unmodeled = vec![
        "RSA partial-d bit exposure without a full supplied d (MSB/LSB partial-d lattice attacks)".to_string(),
        "Large-modulus NFS/QS factoring beyond deterministic ECM/Pollard budget caps".to_string(),
        "Side-channel/fault models beyond a single Bellcore CRT fault signature".to_string(),
    ];

    let budget_skipped = rsa_crt_checks(
        t,
        policy,
        budget,
        owner_key_validation,
        &mut checks,
        &mut witnesses,
        &mut diagnostics,
        &mut searched,
        &mut bounds,
    );

    if t.n.bits() <= 4096 {
        bounds.push(format!("RSA modulus bits = {}", t.n.bits()));
    }
    if budget_skipped {
        checks.push(CheckResult::skipped(
            "RSA targeted attacks",
            "one or more checks skipped: attack budget exhausted",
        ));
    }
    if t.partial_p_msb.is_none() && t.partial_p_lsb.is_none() {
        unmodeled.push("RSA Coppersmith partial-prime-bit recovery (no hint supplied)".to_string());
    }
    if t.c.is_none() {
        unmodeled.push("RSA stereotyped / short-padding message recovery (no ciphertext supplied)".to_string());
    } else if !u32::try_from(&t.e).is_ok_and(|e| (2..=64).contains(&e)) {
        unmodeled.push(
            "RSA unpadded small-message exact e-th root check (e outside supported 2..=64)"
                .to_string(),
        );
    }

    let has_witness = !witnesses.is_empty();
    let horizon = horizon_for(searched, bounds, unmodeled, has_witness);
    TargetAuditReport {
        target_name,
        target_kind: "rsa_key".to_string(),
        checks,
        witnesses,
        diagnostics,
        horizon,
    }
}


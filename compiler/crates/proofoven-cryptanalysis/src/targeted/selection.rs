//! Deterministic secure-key candidate selection over Mode-B audit reports.

use super::audit::audit_targets_inner;
use super::math_util::{find_perfect_power, is_probable_prime, mod_norm};
use super::types_report::{
    AttackBudget, AuditPolicy, CheckStatus, ConcreteAuditReport, KeyCandidate,
    KeySelectionReport, SelectionPolicy, SelectionRejection,
};
use super::types_targets::ConcreteTarget;
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Zero};

fn candidate_strength_bits(target: &ConcreteTarget) -> Option<u32> {
    match target {
        ConcreteTarget::RsaKey(t)
            if t.n > BigInt::one()
                && t.e > BigInt::one()
                && !is_probable_prime(&t.n)
                && find_perfect_power(&t.n).is_none() =>
        {
            Some(t.n.bits() as u32)
        }
        ConcreteTarget::DiscreteLog(t)
            if t.p > BigInt::one()
                && t.p.is_odd()
                && is_probable_prime(&t.p)
                && {
                    let g = mod_norm(&t.g, &t.p);
                    !g.is_zero()
                        && g.gcd(&t.p).is_one()
                        && t.order.as_ref().is_none_or(|o| {
                            *o > BigInt::one()
                                && ((&t.p - BigInt::one()) % o).is_zero()
                                && g.modpow(o, &t.p).is_one()
                        })
                } =>
        {
            Some(t.p.bits() as u32)
        }
        ConcreteTarget::EcdsaHnp(t)
            if t.curve_order_q > BigInt::one() && is_probable_prime(&t.curve_order_q) =>
        {
            Some(t.curve_order_q.bits() as u32)
        }
        _ => None,
    }
}

fn candidate_kind_label(target: &ConcreteTarget) -> &'static str {
    match target {
        ConcreteTarget::RsaKey(_) => "RSA",
        ConcreteTarget::DiscreteLog(_) => "DLP",
        ConcreteTarget::EcdsaHnp(_) => "ECDSA/Schnorr",
        ConcreteTarget::SmallLwe(_) => "LWE",
        ConcreteTarget::CustomSBox(_) => "S-box",
        ConcreteTarget::RsaBroadcast(_) => "RSA broadcast",
        ConcreteTarget::RsaCommonModulus(_) => "RSA common modulus",
        ConcreteTarget::RsaModuli(_) => "RSA moduli",
    }
}

fn select_recommendations(policy: &AuditPolicy) -> Vec<String> {
    vec![
        format!(
            "For RSA, generate an independent-prime modulus of at least {} bits (3072-bit recommended for long-term 128-bit security) with e = 65537, never reuse primes, and keep d > N^0.292.",
            policy.min_rsa_bits
        ),
        format!(
            "For ECDSA/Schnorr, use a standardized prime-order curve with order >= {} bits (e.g. P-256/P-384), fresh full-width nonces (RFC 6979), and never expose nonce bits.",
            policy.min_ec_order_bits
        ),
        "Reject any key whose private/CRT components fail n=p*q, e*d=1 mod lcm(p-1,q-1), dp/dq/qinv, or CRT decryption round-trip checks.".to_string(),
    ]
}

/// Audit a set of candidate keys together and deterministically select the
/// strongest eligible key. Selection is an *acceptance within policy & model*
/// decision, never a proof of security.
pub fn select_key(
    candidates: &[KeyCandidate],
    policy: &SelectionPolicy,
    budget: &mut AttackBudget,
) -> (ConcreteAuditReport, KeySelectionReport) {
    let targets: Vec<ConcreteTarget> = candidates.iter().map(|c| c.target.clone()).collect();
    let mut report = audit_targets_inner(&targets, &policy.audit, budget, true);
    let mut eligible: Vec<(usize, u32)> = Vec::new();
    let mut rejected = Vec::new();
    for (i, cand) in candidates.iter().enumerate() {
        let rep = &report.targets[i];
        let mut reasons = Vec::new();
        if rep.has_broken() {
            reasons.push(format!(
                "verified break(s): {}",
                rep.witnesses
                    .iter()
                    .map(|w| w.attack_id.clone())
                    .collect::<Vec<_>>()
                    .join(", ")
            ));
        }
        for check in &rep.checks {
            match &check.status {
                CheckStatus::Warning { code } => {
                    reasons.push(format!("{code}: {}", check.detail));
                }
                CheckStatus::Skipped { reason }
                    if check.name.contains("sanity") || check.name.contains("validation") =>
                {
                    reasons.push(format!("structural validation skipped ({}): {reason}", check.name));
                }
                _ => {}
            }
        }
        if !rep.checks.iter().any(|c| matches!(c.status, CheckStatus::Passed)) {
            reasons.push("no completed passing security check".to_string());
        }
        let strength = candidate_strength_bits(&cand.target);
        if strength.is_none() {
            reasons.push(format!(
                "{} is not a valid key-selection target (use valid RSA/DLP/ECDSA key targets with parameters > 1)",
                candidate_kind_label(&cand.target)
            ));
        }
        if !reasons.is_empty() {
            rejected.push(SelectionRejection {
                id: cand.id.clone(),
                reasons,
            });
        } else if let Some(bits) = strength {
            eligible.push((i, bits));
        }
    }
    // Deterministic ranking: strongest parameter size first, then stable label/id.
    eligible.sort_by(|a, b| {
        b.1.cmp(&a.1)
            .then_with(|| candidates[a.0].id.cmp(&candidates[b.0].id))
    });
    let eligible_ids: Vec<String> = eligible
        .iter()
        .map(|(i, _)| candidates[*i].id.clone())
        .collect();
    let selected = eligible.first().map(|(i, _)| candidates[*i].id.clone());
    let selected_target_kind = eligible
        .first()
        .map(|(i, _)| candidate_kind_label(&candidates[*i].target).to_string());
    let rationale = match eligible.first() {
        Some((i, bits)) => format!(
            "Selected `{}` ({}): no verified break, meets policy, strongest audited parameter size ({} bits). Accepted within policy and model only; never a proof of security.",
            candidates[*i].id,
            candidate_kind_label(&candidates[*i].target),
            bits
        ),
        None => format!(
            "No candidate passed policy + verified-attack checks ({} rejected).",
            rejected.len()
        ),
    };
    let selection = KeySelectionReport {
        selected,
        selected_target_kind,
        eligible: eligible_ids,
        rejected,
        rationale,
        recommendations: if eligible.is_empty() {
            select_recommendations(&policy.audit)
        } else {
            Vec::new()
        },
    };
    report.selection = Some(selection.clone());
    (report, selection)
}


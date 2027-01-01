//! Witness construction, warning diagnostics, and epistemic horizon helpers.

use crate::witness::{
    make_witness_diagnostic, AccessModel, AttackGoal, AttackWitness, EpistemicHorizonReceipt,
    ATTACK_FOUND_VERDICT_LABEL, NO_ATTACK_VERDICT_LABEL,
};
use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use proofoven_syntax::Span;

pub(super) fn build_witness(
    code: &str,
    attack_class: &str,
    target_name: &str,
    summary: &str,
    recovered_secret: String,
    trace_steps: Vec<String>,
    repairs: Vec<String>,
) -> AttackWitness {
    let diag = make_witness_diagnostic(
        code,
        OvenVerdict::Burnt,
        Span::default(),
        summary.to_string(),
        BurnCause::AttackWitness,
        code,
        &repairs,
    );
    let (goal, access_model) = match attack_class {
        "KeyRecovery" => (Some(AttackGoal::KeyRecovery), Some(AccessModel::CiphertextOnly)),
        "MessageRecovery" => (
            Some(AttackGoal::MessageRecovery),
            Some(AccessModel::CiphertextOnly),
        ),
        "Distinguisher" => (Some(AttackGoal::Distinguisher), Some(AccessModel::StaticAudit)),
        "Forgery" => (Some(AttackGoal::Forgery), Some(AccessModel::ActiveProtocol)),
        "KeyValidation" => (
            Some(AttackGoal::PolicyViolation),
            Some(AccessModel::StaticAudit),
        ),
        _ => (Some(AttackGoal::KeyRecovery), Some(AccessModel::CiphertextOnly)),
    };
    AttackWitness {
        attack_id: code.to_string(),
        attack_class: attack_class.to_string(),
        target_name: target_name.to_string(),
        summary: summary.to_string(),
        reexecuted_verified: true,
        trace_steps,
        recovered_secret: Some(recovered_secret),
        observed_advantage: None,
        claimed_bound: None,
        goal,
        access_model,
        queries: None,
        data_bytes: None,
        repair_recipe: repairs,
        diagnostic: diag,
    }
}

pub(super) fn warning_diagnostic(code: &str, message: &str, repairs: &[String]) -> DiagnosticEnvelope {
    let mut d = DiagnosticEnvelope::warning(code, Span::default(), message.to_string());
    d.verdict_impact = OvenVerdict::BurntWeak;
    for r in repairs {
        d = d.with_repair(r.clone());
    }
    d
}

pub(super) fn horizon_for(
    searched: Vec<String>,
    bounds: Vec<String>,
    unmodeled: Vec<String>,
    has_witness: bool,
) -> EpistemicHorizonReceipt {
    EpistemicHorizonReceipt {
        verdict_label: if has_witness {
            ATTACK_FOUND_VERDICT_LABEL.to_string()
        } else {
            NO_ATTACK_VERDICT_LABEL.to_string()
        },
        searched_attacks: searched,
        horizon_bounds: bounds.join("; "),
        unmodeled_classes: unmodeled,
    }
}


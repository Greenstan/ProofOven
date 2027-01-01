use super::bundle::write_bug_bundle;
use super::status_merge::{report_admitted_items, report_sanity_failures};
use super::types::{CombinedVerificationResult, EngineVerdictKind};
use crate::ir_model::SymbolicProtocolModel;
use crate::replay::replay_symbolic_attack;
use crate::status::{OverallEngineStatus, ParsedEngineReport};
use std::path::Path;

/// Combine parsed Tamarin and/or ProVerif reports using the `plan/engines.md` §2 rules.
///
/// Exposed publicly so unit tests can verify `EngineDisagreement` and `ReplayFailed`
/// bug-bundle generation deterministically.
pub fn combine_reports(
    model: &SymbolicProtocolModel,
    oven_source: &str,
    spthy_source: &str,
    pv_source: &str,
    tamarin_report: Option<ParsedEngineReport>,
    proverif_report: Option<ParsedEngineReport>,
    bundle_root: Option<&Path>,
) -> CombinedVerificationResult {
    let digest = model.model_digest();
    let mut notes = Vec::new();
    let mut replay_verifications = Vec::new();

    let tam_overall = tamarin_report.as_ref().map(|r| &r.overall);
    let pv_overall = proverif_report.as_ref().map(|r| &r.overall);

    let tam_proved = matches!(tam_overall, Some(OverallEngineStatus::Proved));
    let pv_proved = matches!(pv_overall, Some(OverallEngineStatus::Proved));

    // 1. Kimi:RT-6-3, DS:EXT-GW5-38, Kimi:RT-6-10, Kimi:RT-4-1:
    //    Collect ALL CandidateBurnt witnesses and run mandatory independent Dolev-Yao replay
    //    BEFORE checking ModelIllformed, Unsupported, Admitted, SanityFail, or EngineDisagreement
    //    so real verified attacks are never masked and unverified witnesses never raise spurious
    //    EngineDisagreement.
    let mut all_witnesses = Vec::new();
    if let Some(OverallEngineStatus::CandidateBurnt(ws)) = tam_overall {
        all_witnesses.extend(ws.iter().cloned());
    }
    if let Some(OverallEngineStatus::CandidateBurnt(ws)) = pv_overall {
        all_witnesses.extend(ws.iter().cloned());
    }
    if !all_witnesses.is_empty() {
        for w in &all_witnesses {
            let rv = replay_symbolic_attack(model, w);
            replay_verifications.push(rv);
        }
        let any_verified = replay_verifications.iter().any(|r| r.reexecuted_verified);
        // Kimi:RT-4-1: never silently swallow failed replay reasons when another witness verified.
        for fr in replay_verifications.iter().filter(|r| !r.reexecuted_verified) {
            notes.push(format!(
                "replay failed for engine={} property=`{}`: {}",
                fr.engine,
                fr.property,
                fr.failure_reason.as_deref().unwrap_or("unspecified failure")
            ));
        }
        if !any_verified {
            notes.push(
                "REPLAY-FAILED: candidate attack witness(es) failed independent Dolev-Yao replay"
                    .to_string(),
            );
            if matches!(
                tam_overall,
                Some(OverallEngineStatus::ModelIllformed(_) | OverallEngineStatus::Unsupported(_))
            ) {
                notes.push(format!("other engine (tamarin) status: {tam_overall:?}"));
            }
            if matches!(
                pv_overall,
                Some(OverallEngineStatus::ModelIllformed(_) | OverallEngineStatus::Unsupported(_))
            ) {
                notes.push(format!("other engine (proverif) status: {pv_overall:?}"));
            }
            let bundle = write_bug_bundle(
                bundle_root,
                "replay_failed",
                &digest,
                oven_source,
                spthy_source,
                pv_source,
                tamarin_report.as_ref(),
                proverif_report.as_ref(),
                &replay_verifications,
                &notes,
            );
            return CombinedVerificationResult {
                protocol_name: model.name.clone(),
                verdict: EngineVerdictKind::ReplayFailed,
                fragment: model.fragment.clone(),
                model_digest: digest,
                tamarin_report,
                proverif_report,
                replay_verifications,
                notes,
                bug_bundle_dir: bundle,
                experimental_badge: false,
            };
        }
        if tam_proved || pv_proved {
            notes.push(format!(
                "ENGINE-DISAGREEMENT on `{}`: verified attack replayed while other engine reported PROVED (tamarin={tam_overall:?}, proverif={pv_overall:?})",
                model.name
            ));
            let bundle = write_bug_bundle(
                bundle_root,
                "disagreement",
                &digest,
                oven_source,
                spthy_source,
                pv_source,
                tamarin_report.as_ref(),
                proverif_report.as_ref(),
                &replay_verifications,
                &notes,
            );
            return CombinedVerificationResult {
                protocol_name: model.name.clone(),
                verdict: EngineVerdictKind::EngineDisagreement,
                fragment: model.fragment.clone(),
                model_digest: digest,
                tamarin_report,
                proverif_report,
                replay_verifications,
                notes,
                bug_bundle_dir: bundle,
                experimental_badge: false,
            };
        }
        notes.push("attack witness independently replayed and verified".to_string());
        if matches!(
            tam_overall,
            Some(
                OverallEngineStatus::ModelIllformed(_)
                    | OverallEngineStatus::Unsupported(_)
                    | OverallEngineStatus::Admitted(_)
            )
        ) {
            notes.push(format!(
                "tamarin did not confirm (attack already verified by replay): {tam_overall:?}"
            ));
        }
        if matches!(
            pv_overall,
            Some(
                OverallEngineStatus::ModelIllformed(_)
                    | OverallEngineStatus::Unsupported(_)
                    | OverallEngineStatus::Admitted(_)
            )
        ) {
            notes.push(format!(
                "proverif did not confirm (attack already verified by replay): {pv_overall:?}"
            ));
        }
        return CombinedVerificationResult {
            protocol_name: model.name.clone(),
            verdict: EngineVerdictKind::Burnt,
            fragment: model.fragment.clone(),
            model_digest: digest,
            tamarin_report,
            proverif_report,
            replay_verifications,
            notes,
            bug_bundle_dir: None,
            experimental_badge: false,
        };
    }

    // 2. Check for ModelIllformed from either engine when no verified attack witness exists.
    if let Some(OverallEngineStatus::ModelIllformed(reason)) = tam_overall {
        notes.push(format!("tamarin reported MODEL-ILLFORMED: {reason}"));
        return CombinedVerificationResult {
            protocol_name: model.name.clone(),
            verdict: EngineVerdictKind::ModelIllformed,
            fragment: model.fragment.clone(),
            model_digest: digest,
            tamarin_report,
            proverif_report,
            replay_verifications,
            notes,
            bug_bundle_dir: None,
            experimental_badge: false,
        };
    }
    if let Some(OverallEngineStatus::ModelIllformed(reason)) = pv_overall {
        notes.push(format!("proverif reported MODEL-ILLFORMED: {reason}"));
        return CombinedVerificationResult {
            protocol_name: model.name.clone(),
            verdict: EngineVerdictKind::ModelIllformed,
            fragment: model.fragment.clone(),
            model_digest: digest,
            tamarin_report,
            proverif_report,
            replay_verifications,
            notes,
            bug_bundle_dir: None,
            experimental_badge: false,
        };
    }

    // 3. Kimi:RT-1-8 & Opus:RT-6-1: NEVER demote admitted axioms or failed O12 sanity
    //    from either engine to advisory and return `Proved`.
    let tam_sanity_fail = tamarin_report
        .as_ref()
        .map(report_sanity_failures)
        .unwrap_or_default();
    let pv_sanity_fail = proverif_report
        .as_ref()
        .map(report_sanity_failures)
        .unwrap_or_default();
    if !tam_sanity_fail.is_empty() || !pv_sanity_fail.is_empty() {
        let has_explicit_sanity_fail = [&tamarin_report, &proverif_report]
            .into_iter()
            .flatten()
            .any(|rep| {
                rep.obligations
                    .values()
                    .any(|s| matches!(s, crate::status::ObligationStatus::SanityFail { .. }))
            });
        if !tam_sanity_fail.is_empty() {
            notes.push(format!(
                "tamarin failed O12 sanity check: {}",
                tam_sanity_fail.join("; ")
            ));
        }
        if !pv_sanity_fail.is_empty() {
            notes.push(format!(
                "proverif failed O12 sanity check: {}",
                pv_sanity_fail.join("; ")
            ));
        }
        return CombinedVerificationResult {
            protocol_name: model.name.clone(),
            verdict: if has_explicit_sanity_fail {
                EngineVerdictKind::ModelIllformed
            } else {
                EngineVerdictKind::Unknown
            },
            fragment: model.fragment.clone(),
            model_digest: digest,
            tamarin_report,
            proverif_report,
            replay_verifications,
            notes,
            bug_bundle_dir: None,
            experimental_badge: false,
        };
    }

    let tam_admitted = tamarin_report
        .as_ref()
        .map(report_admitted_items)
        .unwrap_or_default();
    let pv_admitted = proverif_report
        .as_ref()
        .map(report_admitted_items)
        .unwrap_or_default();
    if !tam_admitted.is_empty() || !pv_admitted.is_empty() {
        if !tam_admitted.is_empty() {
            notes.push(format!(
                "tamarin reported admitted axiom(s): {}; refusing to return PROVED",
                tam_admitted.join("; ")
            ));
        }
        if !pv_admitted.is_empty() {
            notes.push(format!(
                "proverif reported admitted axiom(s): {}; refusing to return PROVED",
                pv_admitted.join("; ")
            ));
        }
        return CombinedVerificationResult {
            protocol_name: model.name.clone(),
            verdict: EngineVerdictKind::Unknown,
            fragment: model.fragment.clone(),
            model_digest: digest,
            tamarin_report,
            proverif_report,
            replay_verifications,
            notes,
            bug_bundle_dir: None,
            experimental_badge: false,
        };
    }

    // 4. Kimi:RT-1-7: zero security obligations must NEVER return `Proved`.
    if model.obligations.is_empty() {
        notes.push("protocol has 0 security obligations".to_string());
        return CombinedVerificationResult {
            protocol_name: model.name.clone(),
            verdict: EngineVerdictKind::Unknown,
            fragment: model.fragment.clone(),
            model_digest: digest,
            tamarin_report,
            proverif_report,
            replay_verifications,
            notes,
            bug_bundle_dir: None,
            experimental_badge: false,
        };
    }

    // Kimi:RT-1-35: Refuse to award `Proved` when the protocol uses unframed variable-length
    // concatenation (`||`) lowered as injective tuple pairing; verified `Burnt` attacks remain.
    if model.has_unframed_concat && (tam_proved || pv_proved) {
        notes.push(
            "unframed concatenation (`||`) cannot be soundly proved under injective symbolic tuple pairing; use fixed-width inputs or injective transcript encoding".to_string(),
        );
        return CombinedVerificationResult {
            protocol_name: model.name.clone(),
            verdict: EngineVerdictKind::Unknown,
            fragment: model.fragment.clone(),
            model_digest: digest,
            tamarin_report,
            proverif_report,
            replay_verifications,
            notes,
            bug_bundle_dir: None,
            experimental_badge: false,
        };
    }

    // 5. Both PROVED or PROVED + UNKNOWN(NO-PROOF | INCONCLUSIVE | UNSUPPORTED) -> PROVED.
    //    Opus:RT-6-1: only list the proving engine(s) as PROVED; never imply an Unknown engine proved it.
    //    Opus:RT-6-5: default missing version to `"unknown"`, never hardcoded `"2.05"`.
    if tam_proved || pv_proved {
        if let Some(rep) = &tamarin_report {
            if matches!(rep.overall, OverallEngineStatus::Proved) {
                notes.push(format!(
                    "PROVED by tamarin ({}, digest={})",
                    rep.version.as_deref().unwrap_or("unknown"),
                    &digest[..12.min(digest.len())]
                ));
            } else {
                notes.push(format!("tamarin did NOT prove (status: {:?})", rep.overall));
            }
        }
        if let Some(rep) = &proverif_report {
            if matches!(rep.overall, OverallEngineStatus::Proved) {
                notes.push(format!(
                    "PROVED by proverif ({}, digest={})",
                    rep.version.as_deref().unwrap_or("unknown"),
                    &digest[..12.min(digest.len())]
                ));
            } else {
                notes.push(format!("proverif did NOT prove (status: {:?})", rep.overall));
            }
        }
        return CombinedVerificationResult {
            protocol_name: model.name.clone(),
            verdict: EngineVerdictKind::Proved,
            fragment: model.fragment.clone(),
            model_digest: digest,
            tamarin_report,
            proverif_report,
            replay_verifications,
            notes,
            bug_bundle_dir: None,
            experimental_badge: false,
        };
    }

    // 5. Neither definite -> UNKNOWN.
    notes.push(format!(
        "no definite verdict (tamarin={tam_overall:?}, proverif={pv_overall:?})"
    ));
    CombinedVerificationResult {
        protocol_name: model.name.clone(),
        verdict: EngineVerdictKind::Unknown,
        fragment: model.fragment.clone(),
        model_digest: digest,
        tamarin_report,
        proverif_report,
        replay_verifications,
        notes,
        bug_bundle_dir: None,
        experimental_badge: false,
    }
}

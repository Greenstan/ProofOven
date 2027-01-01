//! Multi-engine agreement combiner, bug-bundle writer, and O12 self-consistency
//! checks (`plan/engines.md` §2–§3).

use crate::ir_model::{lower_to_symbolic_model, SymbolicFragment, SymbolicProtocolModel};
use crate::proverif::{run_proverif, translate_to_proverif, ProVerifExecError, ProVerifRunOptions};
use crate::replay::{replay_symbolic_attack, ReplayVerification};
use crate::status::{OverallEngineStatus, ParsedEngineReport};
use crate::tamarin::{
    run_tamarin, swap_diff_in_model, translate_to_tamarin, TamarinExecError, TamarinRunOptions,
};
use proofoven_ir::{audit_types::CheckOutcome, TypedIr};
use proofoven_syntax::SourceFile;
use serde::{Deserialize, Serialize};
use std::path::{Path, PathBuf};
use std::time::Duration;

/// Caller-selected engine routing strategy.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum EngineSelection {
    /// Run both Tamarin and ProVerif on shared fragments; Tamarin only on XOR/pairing.
    Auto,
    Tamarin,
    ProVerif,
    Both,
    /// Opt-in experimental native engine (never triggered by silent fallback!).
    Native,
}

/// Top-level combined verdict kind (`plan/engines.md` §2).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "SCREAMING-KEBAB-CASE")]
pub enum EngineVerdictKind {
    Proved,
    Burnt,
    Unknown,
    ModelIllformed,
    EngineUnavailable,
    EngineDisagreement,
    ReplayFailed,
}

/// Options controlling `verify_symbolic_protocol`.
#[derive(Debug, Clone)]
pub struct VerifyOptions {
    pub selection: EngineSelection,
    pub timeout: Duration,
    pub bundle_dir: Option<PathBuf>,
    pub tamarin_opts: TamarinRunOptions,
    pub proverif_opts: ProVerifRunOptions,
}

impl Default for VerifyOptions {
    fn default() -> Self {
        Self {
            selection: EngineSelection::Auto,
            timeout: Duration::from_secs(60),
            bundle_dir: None,
            tamarin_opts: TamarinRunOptions::default(),
            proverif_opts: ProVerifRunOptions::default(),
        }
    }
}

/// Combined multi-engine verification outcome with full provenance.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CombinedVerificationResult {
    pub protocol_name: String,
    pub verdict: EngineVerdictKind,
    pub fragment: SymbolicFragment,
    pub model_digest: String,
    pub tamarin_report: Option<ParsedEngineReport>,
    pub proverif_report: Option<ParsedEngineReport>,
    pub replay_verifications: Vec<ReplayVerification>,
    pub notes: Vec<String>,
    pub bug_bundle_dir: Option<PathBuf>,
    pub experimental_badge: bool,
}

/// Verify an `.oven` protocol using the reference symbolic engines according to
/// `plan/engines.md` §2 (no silent fallback; mandatory replay for `Burnt`;
/// automatic bug-bundle dump on `EngineDisagreement` or `ReplayFailed`).
pub fn verify_symbolic_protocol(
    source: &SourceFile,
    ir: &TypedIr,
    opts: &VerifyOptions,
) -> CombinedVerificationResult {
    let model = match lower_to_symbolic_model(source, ir) {
        Ok(m) => m,
        Err(err) => {
            return CombinedVerificationResult {
                protocol_name: "unknown".to_string(),
                verdict: EngineVerdictKind::ModelIllformed,
                fragment: SymbolicFragment::Unsupported(err.to_string()),
                model_digest: String::new(),
                tamarin_report: None,
                proverif_report: None,
                replay_verifications: Vec::new(),
                notes: vec![format!("lowering failed: {err}")],
                bug_bundle_dir: None,
                experimental_badge: false,
            };
        }
    };

    if opts.selection == EngineSelection::Native {
        return CombinedVerificationResult {
            protocol_name: model.name.clone(),
            verdict: EngineVerdictKind::Unknown,
            fragment: model.fragment.clone(),
            model_digest: model.model_digest(),
            tamarin_report: None,
            proverif_report: None,
            replay_verifications: Vec::new(),
            notes: vec![
                "EXPERIMENTAL: native engine requested explicitly via --engine native; not routed through reference engines".to_string(),
            ],
            bug_bundle_dir: None,
            experimental_badge: true,
        };
    }

    if let SymbolicFragment::Unsupported(ref reason) = model.fragment {
        return CombinedVerificationResult {
            protocol_name: model.name.clone(),
            verdict: EngineVerdictKind::ModelIllformed,
            fragment: model.fragment.clone(),
            model_digest: model.model_digest(),
            tamarin_report: None,
            proverif_report: None,
            replay_verifications: Vec::new(),
            notes: vec![format!("unsupported symbolic construct: {reason}")],
            bug_bundle_dir: None,
            experimental_badge: false,
        };
    }

    let has_trace_obs = model
        .obligations
        .iter()
        .any(|o| !matches!(o, crate::ir_model::SecurityObligation::DiffEquiv { .. }));
    let run_additive_trace = model.has_diff && has_trace_obs;
    let run_tam = match opts.selection {
        EngineSelection::Auto => model.fragment.runs_tamarin(),
        EngineSelection::Tamarin | EngineSelection::Both => true,
        EngineSelection::ProVerif | EngineSelection::Native => false,
    };
    let run_pv = match opts.selection {
        EngineSelection::Auto => model.fragment.runs_proverif(),
        EngineSelection::ProVerif | EngineSelection::Both => true,
        EngineSelection::Tamarin | EngineSelection::Native => false,
    };

    let mut notes = Vec::new();
    if opts.selection == EngineSelection::Auto && !run_pv {
        notes.push(format!(
            "ProVerif skipped for fragment {:?} (guard P5: AC XOR/pairings routed to Tamarin primary)",
            model.fragment
        ));
    }

    let mut tam_src = String::new();
    let mut tam_report = None;
    if run_tam {
        // When `diff(...)` is present alongside trace secrecy/agreement obligations (`FAM-11`),
        // run trace-mode FIRST (`diff_mode = false`) so a dead `diff(kp, kp)` can never mask a
        // trace attack, then only run diff-mode if trace-mode did not find a verified violation.
        let primary_diff_mode = model.has_diff && !run_additive_trace;
        match crate::tamarin::translate_to_tamarin_with_mode(&model, primary_diff_mode) {
            Ok(tr) => {
                tam_src = tr.source.clone();
                let mut t_opts = opts.tamarin_opts.clone();
                t_opts.timeout = opts.timeout;
                if tr.is_diff {
                    t_opts.diff_mode = true;
                }
                match run_tamarin(&tr.source, &tr.expected_obligations, &t_opts) {
                    Ok(mut rep) => {
                        if run_additive_trace
                            && !matches!(rep.overall, OverallEngineStatus::CandidateBurnt(_))
                        {
                            match crate::tamarin::translate_to_tamarin_with_mode(&model, true) {
                                Ok(dtr) => {
                                    let mut d_opts = opts.tamarin_opts.clone();
                                    d_opts.timeout = opts.timeout;
                                    d_opts.diff_mode = true;
                                    match run_tamarin(
                                        &dtr.source,
                                        &dtr.expected_obligations,
                                        &d_opts,
                                    ) {
                                        Ok(drep) => {
                                            merge_additive_diff_report(
                                                &mut rep,
                                                drep,
                                                dtr.source,
                                                &mut tam_src,
                                            );
                                        }
                                        Err(TamarinExecError::Unavailable {
                                            binary,
                                            install_hint,
                                        }) => {
                                            return CombinedVerificationResult {
                                                protocol_name: model.name.clone(),
                                                verdict: EngineVerdictKind::EngineUnavailable,
                                                fragment: model.fragment.clone(),
                                                model_digest: model.model_digest(),
                                                tamarin_report: None,
                                                proverif_report: None,
                                                replay_verifications: Vec::new(),
                                                notes: vec![format!(
                                                    "UNKNOWN(ENGINE-UNAVAILABLE({binary})): {install_hint}"
                                                )],
                                                bug_bundle_dir: None,
                                                experimental_badge: false,
                                            };
                                        }
                                        Err(TamarinExecError::GuardRejected(msg)) => {
                                            let note_msg = format!(
                                                "Tamarin diff-mode safety guard rejected model: {msg}"
                                            );
                                            apply_diff_overall(
                                                &mut rep,
                                                OverallEngineStatus::ModelIllformed(msg),
                                            );
                                            extend_unique(&mut rep.errors, vec![note_msg.clone()]);
                                            notes.push(note_msg);
                                        }
                                        Err(TamarinExecError::Io(msg)) => {
                                            let err_msg = format!("diff-mode I/O error: {msg}");
                                            apply_diff_overall(
                                                &mut rep,
                                                OverallEngineStatus::UnknownInconclusive(
                                                    err_msg.clone(),
                                                ),
                                            );
                                            extend_unique(&mut rep.errors, vec![err_msg.clone()]);
                                            notes.push(format!("Tamarin {err_msg}"));
                                        }
                                    }
                                }
                                Err(err) => {
                                    let err_msg =
                                        format!("Tamarin diff-mode translation failed: {err}");
                                    apply_diff_overall(
                                        &mut rep,
                                        OverallEngineStatus::ModelIllformed(err_msg.clone()),
                                    );
                                    extend_unique(&mut rep.errors, vec![err_msg.clone()]);
                                    notes.push(err_msg);
                                }
                            }
                        }
                        tam_report = Some(rep);
                    }
                    Err(TamarinExecError::Unavailable {
                        binary,
                        install_hint,
                    }) => {
                        return CombinedVerificationResult {
                            protocol_name: model.name.clone(),
                            verdict: EngineVerdictKind::EngineUnavailable,
                            fragment: model.fragment.clone(),
                            model_digest: model.model_digest(),
                            tamarin_report: None,
                            proverif_report: None,
                            replay_verifications: Vec::new(),
                            notes: vec![format!(
                                "UNKNOWN(ENGINE-UNAVAILABLE({binary})): {install_hint}"
                            )],
                            bug_bundle_dir: None,
                            experimental_badge: false,
                        };
                    }
                    Err(TamarinExecError::GuardRejected(msg)) => {
                        return CombinedVerificationResult {
                            protocol_name: model.name.clone(),
                            verdict: EngineVerdictKind::ModelIllformed,
                            fragment: model.fragment.clone(),
                            model_digest: model.model_digest(),
                            tamarin_report: None,
                            proverif_report: None,
                            replay_verifications: Vec::new(),
                            notes: vec![msg],
                            bug_bundle_dir: None,
                            experimental_badge: false,
                        };
                    }
                    Err(TamarinExecError::Io(msg)) => {
                        return CombinedVerificationResult {
                            protocol_name: model.name.clone(),
                            verdict: EngineVerdictKind::Unknown,
                            fragment: model.fragment.clone(),
                            model_digest: model.model_digest(),
                            tamarin_report: None,
                            proverif_report: None,
                            replay_verifications: Vec::new(),
                            notes: vec![format!("tamarin I/O error: {msg}")],
                            bug_bundle_dir: None,
                            experimental_badge: false,
                        };
                    }
                }
            }
            Err(err) => {
                return CombinedVerificationResult {
                    protocol_name: model.name.clone(),
                    verdict: EngineVerdictKind::ModelIllformed,
                    fragment: model.fragment.clone(),
                    model_digest: model.model_digest(),
                    tamarin_report: None,
                    proverif_report: None,
                    replay_verifications: Vec::new(),
                    notes: vec![format!("Tamarin translation failed: {err}")],
                    bug_bundle_dir: None,
                    experimental_badge: false,
                };
            }
        }
    }

    let mut pv_src = String::new();
    let mut pv_report = None;
    if run_pv {
        let primary_diff_mode = model.has_diff && !run_additive_trace;
        match crate::proverif::translate_to_proverif_with_mode(&model, false, primary_diff_mode)
            .map_err(crate::ir_model::ModelError::UnsupportedConstruct)
        {
            Ok(tr) => {
                pv_src = tr.source.clone();
                let mut p_opts = opts.proverif_opts.clone();
                p_opts.timeout = opts.timeout;
                match run_proverif(&tr.source, &tr.expected_obligations, &p_opts) {
                    Ok(mut rep) => {
                        if run_additive_trace
                            && !matches!(rep.overall, OverallEngineStatus::CandidateBurnt(_))
                        {
                            match crate::proverif::translate_to_proverif_with_mode(
                                &model, false, true,
                            ) {
                                Ok(dtr) => {
                                    let mut d_opts = opts.proverif_opts.clone();
                                    d_opts.timeout = opts.timeout;
                                    match run_proverif(
                                        &dtr.source,
                                        &dtr.expected_obligations,
                                        &d_opts,
                                    ) {
                                        Ok(drep) => {
                                            merge_additive_diff_report(
                                                &mut rep,
                                                drep,
                                                dtr.source,
                                                &mut pv_src,
                                            );
                                        }
                                        Err(ProVerifExecError::Unavailable {
                                            binary,
                                            install_hint,
                                        }) => {
                                            return CombinedVerificationResult {
                                                protocol_name: model.name.clone(),
                                                verdict: EngineVerdictKind::EngineUnavailable,
                                                fragment: model.fragment.clone(),
                                                model_digest: model.model_digest(),
                                                tamarin_report: tam_report,
                                                proverif_report: None,
                                                replay_verifications: Vec::new(),
                                                notes: vec![format!(
                                                    "UNKNOWN(ENGINE-UNAVAILABLE({binary})): {install_hint}"
                                                )],
                                                bug_bundle_dir: None,
                                                experimental_badge: false,
                                            };
                                        }
                                        Err(ProVerifExecError::GuardRejected(msg)) => {
                                            let note_msg = format!(
                                                "ProVerif diff-mode safety guard rejected model: {msg}"
                                            );
                                            apply_diff_overall(
                                                &mut rep,
                                                OverallEngineStatus::ModelIllformed(msg),
                                            );
                                            extend_unique(&mut rep.errors, vec![note_msg.clone()]);
                                            notes.push(note_msg);
                                        }
                                        Err(ProVerifExecError::Io(msg)) => {
                                            let err_msg = format!("diff-mode I/O error: {msg}");
                                            apply_diff_overall(
                                                &mut rep,
                                                OverallEngineStatus::UnknownInconclusive(
                                                    err_msg.clone(),
                                                ),
                                            );
                                            extend_unique(&mut rep.errors, vec![err_msg.clone()]);
                                            notes.push(format!("ProVerif {err_msg}"));
                                        }
                                    }
                                }
                                Err(err) => {
                                    if is_proverif_unsupported_exclusion(&model, &err) {
                                        apply_diff_overall(
                                            &mut rep,
                                            OverallEngineStatus::Unsupported(err.clone()),
                                        );
                                        notes.push(format!(
                                            "ProVerif diff-mode marked UNSUPPORTED (translation): {err}"
                                        ));
                                    } else {
                                        let err_msg = format!(
                                            "ProVerif diff-mode translation failed: {err}"
                                        );
                                        apply_diff_overall(
                                            &mut rep,
                                            OverallEngineStatus::ModelIllformed(err_msg.clone()),
                                        );
                                        extend_unique(&mut rep.errors, vec![err_msg.clone()]);
                                        notes.push(err_msg);
                                    }
                                }
                            }
                        }
                        pv_report = Some(rep);
                    }
                    Err(ProVerifExecError::Unavailable {
                        binary,
                        install_hint,
                    }) => {
                        return CombinedVerificationResult {
                            protocol_name: model.name.clone(),
                            verdict: EngineVerdictKind::EngineUnavailable,
                            fragment: model.fragment.clone(),
                            model_digest: model.model_digest(),
                            tamarin_report: tam_report,
                            proverif_report: None,
                            replay_verifications: Vec::new(),
                            notes: vec![format!(
                                "UNKNOWN(ENGINE-UNAVAILABLE({binary})): {install_hint}"
                            )],
                            bug_bundle_dir: None,
                            experimental_badge: false,
                        };
                    }
                    Err(ProVerifExecError::GuardRejected(msg)) => {
                        return CombinedVerificationResult {
                            protocol_name: model.name.clone(),
                            verdict: EngineVerdictKind::ModelIllformed,
                            fragment: model.fragment.clone(),
                            model_digest: model.model_digest(),
                            tamarin_report: tam_report,
                            proverif_report: None,
                            replay_verifications: Vec::new(),
                            notes: vec![msg],
                            bug_bundle_dir: None,
                            experimental_badge: false,
                        };
                    }
                    Err(ProVerifExecError::Io(msg)) => {
                        return CombinedVerificationResult {
                            protocol_name: model.name.clone(),
                            verdict: EngineVerdictKind::Unknown,
                            fragment: model.fragment.clone(),
                            model_digest: model.model_digest(),
                            tamarin_report: tam_report,
                            proverif_report: None,
                            replay_verifications: Vec::new(),
                            notes: vec![format!("proverif I/O error: {msg}")],
                            bug_bundle_dir: None,
                            experimental_badge: false,
                        };
                    }
                }
            }
            Err(err) => {
                // DS:EXT-GW5-38: treat ProVerif's unsupported-XOR / unsupported-construct error
                // as `OverallEngineStatus::Unsupported` (not `ModelIllformed`) so Tamarin's real
                // verified attack is never masked when both engines are requested.
                let is_unsupported_xor_or_construct = matches!(
                    &err,
                    crate::ir_model::ModelError::UnsupportedConstruct(msg)
                        if is_proverif_unsupported_exclusion(&model, msg)
                );
                if is_unsupported_xor_or_construct {
                    notes.push(format!(
                        "ProVerif marked UNSUPPORTED (translation): {err}"
                    ));
                    pv_report = Some(ParsedEngineReport {
                        engine: "proverif".to_string(),
                        version: None,
                        exit_code: None,
                        timed_out: false,
                        obligations: std::collections::BTreeMap::new(),
                        missing_obligations: Vec::new(),
                        duplicate_obligations: Vec::new(),
                        warnings: Vec::new(),
                        errors: Vec::new(),
                        advisories: Vec::new(),
                        unrecognized_lines: Vec::new(),
                        overall: OverallEngineStatus::Unsupported(err.to_string()),
                    });
                } else {
                    return CombinedVerificationResult {
                        protocol_name: model.name.clone(),
                        verdict: EngineVerdictKind::ModelIllformed,
                        fragment: model.fragment.clone(),
                        model_digest: model.model_digest(),
                        tamarin_report: tam_report,
                        proverif_report: None,
                        replay_verifications: Vec::new(),
                        notes: vec![format!("ProVerif translation failed: {err}")],
                        bug_bundle_dir: None,
                        experimental_badge: false,
                    };
                }
            }
        }
    }

    let mut combined = combine_reports(
        &model,
        &source.source,
        &tam_src,
        &pv_src,
        tam_report,
        pv_report,
        opts.bundle_dir.as_deref(),
    );
    combined.notes.splice(0..0, notes);
    combined
}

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

fn is_proverif_unsupported_exclusion(model: &SymbolicProtocolModel, err: &str) -> bool {
    let msg_lower = err.to_ascii_lowercase();
    model.has_xor
        || model.has_pairing
        || msg_lower.contains("xor")
        || msg_lower.contains("keystreamunique")
        || msg_lower.contains("pairing")
}

fn obligation_status_severity(status: &crate::status::ObligationStatus) -> u8 {
    match status {
        crate::status::ObligationStatus::SanityPass { .. }
        | crate::status::ObligationStatus::Proved { .. } => 0,
        crate::status::ObligationStatus::UnknownNoProof { .. }
        | crate::status::ObligationStatus::UnknownInconclusive { .. } => 1,
        crate::status::ObligationStatus::Admitted { .. } => 2,
        crate::status::ObligationStatus::SanityFail { .. } => 3,
        crate::status::ObligationStatus::ModelIllformed { .. } => 4,
        crate::status::ObligationStatus::CandidateBurnt { .. } => 5,
    }
}

fn overall_status_severity(status: &OverallEngineStatus) -> u8 {
    match status {
        OverallEngineStatus::Proved => 0,
        OverallEngineStatus::Unsupported(_) => 1,
        OverallEngineStatus::UnknownNoProof(_) => 2,
        OverallEngineStatus::UnknownInconclusive(_) => 3,
        OverallEngineStatus::Admitted(_) => 4,
        OverallEngineStatus::ModelIllformed(_) => 5,
        OverallEngineStatus::CandidateBurnt(_) => 6,
    }
}

fn apply_diff_overall(base: &mut ParsedEngineReport, diff_overall: OverallEngineStatus) -> bool {
    if overall_status_severity(&diff_overall) > overall_status_severity(&base.overall) {
        base.overall = diff_overall;
        true
    } else {
        false
    }
}

fn extend_unique(target: &mut Vec<String>, extra: Vec<String>) {
    for item in extra {
        if !target.contains(&item) {
            target.push(item);
        }
    }
}

fn merge_additive_diff_report(
    base: &mut ParsedEngineReport,
    diff: ParsedEngineReport,
    diff_source: String,
    active_source: &mut String,
) {
    for (k, v) in diff.obligations {
        match base.obligations.get(&k) {
            Some(existing)
                if obligation_status_severity(&v) <= obligation_status_severity(existing) => {}
            _ => {
                base.obligations.insert(k, v);
            }
        }
    }
    extend_unique(&mut base.warnings, diff.warnings);
    extend_unique(&mut base.errors, diff.errors);
    extend_unique(&mut base.advisories, diff.advisories);
    extend_unique(&mut base.missing_obligations, diff.missing_obligations);
    extend_unique(&mut base.duplicate_obligations, diff.duplicate_obligations);
    extend_unique(&mut base.unrecognized_lines, diff.unrecognized_lines);
    let diff_is_burnt = matches!(diff.overall, OverallEngineStatus::CandidateBurnt(_));
    if apply_diff_overall(base, diff.overall) && diff_is_burnt {
        *active_source = diff_source;
    }
}

fn report_admitted_items(rep: &ParsedEngineReport) -> Vec<String> {
    let mut items = Vec::new();
    if let OverallEngineStatus::Admitted(list) = &rep.overall {
        items.extend(list.iter().cloned());
    }
    for (name, status) in &rep.obligations {
        if let crate::status::ObligationStatus::Admitted { items: ob_items } = status {
            for it in ob_items {
                items.push(format!("{name}: {it}"));
            }
        }
    }
    items
}

fn report_sanity_failures(rep: &ParsedEngineReport) -> Vec<String> {
    let mut failures = Vec::new();
    for (name, status) in &rep.obligations {
        if let crate::status::ObligationStatus::SanityFail { detail } = status {
            failures.push(format!("{name}: {detail}"));
        }
    }
    if let OverallEngineStatus::UnknownInconclusive(reason) = &rep.overall {
        let lower = reason.to_ascii_lowercase();
        if lower.contains("sanity-failed")
            || lower.contains("sanity fail")
            || lower.contains("vacuous")
        {
            failures.push(reason.clone());
        }
    }
    failures
}

fn create_private_dir(path: &Path) -> std::io::Result<()> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::{DirBuilderExt, PermissionsExt};
        let mut builder = std::fs::DirBuilder::new();
        builder.recursive(true).mode(0o700);
        match builder.create(path) {
            Ok(()) => {}
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {}
            Err(e) => return Err(e),
        }
        let meta = std::fs::symlink_metadata(path)?;
        if meta.file_type().is_symlink() || !meta.is_dir() {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidInput,
                "bug bundle path is not a regular directory",
            ));
        }
        std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o700))?;
        Ok(())
    }
    #[cfg(not(unix))]
    {
        std::fs::create_dir_all(path)
    }
}

#[allow(clippy::too_many_arguments)]
fn write_bug_bundle(
    bundle_root: Option<&Path>,
    prefix: &str,
    digest: &str,
    oven_source: &str,
    spthy_source: &str,
    pv_source: &str,
    tamarin_report: Option<&ParsedEngineReport>,
    proverif_report: Option<&ParsedEngineReport>,
    replays: &[ReplayVerification],
    notes: &[String],
) -> Option<PathBuf> {
    // Opus:RT-6-4: write bug bundles into a private user-scoped 0700 directory (pid-scoped
    // default under temp_dir, never predictable world-readable `/tmp/proofoven_bug_bundles`).
    let base_dir = bundle_root.map(PathBuf::from).unwrap_or_else(|| {
        std::env::temp_dir().join(format!("proofoven_bug_bundles_{}", std::process::id()))
    });
    let short_hash = &digest[..12.min(digest.len())];
    let dir = base_dir.join(format!("{prefix}_{short_hash}"));
    if create_private_dir(&base_dir).is_err() || create_private_dir(&dir).is_err() {
        return None;
    }
    let _ = std::fs::write(dir.join("source.oven"), oven_source);
    if !spthy_source.is_empty() {
        let _ = std::fs::write(dir.join("model.spthy"), spthy_source);
    }
    if !pv_source.is_empty() {
        let _ = std::fs::write(dir.join("model.pv"), pv_source);
    }
    if let Some(tr) = tamarin_report {
        if let Ok(json) = serde_json::to_string_pretty(tr) {
            let _ = std::fs::write(dir.join("tamarin_report.json"), json);
        }
    }
    if let Some(pr) = proverif_report {
        if let Ok(json) = serde_json::to_string_pretty(pr) {
            let _ = std::fs::write(dir.join("proverif_report.json"), json);
        }
    }
    let meta = serde_json::json!({
        "kind": prefix,
        "model_digest": digest,
        "notes": notes,
        "replays": replays,
        "tamarin_version": tamarin_report.and_then(|r| r.version.clone()),
        "proverif_version": proverif_report.and_then(|r| r.version.clone()),
    });
    if let Ok(json) = serde_json::to_string_pretty(&meta) {
        let _ = std::fs::write(dir.join("metadata.json"), json);
    }
    Some(dir)
}

/// Summary report returned by `run_o12_self_consistency`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct O12Report {
    pub guard_917_passed: bool,
    pub guard_p4_passed: bool,
    pub vacuity_free: bool,
    pub heuristic_invariance_passed: bool,
    pub heuristic_verdicts: Vec<(String, String)>,
    pub duality_passed: bool,
    pub duality_outcome: CheckOutcome<String>,
    pub diff_symmetry_passed: bool,
    pub consistent: bool,
    pub details: Vec<String>,
}

/// Run O12 self-consistency checks (`plan/engines.md` §3.4):
/// - Tamarin `#917` `last()` restriction guard & ProVerif P4 `axiom` guard
/// - Vacuity defense (all `exists-trace` sanity lemmas must pass)
/// - Tamarin heuristic invariance across `--heuristic=S`, `s`, `O`
/// - Duality oracle (`all-traces: φ` vs `exists-trace: ¬φ` must disagree)
/// - Equivalence symmetry (`diff(L, R)` ↔ `diff(R, L)` and `choice[L, R]` ↔ `choice[R, L]`)
pub fn run_o12_self_consistency(
    model: &SymbolicProtocolModel,
    tamarin_opts: &TamarinRunOptions,
    proverif_opts: &ProVerifRunOptions,
) -> O12Report {
    let mut details = Vec::new();
    let tr_tam = match translate_to_tamarin(model) {
        Ok(t) => t,
        Err(e) => {
            return O12Report {
                guard_917_passed: false,
                guard_p4_passed: false,
                vacuity_free: false,
                heuristic_invariance_passed: false,
                heuristic_verdicts: Vec::new(),
                duality_passed: false,
                duality_outcome: CheckOutcome::Skipped {
                    reason: format!("translate_to_tamarin failed: {e}"),
                },
                diff_symmetry_passed: false,
                consistent: false,
                details: vec![format!("translate_to_tamarin failed: {e}")],
            };
        }
    };

    let guard_917_passed = crate::tamarin::validate_tamarin_model(&tr_tam.source).is_ok();
    let guard_p4_passed = match translate_to_proverif(model, false) {
        Ok(tp) => crate::proverif::validate_proverif_model(&tp.source).is_ok(),
        Err(_) => false,
    };

    // 1. Heuristic invariance across built-in non-oracle rankings S, s, C
    //    (`--heuristic=O` requires an external `./oracle` executable).
    let mut heuristic_verdicts = Vec::new();
    let mut vacuity_free = true;
    for h in ['S', 's', 'C'] {
        let mut h_opts = tamarin_opts.clone();
        h_opts.heuristic = Some(h);
        h_opts.diff_mode = tr_tam.is_diff;
        match run_tamarin(&tr_tam.source, &tr_tam.expected_obligations, &h_opts) {
            Ok(rep) => {
                let tag = match &rep.overall {
                    OverallEngineStatus::Proved => "PROVED",
                    OverallEngineStatus::CandidateBurnt(_) => "BURNT",
                    OverallEngineStatus::ModelIllformed(_) => {
                        vacuity_free = false;
                        "MODEL-ILLFORMED"
                    }
                    OverallEngineStatus::UnknownNoProof(_) => "UNKNOWN_NO_PROOF",
                    OverallEngineStatus::UnknownInconclusive(_) => "UNKNOWN_INCONCLUSIVE",
                    OverallEngineStatus::Admitted(_) => "ADMITTED",
                    OverallEngineStatus::Unsupported(_) => "UNSUPPORTED",
                };
                heuristic_verdicts.push((h.to_string(), tag.to_string()));
            }
            Err(e) => {
                heuristic_verdicts.push((h.to_string(), format!("ERROR:{e}")));
                details.push(format!("heuristic {h} failed: {e}"));
            }
        }
    }
    let heuristic_invariance_passed = eval_heuristic_invariance(&heuristic_verdicts);
    if !heuristic_invariance_passed {
        details.push(format!(
            "heuristic invariance failed or inconclusive: {heuristic_verdicts:?}"
        ));
    }

    // 2. Duality check on first `all-traces` secrecy/keystream lemma: check `all-traces φ` vs `exists-trace ¬φ`.
    let duality_outcome = run_duality_check(&tr_tam, tamarin_opts);
    let duality_passed = match &duality_outcome {
        CheckOutcome::CheckedPass => true,
        CheckOutcome::Skipped { reason } => {
            // Not applicable when the theory contains no secrecy lemma (mirrors
            // `diff_symmetry_passed` when `!model.has_diff`), while explicitly
            // preserving `duality_outcome == Skipped` so callers can tell skipped from proved.
            details.push(format!("duality check skipped ({reason})"));
            true
        }
        CheckOutcome::CheckedFail(reason) => {
            details.push(reason.clone());
            false
        }
        CheckOutcome::BudgetExhausted { limit } => {
            details.push(format!("duality check budget exhausted ({limit})"));
            false
        }
    };

    // 3. Diff / choice equivalence symmetry
    let diff_symmetry_passed = if model.has_diff {
        run_diff_symmetry_check(model, tamarin_opts, proverif_opts, &mut details)
    } else {
        true
    };

    let consistent = guard_917_passed
        && guard_p4_passed
        && vacuity_free
        && heuristic_invariance_passed
        && duality_passed
        && diff_symmetry_passed;

    O12Report {
        guard_917_passed,
        guard_p4_passed,
        vacuity_free,
        heuristic_invariance_passed,
        heuristic_verdicts,
        duality_passed,
        duality_outcome,
        diff_symmetry_passed,
        consistent,
        details,
    }
}

fn eval_heuristic_invariance(heuristic_verdicts: &[(String, String)]) -> bool {
    let Some((_, first)) = heuristic_verdicts.first() else {
        return false;
    };
    if first != "PROVED" && first != "BURNT" {
        return false;
    }
    heuristic_verdicts.iter().all(|(_, tag)| tag == first)
}

fn run_duality_check(
    tr: &crate::tamarin::TranslatedTamarin,
    opts: &TamarinRunOptions,
) -> CheckOutcome<String> {
    // Pick the first secrecy lemma in `tr.source` and add its negated `exists-trace` dual.
    let marker = "lemma sec_";
    let Some(pos) = tr.source.find(marker) else {
        return CheckOutcome::Skipped {
            reason: "no secrecy lemma in theory".to_string(),
        };
    };
    let tail = &tr.source[pos..];
    let Some(end_lemma) = tail.find("\n\n") else {
        return CheckOutcome::CheckedFail(
            "duality check failed closed: could not locate end of secrecy lemma block".to_string(),
        );
    };
    let lemma_block = &tail[..end_lemma];
    let Some(name_end) = lemma_block.find(':') else {
        return CheckOutcome::CheckedFail(
            "duality check failed closed: malformed secrecy lemma header (missing ':')".to_string(),
        );
    };
    let lemma_name = lemma_block["lemma ".len()..name_end].trim();
    let Some(q_start) = lemma_block.find('"') else {
        return CheckOutcome::CheckedFail(format!(
            "duality check failed closed: secrecy lemma `{lemma_name}` missing opening quote"
        ));
    };
    let Some(q_rel_end) = lemma_block[q_start + 1..].find('"') else {
        return CheckOutcome::CheckedFail(format!(
            "duality check failed closed: secrecy lemma `{lemma_name}` missing closing quote"
        ));
    };
    let formula = &lemma_block[q_start + 1..q_start + 1 + q_rel_end];
    let Some((lhs, rhs)) = formula.split_once("==>") else {
        return CheckOutcome::CheckedFail(format!(
            "duality check failed closed: secrecy lemma `{lemma_name}` missing `==>` implication"
        ));
    };
    let lhs_ex = lhs.trim().replacen("All ", "Ex ", 1);
    let dual_formula = format!("{lhs_ex} & not ({})", rhs.trim());
    let dual_name = format!("o12_dual_{lemma_name}");
    if !tr.source.contains("\nend\n") {
        return CheckOutcome::CheckedFail(format!(
            "duality check failed closed: theory missing terminating `end` for `{dual_name}`"
        ));
    }
    let augmented = tr.source.replacen(
        "\nend\n",
        &format!("\nlemma {dual_name}: exists-trace\n  \"{dual_formula}\"\n\nend\n"),
        1,
    );
    let mut expected = tr.expected_obligations.clone();
    expected.push((
        dual_name.clone(),
        crate::status::ObligationKind::SanityExistsTrace,
    ));
    match run_tamarin(&augmented, &expected, opts) {
        Ok(rep) => {
            if rep.timed_out {
                return CheckOutcome::BudgetExhausted {
                    limit: format!("tamarin timeout ({:?})", opts.timeout),
                };
            }
            let orig = rep.obligations.get(lemma_name);
            let dual = rep.obligations.get(&dual_name);
            match (orig, dual) {
                (
                    Some(crate::status::ObligationStatus::Proved { .. }),
                    Some(crate::status::ObligationStatus::SanityFail { .. }),
                )
                | (
                    Some(crate::status::ObligationStatus::CandidateBurnt { .. }),
                    Some(crate::status::ObligationStatus::SanityPass { .. }),
                ) => CheckOutcome::CheckedPass,
                // Note: for `exists-trace` duals, `falsified - no trace found` comes back as SanityFail,
                // meaning `all-traces φ` Proved and `exists-trace ¬φ` Falsified -> DISAGREE = consistent!
                _ => CheckOutcome::CheckedFail(format!(
                    "duality mismatch on `{lemma_name}`: orig={orig:?}, dual={dual:?}"
                )),
            }
        }
        Err(e) => {
            if matches!(
                &e,
                TamarinExecError::Unavailable { binary, .. } if binary.contains("timed out")
            ) {
                CheckOutcome::BudgetExhausted {
                    limit: e.to_string(),
                }
            } else {
                CheckOutcome::CheckedFail(format!("duality check failed to run: {e}"))
            }
        }
    }
}

fn run_diff_symmetry_check(
    model: &SymbolicProtocolModel,
    tamarin_opts: &TamarinRunOptions,
    proverif_opts: &ProVerifRunOptions,
    details: &mut Vec<String>,
) -> bool {
    let swapped = swap_diff_in_model(model);
    let mut ok = true;

    if let (Ok(t1), Ok(t2)) = (translate_to_tamarin(model), translate_to_tamarin(&swapped)) {
        let mut to = tamarin_opts.clone();
        to.diff_mode = true;
        if let (Ok(r1), Ok(r2)) = (
            run_tamarin(&t1.source, &t1.expected_obligations, &to),
            run_tamarin(&t2.source, &t2.expected_obligations, &to),
        ) {
            let tag = |o: &OverallEngineStatus| match o {
                OverallEngineStatus::Proved => "PROVED",
                OverallEngineStatus::CandidateBurnt(_) => "BURNT",
                _ => "OTHER",
            };
            if tag(&r1.overall) != tag(&r2.overall) {
                details.push(format!(
                    "Tamarin diff symmetry failed: {:?} vs {:?}",
                    r1.overall, r2.overall
                ));
                ok = false;
            }
        }
    }

    if let (Ok(p1), Ok(p2)) = (
        translate_to_proverif(model, false),
        translate_to_proverif(model, true),
    ) {
        if let (Ok(r1), Ok(r2)) = (
            run_proverif(&p1.source, &p1.expected_obligations, proverif_opts),
            run_proverif(&p2.source, &p2.expected_obligations, proverif_opts),
        ) {
            let tag = |o: &OverallEngineStatus| match o {
                OverallEngineStatus::Proved => "PROVED",
                OverallEngineStatus::CandidateBurnt(_) => "BURNT",
                OverallEngineStatus::UnknownNoProof(_) => "NO_PROOF",
                _ => "OTHER",
            };
            if tag(&r1.overall) != tag(&r2.overall) {
                details.push(format!(
                    "ProVerif choice symmetry failed: {:?} vs {:?}",
                    r1.overall, r2.overall
                ));
                ok = false;
            }
        }
    }

    ok
}

#[cfg(test)]
mod duality_fail_closed_tests {
    use super::*;

    fn mk_tr(source: &str) -> crate::tamarin::TranslatedTamarin {
        crate::tamarin::TranslatedTamarin {
            theory_name: "T".to_string(),
            source: source.to_string(),
            expected_obligations: Vec::new(),
            model_digest: String::new(),
            is_diff: false,
        }
    }

    #[test]
    fn run_duality_check_skips_when_no_secrecy_lemma() {
        let tr = mk_tr("theory T\nbegin\nend\n");
        let outcome = run_duality_check(&tr, &TamarinRunOptions::default());
        assert!(outcome.is_skipped(), "expected Skipped, got {outcome:?}");
        assert!(!outcome.is_pass());
        assert!(!outcome.has_failure());
        assert!(outcome.is_inconclusive());
        assert!(
            matches!(outcome, CheckOutcome::Skipped { ref reason } if !reason.is_empty()),
            "expected non-empty skip reason, got {outcome:?}"
        );
    }

    #[test]
    fn run_duality_check_fails_closed_on_malformed_secrecy_lemma() {
        for bad in [
            // Missing blank line terminator after lemma block
            "theory T\nbegin\nlemma sec_a: all-traces \"All x #i. A(x)@i ==> B(x)@i\"\nend\n",
            // Missing ':'
            "theory T\nbegin\nlemma sec_a all-traces \"All x #i. A(x)@i ==> B(x)@i\"\n\nend\n",
            // Missing quotes
            "theory T\nbegin\nlemma sec_a: all-traces\n  All x #i. A(x)@i ==> B(x)@i\n\nend\n",
            // Missing closing quote
            "theory T\nbegin\nlemma sec_a: all-traces \"All x #i. A(x)@i ==> B(x)@i\n\nend\n",
            // Missing `==>`
            "theory T\nbegin\nlemma sec_a: all-traces \"All x #i. A(x)@i\"\n\nend\n",
            // Missing terminating `\nend\n`
            "theory T\nbegin\nlemma sec_a: all-traces \"All x #i. A(x)@i ==> B(x)@i\"\n\n",
        ] {
            let tr = mk_tr(bad);
            let outcome = run_duality_check(&tr, &TamarinRunOptions::default());
            assert!(
                outcome.is_fail(),
                "expected CheckedFail for malformed theory:\n{bad}\ngot: {outcome:?}"
            );
            assert!(!outcome.is_pass());
            assert!(outcome.has_failure());
            assert!(!outcome.is_inconclusive());
            assert!(
                matches!(outcome, CheckOutcome::CheckedFail(ref msg) if msg.contains("failed closed")),
                "expected fail-closed diagnostic for:\n{bad}\ngot: {outcome:?}"
            );
        }
    }

    #[test]
    fn heuristic_invariance_fails_closed_on_mixed_or_error_verdicts() {
        let mk = |tags: &[&str]| -> Vec<(String, String)> {
            ["S", "s", "C"]
                .iter()
                .zip(tags.iter())
                .map(|(h, t)| (h.to_string(), t.to_string()))
                .collect()
        };

        assert!(eval_heuristic_invariance(&mk(&["PROVED", "PROVED", "PROVED"])));
        assert!(eval_heuristic_invariance(&mk(&["BURNT", "BURNT", "BURNT"])));

        assert!(!eval_heuristic_invariance(&[]));
        assert!(!eval_heuristic_invariance(&mk(&["PROVED", "BURNT", "PROVED"])));
        assert!(!eval_heuristic_invariance(&mk(&[
            "PROVED",
            "UNKNOWN_INCONCLUSIVE",
            "PROVED"
        ])));
        assert!(!eval_heuristic_invariance(&mk(&[
            "PROVED",
            "ADMITTED",
            "PROVED"
        ])));
        assert!(!eval_heuristic_invariance(&mk(&[
            "PROVED",
            "ERROR:timeout",
            "PROVED"
        ])));
        assert!(!eval_heuristic_invariance(&mk(&[
            "PROVED",
            "MODEL-ILLFORMED",
            "PROVED"
        ])));
        assert!(!eval_heuristic_invariance(&mk(&[
            "UNKNOWN_INCONCLUSIVE",
            "UNKNOWN_INCONCLUSIVE",
            "UNKNOWN_INCONCLUSIVE"
        ])));
    }
}

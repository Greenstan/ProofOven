use super::merge::combine_reports;
use super::status_merge::{
    apply_diff_overall, extend_unique, is_proverif_unsupported_exclusion,
    merge_additive_diff_report,
};
use super::types::{
    CombinedVerificationResult, EngineSelection, EngineVerdictKind, VerifyOptions,
};
use crate::ir_model::{lower_to_symbolic_model, SymbolicFragment};
use crate::proverif::{run_proverif, ProVerifExecError};
use crate::status::{OverallEngineStatus, ParsedEngineReport};
use crate::tamarin::{run_tamarin, TamarinExecError};
use proofoven_ir::TypedIr;
use proofoven_syntax::SourceFile;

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

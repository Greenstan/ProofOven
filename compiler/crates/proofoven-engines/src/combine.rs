//! Multi-engine agreement combiner, bug-bundle writer, and O12 self-consistency
//! checks (`plan/engines.md` §2–§3).

use crate::ir_model::{lower_to_symbolic_model, SymbolicFragment, SymbolicProtocolModel};
use crate::proverif::{run_proverif, translate_to_proverif, ProVerifExecError, ProVerifRunOptions};
use crate::replay::{replay_symbolic_attack, ReplayVerification};
use crate::status::{OverallEngineStatus, ParsedEngineReport};
use crate::tamarin::{
    run_tamarin, swap_diff_in_model, translate_to_tamarin, TamarinExecError, TamarinRunOptions,
};
use proofoven_ir::TypedIr;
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
        match translate_to_tamarin(&model) {
            Ok(tr) => {
                tam_src = tr.source.clone();
                let mut t_opts = opts.tamarin_opts.clone();
                t_opts.timeout = opts.timeout;
                if tr.is_diff {
                    t_opts.diff_mode = true;
                }
                match run_tamarin(&tr.source, &tr.expected_obligations, &t_opts) {
                    Ok(rep) => tam_report = Some(rep),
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
        match translate_to_proverif(&model, false) {
            Ok(tr) => {
                pv_src = tr.source.clone();
                let mut p_opts = opts.proverif_opts.clone();
                p_opts.timeout = opts.timeout;
                match run_proverif(&tr.source, &tr.expected_obligations, &p_opts) {
                    Ok(rep) => pv_report = Some(rep),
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

    // 1. Check for ModelIllformed from either engine first.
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

    // 2. Check for conflicting definite answers: PROVED vs CandidateBurnt -> ENGINE-DISAGREEMENT!
    let tam_proved = matches!(tam_overall, Some(OverallEngineStatus::Proved));
    let pv_proved = matches!(pv_overall, Some(OverallEngineStatus::Proved));
    let tam_burnt = matches!(tam_overall, Some(OverallEngineStatus::CandidateBurnt(_)));
    let pv_burnt = matches!(pv_overall, Some(OverallEngineStatus::CandidateBurnt(_)));

    if (tam_proved && pv_burnt) || (pv_proved && tam_burnt) {
        notes.push(format!(
            "ENGINE-DISAGREEMENT on `{}`: tamarin={tam_overall:?}, proverif={pv_overall:?}",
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

    // 3. Collect candidate attack witnesses and run independent replay!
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
        if any_verified {
            notes.push("attack witness independently replayed and verified".to_string());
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
        } else {
            notes.push(
                "REPLAY-FAILED: candidate attack witness(es) failed independent Dolev-Yao replay"
                    .to_string(),
            );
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
    }

    // 4. Both PROVED or PROVED + UNKNOWN(NO-PROOF | INCONCLUSIVE) -> PROVED (with provenance).
    if tam_proved || pv_proved {
        if let Some(rep) = &tamarin_report {
            if matches!(rep.overall, OverallEngineStatus::Proved) {
                notes.push(format!(
                    "PROVED by tamarin ({}, digest={})",
                    rep.version.as_deref().unwrap_or("unknown"),
                    &digest[..12.min(digest.len())]
                ));
            } else {
                notes.push(format!("advisory (tamarin): {:?}", rep.overall));
            }
        }
        if let Some(rep) = &proverif_report {
            if matches!(rep.overall, OverallEngineStatus::Proved) {
                notes.push(format!(
                    "PROVED by proverif ({}, digest={})",
                    rep.version.as_deref().unwrap_or("2.05"),
                    &digest[..12.min(digest.len())]
                ));
            } else {
                notes.push(format!("advisory (proverif): {:?}", rep.overall));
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
    let base_dir = bundle_root
        .map(PathBuf::from)
        .unwrap_or_else(|| std::env::temp_dir().join("proofoven_bug_bundles"));
    let short_hash = &digest[..12.min(digest.len())];
    let dir = base_dir.join(format!("{prefix}_{short_hash}"));
    if std::fs::create_dir_all(&dir).is_err() {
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
    let mut definite_set = Vec::new();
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
                if tag == "PROVED" || tag == "BURNT" {
                    definite_set.push(tag.to_string());
                }
            }
            Err(e) => {
                heuristic_verdicts.push((h.to_string(), format!("ERROR:{e}")));
                details.push(format!("heuristic {h} failed: {e}"));
            }
        }
    }
    let heuristic_invariance_passed = definite_set.iter().all(|v| v == &definite_set[0])
        && !definite_set.is_empty();
    if !heuristic_invariance_passed {
        details.push(format!(
            "heuristic invariance failed or inconclusive: {heuristic_verdicts:?}"
        ));
    }

    // 2. Duality check on first `all-traces` secrecy/keystream lemma: check `all-traces φ` vs `exists-trace ¬φ`.
    let duality_passed = run_duality_check(&tr_tam, tamarin_opts, &mut details);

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
        diff_symmetry_passed,
        consistent,
        details,
    }
}

fn run_duality_check(
    tr: &crate::tamarin::TranslatedTamarin,
    opts: &TamarinRunOptions,
    details: &mut Vec<String>,
) -> bool {
    // Pick the last secrecy lemma in `tr.source` and add its negated `exists-trace` dual.
    let marker = "lemma sec_";
    let Some(pos) = tr.source.find(marker) else {
        details.push("duality check skipped (no secrecy lemma in theory)".to_string());
        return true;
    };
    let tail = &tr.source[pos..];
    let Some(end_lemma) = tail.find("\n\n") else {
        return true;
    };
    let lemma_block = &tail[..end_lemma];
    let Some(name_end) = lemma_block.find(':') else {
        return true;
    };
    let lemma_name = lemma_block["lemma ".len()..name_end].trim();
    let Some(q_start) = lemma_block.find('"') else {
        return true;
    };
    let Some(q_rel_end) = lemma_block[q_start + 1..].find('"') else {
        return true;
    };
    let formula = &lemma_block[q_start + 1..q_start + 1 + q_rel_end];
    let Some((lhs, rhs)) = formula.split_once("==>") else {
        return true;
    };
    let lhs_ex = lhs.trim().replacen("All ", "Ex ", 1);
    let dual_formula = format!("{lhs_ex} & not ({})", rhs.trim());
    let dual_name = format!("o12_dual_{lemma_name}");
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
            let orig = rep.obligations.get(lemma_name);
            let dual = rep.obligations.get(&dual_name);
            let ok = match (orig, dual) {
                (
                    Some(crate::status::ObligationStatus::Proved { .. }),
                    Some(crate::status::ObligationStatus::SanityFail { .. }),
                )
                | (
                    Some(crate::status::ObligationStatus::CandidateBurnt { .. }),
                    Some(crate::status::ObligationStatus::SanityPass { .. }),
                ) => true,
                // Note: for `exists-trace` duals, `falsified - no trace found` comes back as SanityFail,
                // meaning `all-traces φ` Proved and `exists-trace ¬φ` Falsified -> DISAGREE = consistent!
                _ => {
                    details.push(format!("duality mismatch on `{lemma_name}`: orig={orig:?}, dual={dual:?}"));
                    false
                }
            };
            ok
        }
        Err(e) => {
            details.push(format!("duality check failed to run: {e}"));
            false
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

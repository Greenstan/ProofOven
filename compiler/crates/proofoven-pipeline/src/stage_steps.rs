//! Composable pure Stage 1b, Stage 2, and Stage 3 pipeline steps.
//!
//! Shared by `oven bake`, `oven verify-artifact`, and `proofoven-wasm` so all
//! entry points execute identical infoflow, legacy primitive, ZK/AC4, claim
//! gating, proving, and coverage logic.

use crate::claim_extract::extract_security_claims;
use crate::claim_gate::gate_analysis_against_claims;
use crate::claim_types::ClaimSet;
use crate::coverage::collect_uncovered_security_target_diags;
use crate::legacy_witnesses::inject_legacy_primitive_protocol_witnesses;
use crate::stage_runner::{classify_theorem_provenance, PurePipelineConfig};
use crate::zk_checks::{infoflow_report_to_diags, run_zk_bake_checks};
use proofoven_cryptanalysis::{
    run_l1_falsifier_with_options, AnalysisReport, AttackWitness, EpistemicHorizonReceipt,
};
use proofoven_ir::audit_types::{StageAudit, StageRunStatus};
use proofoven_ir::{ClaimAuditRecord, DiagnosticEnvelope, OvenVerdict, Severity, TypedIr};
use proofoven_prover::{check_infoflow, prove_ir, InfoFlowReport, ProverConfig, ProverReport};
use proofoven_syntax::{Level, SourceFile};
use std::collections::BTreeSet;

/// Stage 1b: information-flow pre-pass.
pub fn run_pure_stage1b_infoflow(
    ast: &SourceFile,
    ir: &TypedIr,
    cfg: &PurePipelineConfig,
    stage_audits: &mut Vec<StageAudit>,
) -> (Option<InfoFlowReport>, Vec<DiagnosticEnvelope>) {
    if cfg.run_infoflow {
        let report = check_infoflow(ast, ir);
        let diags = infoflow_report_to_diags(&report);
        stage_audits.push(StageAudit {
            stage: "stage1b_infoflow".to_string(),
            status: StageRunStatus::Ran,
            digest: Some(ir.blake3_digest.clone()),
            elapsed_ms: None,
        });
        (Some(report), diags)
    } else {
        stage_audits.push(StageAudit {
            stage: "stage1b_infoflow".to_string(),
            status: StageRunStatus::Skipped {
                reason: "run_infoflow=false".to_string(),
            },
            digest: None,
            elapsed_ms: None,
        });
        (None, Vec::new())
    }
}

/// Stage 2 core: L1 falsifier (or caller-supplied budgeted L1 report) + legacy
/// primitive/protocol witnesses + optional AC4/ZK circuit checks.
pub fn run_pure_stage2_core(
    ast: &SourceFile,
    ir: &TypedIr,
    precomputed_l1: Option<AnalysisReport>,
    cfg: &PurePipelineConfig,
    stage_audits: &mut Vec<StageAudit>,
) -> AnalysisReport {
    let mut analysis = if let Some(existing) = precomputed_l1 {
        existing
    } else if cfg.run_falsifier {
        run_l1_falsifier_with_options(ir, cfg.attack_opts)
    } else {
        AnalysisReport {
            verdict: OvenVerdict::NoClaims,
            witnesses: Vec::new(),
            diagnostics: Vec::new(),
            horizon: EpistemicHorizonReceipt {
                verdict_label: "L1 FALSIFIER SKIPPED".to_string(),
                searched_attacks: Vec::new(),
                horizon_bounds: "skipped".to_string(),
                unmodeled_classes: Vec::new(),
            },
        }
    };

    inject_legacy_primitive_protocol_witnesses(ast, ir, &mut analysis, cfg.strict);

    if cfg.run_zk_checks {
        let _zk_reports = run_zk_bake_checks(ast, ir, cfg.attack_opts, &mut analysis);
        let status = if !cfg.run_falsifier && stage_audits_missing_l1_note(&analysis) {
            StageRunStatus::Skipped {
                reason: "run_falsifier=false (legacy+zk still ran)".to_string(),
            }
        } else {
            StageRunStatus::Ran
        };
        stage_audits.push(StageAudit {
            stage: "stage2_falsify_and_zk".to_string(),
            status,
            digest: Some(ir.blake3_digest.clone()),
            elapsed_ms: None,
        });
    } else {
        stage_audits.push(StageAudit {
            stage: "stage2_falsify_and_zk".to_string(),
            status: StageRunStatus::Skipped {
                reason: "run_zk_checks=false".to_string(),
            },
            digest: None,
            elapsed_ms: None,
        });
    }

    analysis
}

fn stage_audits_missing_l1_note(analysis: &AnalysisReport) -> bool {
    analysis.horizon.verdict_label == "L1 FALSIFIER SKIPPED"
}

/// Stage 2 claim gate: extracts security claims, stashes unclaimed witnesses
/// (without discarding error diagnostics), or gates `analysis` against declared claims.
pub fn run_pure_stage2_gate(
    ast: &SourceFile,
    ir: &TypedIr,
    source_label: &str,
    analysis: &mut AnalysisReport,
) -> (ClaimSet, Vec<AttackWitness>) {
    let claims = extract_security_claims(ast, ir);
    if claims.claims.is_empty() {
        let unclaimed = std::mem::take(&mut analysis.witnesses);
        if !analysis
            .diagnostics
            .iter()
            .any(|d| d.severity == Severity::Error)
        {
            analysis.verdict = OvenVerdict::NoClaims;
        }
        (claims, unclaimed)
    } else {
        gate_analysis_against_claims(&claims, source_label, analysis);
        (claims, Vec::new())
    }
}

/// Stage 3: prover & uncovered-security-declaration coverage check.
#[allow(clippy::too_many_arguments)]
pub fn run_pure_stage3_prove_and_coverage(
    ast: &SourceFile,
    ir: &TypedIr,
    static_diags: &[DiagnosticEnvelope],
    externally_covered_theorems: &BTreeSet<usize>,
    externally_covered_protocols: &BTreeSet<&str>,
    externally_proved_protocols: &BTreeSet<&str>,
    cfg: &PurePipelineConfig,
    stage_audits: &mut Vec<StageAudit>,
) -> (
    Option<ProverReport>,
    Vec<DiagnosticEnvelope>,
    bool,
    Vec<ClaimAuditRecord>,
) {
    if !cfg.run_prover {
        stage_audits.push(StageAudit {
            stage: "stage3_prove_and_coverage".to_string(),
            status: StageRunStatus::Skipped {
                reason: "run_prover=false".to_string(),
            },
            digest: None,
            elapsed_ms: None,
        });
        return (None, Vec::new(), false, Vec::new());
    }

    let has_stage1_raw_error = static_diags
        .iter()
        .any(|d| d.severity == Severity::Error && d.verdict_impact == OvenVerdict::Raw);
    if has_stage1_raw_error {
        stage_audits.push(StageAudit {
            stage: "stage3_prove_and_coverage".to_string(),
            status: StageRunStatus::Skipped {
                reason: "skipped due to Stage 1 errors".to_string(),
            },
            digest: None,
            elapsed_ms: None,
        });
        return (None, Vec::new(), false, Vec::new());
    }

    let prover_cfg = match cfg.prover_config_override.as_ref() {
        Some(override_cfg) => override_cfg.clone(),
        None => ProverConfig {
            cli_strict: cfg.strict,
            strict_l3: cfg.strict_l3_auto && ir.level == Level::L3,
            ..ProverConfig::default()
        },
    };
    let report = prove_ir(ir, &prover_cfg);
    let (uncovered, any_underbaked) = collect_uncovered_security_target_diags(
        ast,
        ir,
        &report,
        externally_covered_theorems,
        externally_covered_protocols,
        externally_proved_protocols,
    );
    let records = report
        .theorems
        .iter()
        .map(|t| ClaimAuditRecord {
            target: t.theorem_name.clone(),
            claim: t.claimed_bound.clone(),
            verdict: t.verdict,
            provenance: classify_theorem_provenance(&t.theorem_name, t.verdict, None, None),
        })
        .collect();
    stage_audits.push(StageAudit {
        stage: "stage3_prove_and_coverage".to_string(),
        status: StageRunStatus::Ran,
        digest: Some(ir.blake3_digest.clone()),
        elapsed_ms: None,
    });
    (Some(report), uncovered, any_underbaked, records)
}

//! Unified pure Stage 1–3 verification pipeline runner (WASM-compatible).

use crate::claim_extract::extract_security_claims;
use crate::claim_gate::gate_analysis_against_claims;
use crate::claim_types::ClaimSet;
use crate::claim_validate::validate_claim_notion_resolution;
use crate::coverage::collect_uncovered_security_target_diags;
use crate::diags::{dedup_diagnostics, lower_and_check_with_level};
use crate::legacy_witnesses::inject_legacy_primitive_protocol_witnesses;
use crate::zk_checks::{infoflow_report_to_diags, run_zk_bake_checks};
use proofoven_cryptanalysis::plugin_registry::DetectorRegistry;
use proofoven_cryptanalysis::{run_l1_falsifier_with_options, AnalysisReport, AttackOptions};
use proofoven_ir::audit_types::{StageAudit, StageRunStatus};
use proofoven_ir::{
    ClaimAuditRecord, ClaimProvenance, CompileResult, DiagnosticEnvelope, OvenVerdict, Severity,
};
use proofoven_prover::{check_infoflow, prove_ir, InfoFlowReport, ProverConfig, ProverReport};
use proofoven_syntax::{Level, SourceFile};
use std::collections::BTreeSet;

/// Configuration for the pure, filesystem-free verification pipeline.
///
/// Defaults are strictly fail-closed (`strict: true`, `run_zk_checks: true`,
/// `run_infoflow: true`).
#[derive(Debug, Clone)]
pub struct PurePipelineConfig {
    pub level_override: Option<Level>,
    pub strict: bool,
    pub run_zk_checks: bool,
    pub run_infoflow: bool,
    pub attack_opts: AttackOptions,
}

impl Default for PurePipelineConfig {
    fn default() -> Self {
        Self {
            level_override: None,
            strict: true,
            run_zk_checks: true,
            run_infoflow: true,
            attack_opts: AttackOptions::default(),
        }
    }
}

/// Aggregated output of [`run_pure_verification_pipeline`].
#[derive(Debug, Clone)]
pub struct PurePipelineOutput {
    pub source_blake3: String,
    pub ast: SourceFile,
    pub compiled: CompileResult,
    pub static_diags: Vec<DiagnosticEnvelope>,
    pub infoflow_report: Option<InfoFlowReport>,
    pub infoflow_diags: Vec<DiagnosticEnvelope>,
    pub analysis: AnalysisReport,
    pub claims: ClaimSet,
    pub prover_report: Option<ProverReport>,
    pub uncovered_diags: Vec<DiagnosticEnvelope>,
    pub uncovered_underbaked: bool,
    pub stage_audits: Vec<StageAudit>,
    pub claim_records: Vec<ClaimAuditRecord>,
}

/// Classify the evidentiary provenance of a theorem verdict.
pub fn classify_theorem_provenance(
    theorem_name: &str,
    verdict: OvenVerdict,
    v3_core_digest: Option<&str>,
    external_engine: Option<(&str, Option<&str>, Option<&str>)>,
) -> ClaimProvenance {
    if let Some(d) = v3_core_digest {
        ClaimProvenance::LeanKernelV3 {
            theorem_name: theorem_name.to_string(),
            core_digest: Some(d.to_string()),
        }
    } else if let Some((tool, ver, dig)) = external_engine {
        ClaimProvenance::ExternalEngine {
            tool: tool.to_string(),
            version: ver.map(str::to_string),
            model_digest: dig.map(str::to_string),
        }
    } else {
        ClaimProvenance::AssumedOrUnchecked {
            reason: format!(
                "verdict {verdict:?} without live Lean V3 or external engine certificate"
            ),
        }
    }
}

/// Execute Stage 1 (parse, lower, static/plugin/notion checks), Stage 1b
/// (information flow), Stage 2 (L1 falsifier, legacy primitive audit, AC4 ZK
/// checks, claim gating), and Stage 3 (prover & coverage) purely in memory.
pub fn run_pure_verification_pipeline(
    source: &str,
    cfg: &PurePipelineConfig,
) -> Result<PurePipelineOutput, String> {
    let source_blake3 = blake3::hash(source.as_bytes()).to_hex().to_string();
    let ast = proofoven_syntax::parse(source).map_err(|errs| {
        errs.iter()
            .map(|e| format!("{}: {}", e.code, e.message))
            .collect::<Vec<_>>()
            .join("; ")
    })?;

    let mut stage_audits = Vec::new();

    // Stage 1: lower -> plugins -> notion resolution -> dedup.
    let compiled = lower_and_check_with_level(ast.clone(), cfg.level_override);
    let mut static_diags = compiled.diagnostics.clone();
    static_diags.extend(DetectorRegistry::validate_oven_plugins(&ast));
    static_diags.extend(validate_claim_notion_resolution(&ast, &compiled.ir));
    static_diags = dedup_diagnostics(static_diags);
    stage_audits.push(StageAudit {
        stage: "stage1_parse_lower_check".to_string(),
        status: StageRunStatus::Ran,
        digest: Some(source_blake3.clone()),
        elapsed_ms: None,
    });

    // Stage 1b: information-flow pre-pass.
    let (infoflow_report, infoflow_diags) = if cfg.run_infoflow {
        let report = check_infoflow(&compiled.ir.ast, &compiled.ir);
        let diags = infoflow_report_to_diags(&report);
        stage_audits.push(StageAudit {
            stage: "stage1b_infoflow".to_string(),
            status: StageRunStatus::Ran,
            digest: Some(compiled.ir.blake3_digest.clone()),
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
    };

    // Stage 2: L1 falsifier + legacy witnesses + optional ZK checks + claim gating.
    let mut analysis = run_l1_falsifier_with_options(&compiled.ir, cfg.attack_opts);
    inject_legacy_primitive_protocol_witnesses(&ast, &compiled.ir, &mut analysis, cfg.strict);
    if cfg.run_zk_checks {
        let _zk_reports = run_zk_bake_checks(&ast, &compiled.ir, cfg.attack_opts, &mut analysis);
        stage_audits.push(StageAudit {
            stage: "stage2_falsify_and_zk".to_string(),
            status: StageRunStatus::Ran,
            digest: Some(compiled.ir.blake3_digest.clone()),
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

    let claims = extract_security_claims(&ast, &compiled.ir);
    if claims.claims.is_empty() {
        if analysis.witnesses.is_empty()
            && !analysis
                .diagnostics
                .iter()
                .any(|d| d.severity == Severity::Error)
        {
            analysis.verdict = OvenVerdict::NoClaims;
        }
    } else {
        gate_analysis_against_claims(&claims, "<memory>", &mut analysis);
    }

    // Stage 3: prover & coverage (skipped if Stage 1 produced any Raw error).
    let has_stage1_raw_error = static_diags
        .iter()
        .any(|d| d.severity == Severity::Error && d.verdict_impact == OvenVerdict::Raw);
    let (prover_report, uncovered_diags, uncovered_underbaked, claim_records) =
        if !has_stage1_raw_error {
            let prover_cfg = ProverConfig {
                cli_strict: cfg.strict,
                ..ProverConfig::default()
            };
            let report = prove_ir(&compiled.ir, &prover_cfg);
            let empty_idx = BTreeSet::new();
            let empty_protos = BTreeSet::new();
            let (uncovered, any_underbaked) = collect_uncovered_security_target_diags(
                &ast,
                &compiled.ir,
                &report,
                &empty_idx,
                &empty_protos,
                &empty_protos,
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
                digest: Some(compiled.ir.blake3_digest.clone()),
                elapsed_ms: None,
            });
            (Some(report), uncovered, any_underbaked, records)
        } else {
            stage_audits.push(StageAudit {
                stage: "stage3_prove_and_coverage".to_string(),
                status: StageRunStatus::Skipped {
                    reason: "skipped due to Stage 1 errors".to_string(),
                },
                digest: None,
                elapsed_ms: None,
            });
            (None, Vec::new(), false, Vec::new())
        };

    Ok(PurePipelineOutput {
        source_blake3,
        ast,
        compiled,
        static_diags,
        infoflow_report,
        infoflow_diags,
        analysis,
        claims,
        prover_report,
        uncovered_diags,
        uncovered_underbaked,
        stage_audits,
        claim_records,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn deterministic_cfg() -> PurePipelineConfig {
        PurePipelineConfig {
            attack_opts: AttackOptions::with_seed(0x5049_5045_4C49_4E45),
            ..PurePipelineConfig::default()
        }
    }

    #[test]
    fn clean_minimal_l3_spec_records_all_stages_ran() -> Result<(), String> {
        let src = "level L3\n\nfn add_one(x: Int) -> Int:\n  return x + 1\n";
        let out = run_pure_verification_pipeline(src, &deterministic_cfg())?;
        assert_eq!(out.source_blake3.len(), 64);
        assert!(out.source_blake3.chars().all(|c| c.is_ascii_hexdigit()));
        assert_eq!(out.stage_audits.len(), 4);
        for audit in &out.stage_audits {
            assert_eq!(audit.status, StageRunStatus::Ran, "stage {}", audit.stage);
        }
        assert!(out.infoflow_diags.is_empty());
        assert!(out.uncovered_diags.is_empty());
        assert!(!out.uncovered_underbaked);
        Ok(())
    }

    #[test]
    fn secret_leak_protocol_flagged_by_infoflow() -> Result<(), String> {
        let src = r#"
level L1
protocol LeakDemo():
  parties: Alice, Bob
  round 1:
    Alice:
      sk <-$ uniform(Bits(128))
    Alice -> Bob: sk
"#;
        let out = run_pure_verification_pipeline(src, &deterministic_cfg())?;
        assert!(
            out.infoflow_diags
                .iter()
                .any(|d| d.code == "E_INFOFLOW_SECRET_LEAK"),
            "expected E_INFOFLOW_SECRET_LEAK, got {:?}",
            out.infoflow_diags
        );
        Ok(())
    }

    #[test]
    fn under_constrained_zk_tx_flagged() -> Result<(), String> {
        let src = r#"
level L2
zk_tx UnderConstrained(pub_y: Field)
  private: (w1: Field, w2: Field)
  require:
    pub_y == w1 + w2
"#;
        let out = run_pure_verification_pipeline(src, &deterministic_cfg())?;
        assert!(
            out.analysis
                .diagnostics
                .iter()
                .any(|d| d.code == "E_ZK_UNCONSTRAINED_WITNESS"),
            "expected E_ZK_UNCONSTRAINED_WITNESS, got {:?}",
            out.analysis.diagnostics
        );
        Ok(())
    }

    #[test]
    fn protocol_with_security_header_and_no_theorem_is_uncovered() -> Result<(), String> {
        let src = r#"
level L1
protocol UnprovedProto()
  threat semi-honest (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      m = 1
    Alice -> Bob: m
"#;
        let out = run_pure_verification_pipeline(src, &deterministic_cfg())?;
        assert!(out.uncovered_underbaked);
        assert!(
            out.uncovered_diags
                .iter()
                .any(|d| d.code == "E_PROVER_EMPTY_PROOF"),
            "expected E_PROVER_EMPTY_PROOF, got {:?}",
            out.uncovered_diags
        );
        Ok(())
    }

    #[test]
    fn classify_theorem_provenance_covers_all_three_branches() {
        let v3 = classify_theorem_provenance(
            "thm_v3",
            OvenVerdict::Baked,
            Some("deadbeef"),
            Some(("proverif", Some("2.05"), Some("abcd"))),
        );
        assert_eq!(
            v3,
            ClaimProvenance::LeanKernelV3 {
                theorem_name: "thm_v3".to_string(),
                core_digest: Some("deadbeef".to_string()),
            }
        );

        let ext = classify_theorem_provenance(
            "thm_ext",
            OvenVerdict::Proofed,
            None,
            Some(("cryptoverif", Some("2.08"), Some("cafe"))),
        );
        assert_eq!(
            ext,
            ClaimProvenance::ExternalEngine {
                tool: "cryptoverif".to_string(),
                version: Some("2.08".to_string()),
                model_digest: Some("cafe".to_string()),
            }
        );

        let unchk = classify_theorem_provenance("thm_u", OvenVerdict::Underbaked, None, None);
        assert!(unchk.is_unchecked());
        assert_eq!(unchk.label(), "assumed-or-unchecked");
    }

    #[test]
    fn disabled_infoflow_and_zk_emit_skipped_stage_audits() -> Result<(), String> {
        let src = "level L3\n\nfn id(x: Int) -> Int:\n  return x\n";
        let cfg = PurePipelineConfig {
            run_infoflow: false,
            run_zk_checks: false,
            ..deterministic_cfg()
        };
        let out = run_pure_verification_pipeline(src, &cfg)?;
        let infoflow_audit = out
            .stage_audits
            .iter()
            .find(|a| a.stage == "stage1b_infoflow");
        let zk_audit = out
            .stage_audits
            .iter()
            .find(|a| a.stage == "stage2_falsify_and_zk");
        assert!(matches!(
            infoflow_audit.map(|a| &a.status),
            Some(StageRunStatus::Skipped { .. })
        ));
        assert!(matches!(
            zk_audit.map(|a| &a.status),
            Some(StageRunStatus::Skipped { .. })
        ));
        assert!(out.infoflow_report.is_none());
        Ok(())
    }
}

use super::badge::{ArtifactFileReport, VerifyArtifactOptions};
use super::stage4::{has_inline_tests, run_artifact_stage4, run_inline_tests, ArtifactCertMode};
use crate::common::level_name;
use proofoven_cryptanalysis::AttackOptions;
use proofoven_ir::audit_types::{StageAudit, StageRunStatus};
use proofoven_ir::{OvenVerdict, Severity};
use proofoven_pipeline::{
    classify_theorem_provenance, run_pure_verification_pipeline_on_ast, PurePipelineConfig,
};
use proofoven_syntax::Level;
use std::collections::BTreeSet;
use std::path::Path;

pub(super) fn level_rank(level: Level) -> u8 {
    match level {
        Level::L0 => 0,
        Level::L1 => 1,
        Level::L2 => 2,
        Level::L3 => 3,
    }
}

fn verdict_rank(v: OvenVerdict) -> u8 {
    match v {
        OvenVerdict::Baked => 0,
        OvenVerdict::Proofed => 1,
        OvenVerdict::NoClaims => 2,
        OvenVerdict::ParBaked => 3,
        OvenVerdict::Underbaked => 4,
        OvenVerdict::BurntWeak => 5,
        OvenVerdict::Burnt => 6,
        OvenVerdict::Raw => 7,
    }
}

pub(super) fn worst_verdict(a: OvenVerdict, b: OvenVerdict) -> OvenVerdict {
    if verdict_rank(b) > verdict_rank(a) {
        b
    } else {
        a
    }
}

fn make_parse_error_report(
    rel_posix: &str,
    file_hash: String,
    error_count: usize,
    details: Vec<String>,
) -> (Level, ArtifactFileReport) {
    (
        Level::L0,
        ArtifactFileReport {
            path: rel_posix.to_string(),
            blake3: file_hash.clone(),
            level: "L0".to_string(),
            verdict: OvenVerdict::Raw,
            theorems: 0,
            open_admits: 0,
            errors: error_count,
            attack_witnesses: 0,
            tests_total: 0,
            tests_passed: 0,
            tests_failed: 0,
            cert_backend: "None".to_string(),
            v3_semantic_certified: false,
            certificates_verified: 0,
            certificates_failed: 0,
            cert_blake3: None,
            emitted_cert_path: None,
            details,
            stage_audits: vec![StageAudit {
                stage: "stage1_parse_lower_check".to_string(),
                status: StageRunStatus::Ran,
                digest: Some(file_hash),
                elapsed_ms: None,
            }],
            claim_provenance: Vec::new(),
            toolchain_audit: None,
        },
    )
}

pub(super) fn verify_single_oven_file(
    path: &Path,
    rel_posix: &str,
    source: &str,
    cert_mode: ArtifactCertMode,
    min_level: Option<Level>,
    opts: &VerifyArtifactOptions<'_>,
) -> Result<(Level, ArtifactFileReport), (String, String)> {
    let file_hash = blake3::hash(source.as_bytes()).to_hex().to_string();
    let mut details = Vec::new();

    let ast = match proofoven_syntax::parse(source) {
        Ok(a) => a,
        Err(errs) => {
            for e in errs.iter().take(3) {
                details.push(format!("parse error [{}]: {}", e.code, e.message));
            }
            return Ok(make_parse_error_report(rel_posix, file_hash, errs.len(), details));
        }
    };

    // Stages 1, 1b, 2, and 3 routed through the unified pure verification pipeline (D-4 #8).
    let pipeline_cfg = PurePipelineConfig {
        run_adequacy: true,
        strict: opts.strict,
        level_override: min_level,
        run_zk_checks: true,
        run_infoflow: true,
        run_falsifier: true,
        run_prover: true,
        strict_l3_auto: true,
        prover_config_override: None,
        attack_opts: AttackOptions::default(),
    };
    let out =
        run_pure_verification_pipeline_on_ast(ast, file_hash, rel_posix, &pipeline_cfg);
    let ir = &out.compiled.ir;

    let static_errors: Vec<_> = out
        .static_diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    for d in static_errors.iter().take(3) {
        details.push(format!("[{}] {}", d.code, d.message));
    }

    let has_no_claims = out.claims.claims.is_empty();
    if has_no_claims {
        for w in &out.unclaimed_witnesses {
            details.push(format!(
                "unclaimed cryptanalysis witness (non-burning, run `oven attack`): {} ({})",
                w.attack_id, w.target_name
            ));
        }
    } else {
        for w in out.analysis.witnesses.iter().take(8) {
            if w.reexecuted_verified || w.diagnostic.verdict_impact == OvenVerdict::Burnt {
                details.push(format!("attack witness: {} ({})", w.attack_id, w.summary));
            } else {
                details.push(format!(
                    "suspected static finding (non-burning, not re-executed): {} ({})",
                    w.attack_id, w.summary
                ));
            }
        }
    }

    // Inline `test` and `property` execution (only when present in AST)
    let (tests_total, tests_passed, tests_failed) =
        if static_errors.is_empty() && has_inline_tests(&out.ast.items) {
            run_inline_tests(path, &out.ast, opts.seed, &mut details)?
        } else {
            (0, 0, 0)
        };

    // Stage 1b/2b information-flow details (exact formatting preserved from `artifact.rs`).
    let infoflow_errors: Vec<_> = out
        .infoflow_report
        .as_ref()
        .map(|r| {
            r.findings
                .iter()
                .filter(|f| f.code == "E_INFOFLOW_SECRET_LEAK")
                .collect()
        })
        .unwrap_or_default();
    let infoflow_diags_err_count = out
        .infoflow_diags
        .iter()
        .filter(|d| d.severity == Severity::Error && d.code == "E_INFOFLOW_SECRET_LEAK")
        .count();
    for f in &infoflow_errors {
        details.push(format!(
            "[E_INFOFLOW_SECRET_LEAK] protocol `{}` leaks secret `{}` to `{}`",
            f.protocol, f.variable, f.sink
        ));
    }
    let infoflow_error_count = infoflow_errors.len().max(infoflow_diags_err_count);

    // Stage 3 prover & uncovered-security-declaration details.
    let theorem_count = out
        .prover_report
        .as_ref()
        .map(|r| r.theorems.len())
        .unwrap_or(0);
    let prover_admits: usize = out
        .prover_report
        .as_ref()
        .map(|r| r.theorems.iter().map(|t| t.admit_count).sum())
        .unwrap_or(0);
    let open_admits: usize = ir
        .theorem_items
        .iter()
        .map(|t| t.admit_count)
        .sum::<usize>()
        .max(prover_admits);
    if open_admits > 0 {
        details.push(format!("{open_admits} open admit_hop(s) remaining"));
    }
    let prover_error_count = if let Some(ref prover_report) = out.prover_report {
        let errs: Vec<_> = prover_report
            .diagnostics
            .iter()
            .filter(|d| d.severity == Severity::Error)
            .collect();
        for d in errs.iter().take(3) {
            details.push(format!("[{}] {}", d.code, d.message));
        }
        errs.len()
    } else {
        0
    };
    for d in &out.uncovered_diags {
        details.push(format!("[{}] {}", d.code, d.message));
    }

    // Phase 11 Step 7 (Wave 7): L3 scheme correctness gate (same fail-closed rule as `oven bake`).
    let l3_correct = if ir.level == Level::L3 {
        let want_lean = !opts.no_lean && !matches!(cert_mode, ArtifactCertMode::RustOnly);
        let lean_root = if want_lean {
            crate::common::find_lean_root(opts.lean_root)
        } else {
            None
        };
        crate::scheme_correct::check_l3_scheme_correctness(ir, want_lean, lean_root.as_deref())
    } else {
        crate::scheme_correct::L3SchemeCorrectness::default()
    };

    let mut verdict = if has_no_claims {
        OvenVerdict::NoClaims
    } else {
        OvenVerdict::Baked
    };
    for d in &l3_correct.diagnostics {
        details.push(format!("[{}] {}", d.code, d.message));
        if d.severity == Severity::Error {
            verdict = worst_verdict(verdict, d.verdict_impact);
        }
    }
    if !static_errors.is_empty() {
        let diag_worst = static_errors
            .iter()
            .map(|d| d.verdict_impact)
            .max()
            .unwrap_or(OvenVerdict::Burnt);
        verdict = worst_verdict(verdict, diag_worst);
    }
    if !has_no_claims {
        if matches!(
            out.analysis.verdict,
            OvenVerdict::Burnt | OvenVerdict::BurntWeak | OvenVerdict::Underbaked | OvenVerdict::Raw
        ) || out
            .analysis
            .witnesses
            .iter()
            .any(|w| w.diagnostic.verdict_impact == OvenVerdict::Burnt)
        {
            verdict = worst_verdict(verdict, out.analysis.verdict);
            if out
                .analysis
                .witnesses
                .iter()
                .any(|w| w.reexecuted_verified && w.diagnostic.verdict_impact == OvenVerdict::Burnt)
            {
                verdict = worst_verdict(verdict, OvenVerdict::Burnt);
            }
        }
    } else {
        // Match `oven bake` Case A: only claim-gated unclaimed witness error diagnostics
        // are demoted to non-burning notices; unconditional primitive/protocol/ZK/policy
        // errors stay active and fold into `verdict`.
        let demotable: Vec<_> = out
            .unclaimed_witnesses
            .iter()
            .filter(|w| {
                !proofoven_pipeline::is_protocol_reduction_or_legacy_witness(w)
                    && !matches!(
                        w.diagnostic.code.as_str(),
                        "E_BROKEN_PRIMITIVE" | "E_LEGACY_PRIMITIVE_WEAK"
                    )
                    && !w
                        .diagnostic
                        .code
                        .strip_prefix("E_")
                        .is_some_and(|rest| rest.starts_with("ZK_") || rest.starts_with("POLICY_"))
            })
            .cloned()
            .collect();
        let mut stage2_diags = out.analysis.diagnostics.clone();
        proofoven_pipeline::strip_witness_error_diags(&mut stage2_diags, &demotable);
        verdict = proofoven_pipeline::fold_error_verdict(verdict, &stage2_diags);
    }
    if let Some(ref prover_report) = out.prover_report {
        verdict = worst_verdict(verdict, prover_report.verdict);
    }
    if infoflow_error_count > 0 || out.uncovered_underbaked {
        verdict = worst_verdict(verdict, OvenVerdict::Underbaked);
    }
    if open_admits > 0 && verdict == OvenVerdict::Baked {
        verdict = OvenVerdict::ParBaked;
    }

    let mut total_errors = static_errors.len()
        + infoflow_error_count
        + out.uncovered_diags.len()
        + prover_error_count
        + l3_correct
            .diagnostics
            .iter()
            .filter(|d| d.severity == Severity::Error)
            .count();

    // Stage 4: Shared Kernel Certification (zero drift with `oven bake`)
    let mut cert_backend = "None".to_string();
    let mut v3_semantic_certified = false;
    let mut certificates_verified = 0usize;
    let mut certificates_failed = 0usize;
    let mut cert_blake3: Option<String> = None;
    let mut emitted_cert_path: Option<String> = None;
    let mut v3_lean_verified_indices: BTreeSet<usize> = BTreeSet::new();
    let mut v3_core_digests: Vec<Option<String>> = vec![None; theorem_count];
    let mut stage4_ran = false;

    let stage12_clean = static_errors.is_empty()
        && !matches!(
            verdict,
            OvenVerdict::Raw | OvenVerdict::Underbaked | OvenVerdict::Burnt | OvenVerdict::BurntWeak
        );

    if let Some(ref prover_report) = out.prover_report
        && !prover_report.theorems.is_empty()
        && stage12_clean
    {
        stage4_ran = true;
        let s4 = run_artifact_stage4(ir, prover_report, path, rel_posix, cert_mode, opts)?;
        cert_backend = s4.cert_backend;
        v3_semantic_certified = s4.v3_semantic_certified;
        certificates_verified = s4.certificates_verified;
        certificates_failed = s4.certificates_failed;
        cert_blake3 = s4.cert_blake3;
        emitted_cert_path = s4.emitted_cert_path;
        v3_lean_verified_indices = s4.v3_lean_verified_indices;
        v3_core_digests = s4.v3_core_digests;
        for d in &s4.diagnostics {
            total_errors += 1;
            details.push(format!("[{}] {}", d.code, d.message));
        }
        if let Some(impact) = s4.verdict_impact {
            verdict = worst_verdict(verdict, impact);
        }
        if certificates_failed > 0 && !matches!(verdict, OvenVerdict::Burnt | OvenVerdict::Underbaked)
        {
            verdict = worst_verdict(verdict, OvenVerdict::Underbaked);
        }
    } else if theorem_count > 0 {
        cert_backend = "Uncertified".to_string();
    }

    if tests_failed > 0
        && !matches!(
            verdict,
            OvenVerdict::Burnt | OvenVerdict::BurntWeak | OvenVerdict::Underbaked
        )
    {
        verdict = OvenVerdict::Raw;
    }

    // Spec 15 F1: `Baked` is strictly reserved for V3 semantic certificates.
    if verdict == OvenVerdict::Baked && !v3_semantic_certified {
        verdict = OvenVerdict::Proofed;
        details.push(
            "structurally checked; Baked verdict is reserved for V3 semantic certificates (Spec 15 F1)"
                .to_string(),
        );
    }

    let mut stage_audits = out.stage_audits;
    stage_audits.push(if stage4_ran {
        StageAudit {
            stage: "stage4_certify".to_string(),
            status: StageRunStatus::Ran,
            digest: cert_blake3.clone(),
            elapsed_ms: None,
        }
    } else {
        StageAudit {
            stage: "stage4_certify".to_string(),
            status: StageRunStatus::Skipped {
                reason: if theorem_count == 0 {
                    "no theorems to certify".to_string()
                } else {
                    "skipped due to earlier errors".to_string()
                },
            },
            digest: None,
            elapsed_ms: None,
        }
    });
    let mut claim_provenance = out.claim_records;
    for (thm_idx, rec) in claim_provenance.iter_mut().enumerate() {
        if v3_lean_verified_indices.contains(&thm_idx)
            && let Some(d) = v3_core_digests.get(thm_idx).and_then(|d| d.as_deref())
        {
            rec.provenance = classify_theorem_provenance(&rec.target, rec.verdict, Some(d), None);
        }
    }

    Ok((
        ir.level,
        ArtifactFileReport {
            path: rel_posix.to_string(),
            blake3: out.source_blake3,
            level: level_name(ir.level).to_string(),
            verdict,
            theorems: theorem_count,
            open_admits,
            errors: total_errors,
            attack_witnesses: out
                .analysis
                .witnesses
                .iter()
                .filter(|w| {
                    w.reexecuted_verified || w.diagnostic.verdict_impact == OvenVerdict::Burnt
                })
                .count(),
            tests_total,
            tests_passed,
            tests_failed,
            cert_backend,
            v3_semantic_certified,
            certificates_verified,
            certificates_failed,
            cert_blake3,
            emitted_cert_path,
            details,
            stage_audits,
            claim_provenance,
            toolchain_audit: None,
        },
    ))
}

use crate::common::{LoadedFile, emit_io_error, level_name};
use crate::render::RenderConfig;
use proofoven_cryptanalysis::AnalysisReport;
use proofoven_cryptanalysis::symbolic_msr::MsrVerdict;
use proofoven_engines::{EngineSelection, EngineVerdictKind};
use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict, Severity};
use proofoven_ir::audit_types::StageAudit;
use proofoven_lean_bridge::{V3AnyCert, theorem_targets_v3};
use proofoven_pipeline::{
    PurePipelineConfig,
    attack_inconclusive_in_scope,
    collect_uncovered_security_target_diags,
    combine_verdict,
    dedup_diagnostics,
    fold_error_verdict,
    is_strict_blocking_security_warning,
    run_pure_stage3_prove_and_coverage,
};
use proofoven_prover::{HopStatus, InfoFlowReport, ProverConfig, ProverReport};
use proofoven_syntax::{Level, Span};
use std::collections::BTreeSet;
use super::certify_types::{
    Stage4CertOptions,
    Stage4CertOutcome,
    apply_l3_cert_conditional_estimates,
};
use super::certify_v1::certify_prover_report;
use super::options::BakeOptions;
use super::symbolic::{
    SymbolicEnginePassOutput,
    infoflow_diag_protocol,
    qualify_sim_cert_protocol,
    sim_cert_covers_protocol,
    symbolic_result_has_security_header,
    symbolic_result_matches_proto,
};

pub(super) struct BakeStage34Result {
    pub(super) prover_report: ProverReport,
    pub(super) final_verdict: OvenVerdict,
    pub(super) all_diags: Vec<DiagnosticEnvelope>,
    pub(super) open_admits: usize,
    pub(super) stage4: Stage4CertOutcome,
    pub(super) emitted_lean_path: Option<String>,
    pub(super) emitted_cert_path: Option<String>,
    pub(super) complexities: Vec<proofoven_prover::ComplexityEstimate>,
}

#[allow(clippy::too_many_arguments)]
pub(super) fn run_bake_stage3_and_4(
    loaded: &LoadedFile,
    opts: &BakeOptions<'_>,
    eff_level: Level,
    stem: &str,
    pure_cfg: &PurePipelineConfig,
    stage_audits: &mut Vec<StageAudit>,
    infoflow_report: &InfoFlowReport,
    infoflow_diags: &[DiagnosticEnvelope],
    roundtrip_diags: &[DiagnosticEnvelope],
    analysis: &AnalysisReport,
    claims: &proofoven_pipeline::ClaimSet,
    l3_correct: &crate::scheme_correct::L3CorrectnessStore,
    symbolic_pass: &Option<SymbolicEnginePassOutput>,
    sym_sel: EngineSelection,
    sym_explicit: bool,
    cfg: &RenderConfig,
) -> Result<BakeStage34Result, i32> {
    let ir = &loaded.ir;
    // Stage 3: Game-Hop Prover & Bound Algebra
    // Spec 15 F6: enforce full L3 rules whenever effective level (file or `--level L3`) is L3.
    let prover_cfg = ProverConfig {
        target_bits: opts.target_bits,
        target_bits_explicit: opts.target_bits_explicit,
        metric: opts.metric,
        quantum: opts.quantum,
        strict_l3: eff_level == Level::L3,
        cli_strict: opts.strict,
    };
    let mut stage3_cfg = pure_cfg.clone();
    stage3_cfg.prover_config_override = Some(prover_cfg.clone());
    let (prover_report_opt, _pre_stage4_uncovered, _pre_stage4_underbaked, _pre_stage4_records) =
        run_pure_stage3_prove_and_coverage(
            &loaded.ast,
            ir,
            &loaded.diagnostics,
            &BTreeSet::new(),
            &BTreeSet::new(),
            &BTreeSet::new(),
            &stage3_cfg,
            stage_audits,
        );
    let mut prover_report =
        prover_report_opt.expect("run_prover is true and Stage 1 passed");
    let mut final_verdict = combine_verdict(
        if analysis.verdict == OvenVerdict::ParBaked {
            OvenVerdict::ParBaked
        } else {
            OvenVerdict::Baked
        },
        prover_report.verdict,
    );
    // RT-W14-04: Fold Stage 3 `Severity::Error` diagnostics into `final_verdict`.
    final_verdict = fold_error_verdict(final_verdict, &prover_report.diagnostics);
    let mut all_diags = loaded.diagnostics.clone();
    all_diags.extend(infoflow_diags.iter().cloned());
    all_diags.extend(roundtrip_diags.iter().cloned());
    all_diags.extend(analysis.diagnostics.clone());
    all_diags.extend(prover_report.diagnostics.clone());
    all_diags = dedup_diagnostics(all_diags);

    // S17-A-07 & Opus:RT-4-1: In-scope (or global) W_ATTACK_INCONCLUSIVE AND any symbolic
    // `Unknown` on an explicit engine run or protocol with security headers must never allow
    // `◌ PROOFED` / `PAR-BAKED` / `✓ BAKED` (`rc=0`), even when unrelated theorems exist.
    let has_in_scope_attack_inconclusive = analysis
        .diagnostics
        .iter()
        .any(|d| attack_inconclusive_in_scope(claims, d));
    let has_symbolic_unknown_in_file = symbolic_pass.as_ref().is_some_and(|sp| {
        sp.results.iter().enumerate().any(|(idx, r)| {
            r.verdict == EngineVerdictKind::Unknown
                && (sym_explicit
                    || symbolic_result_has_security_header(sp, idx, ir, &r.protocol_name)
                    || r.notes
                        .iter()
                        .any(|n| n.starts_with("symbolic lowering failed:")))
        })
    });
    let has_native_inconclusive = sym_sel == EngineSelection::Native
        && symbolic_pass.as_ref().is_some_and(|sp| {
            sp.native_reports.iter().any(|nr| {
                matches!(nr.overall_verdict, MsrVerdict::BudgetExhausted { .. })
                    || nr.property_results
                        .iter()
                        .any(|(_, v)| matches!(v, MsrVerdict::BudgetExhausted { .. }))
            })
        });
    if has_in_scope_attack_inconclusive
        || has_native_inconclusive
        || has_symbolic_unknown_in_file
    {
        final_verdict = combine_verdict(final_verdict, OvenVerdict::Underbaked);
    }

    // S17-A-06 / GW5 FAM-05 (Kimi:RT-1-25, Kimi:RT-1-41, Opus:RT-1-9): Whenever Stage 4 V3
    // semantic certification will NOT run (because `--no-certify`, `eff_level != L3`, or
    // `--cert-v2`), every theorem targeting V3 or carrying a `HopStatus::Inconclusive` hop
    // was NOT verified — downgrade theorem & overall verdict to `Underbaked` with
    // `E_PROVER_UNCHECKED_TACTIC`.
    let theorem_has_inconclusive_hop = |thm: &proofoven_prover::TheoremProofReport| -> bool {
        thm.hops.iter().any(|h| h.status == HopStatus::Inconclusive)
    };
    let theorem_defers_to_v3 = |thm: &proofoven_prover::TheoremProofReport| -> bool {
        theorem_targets_v3(thm) || theorem_has_inconclusive_hop(thm)
    };
    let v3_stage4_skipped = opts.no_certify || eff_level != Level::L3 || opts.cert_v2;
    if v3_stage4_skipped && prover_report.theorems.iter().any(theorem_defers_to_v3) {
        let skip_reason = if opts.no_certify {
            "skipped by `--no-certify`".to_string()
        } else if eff_level != Level::L3 {
            format!(
                "disabled below level L3 (current level {})",
                level_name(eff_level)
            )
        } else {
            "skipped by `--cert-v2`".to_string()
        };
        let skip_repair = if opts.no_certify {
            "Remove `--no-certify` (or pass `--certify-both`) so Stage 4 CoreV3 verifies the deferred hops."
        } else if eff_level != Level::L3 {
            "Raise the file to `level L3` (or pass `--level L3`) so Stage 4 CoreV3 verifies the deferred hops."
        } else {
            "Remove `--cert-v2` so Stage 4 CoreV3 verifies the deferred hops."
        };
        for thm in &mut prover_report.theorems {
            if theorem_defers_to_v3(thm) {
                if theorem_targets_v3(thm) {
                    for hop in &mut thm.hops {
                        if hop.status == HopStatus::Verified {
                            hop.status = HopStatus::Inconclusive;
                        }
                    }
                }
                thm.verdict = combine_verdict(thm.verdict, OvenVerdict::Underbaked);
                if let Some(ref mut est) = thm.complexity {
                    est.meets_target = false;
                }
                all_diags.push(
                    DiagnosticEnvelope::error(
                        "E_PROVER_UNCHECKED_TACTIC",
                        OvenVerdict::Underbaked,
                        Span::default(),
                        format!(
                            "Theorem `{}` defers hop verification to Stage 4 CoreV3, which was {skip_reason}; hops remain unverified.",
                            thm.theorem_name
                        ),
                    )
                    .with_cause(BurnCause::CapabilityGap)
                    .with_repair(skip_repair),
                );
            }
        }
        prover_report.verdict = combine_verdict(prover_report.verdict, OvenVerdict::Underbaked);
        final_verdict = combine_verdict(final_verdict, OvenVerdict::Underbaked);
    }

    // R5-VRD-04 / RT-H2: Under `--strict`, high-severity security warnings MUST escalate to
    // `Severity::Error` and prevent `✓ BAKED` / `◌ PROOFED` (exit non-zero).
    if opts.strict {
        for d in &mut all_diags {
            if is_strict_blocking_security_warning(d) && d.severity != Severity::Error {
                d.severity = Severity::Error;
                d.verdict_impact = combine_verdict(d.verdict_impact, OvenVerdict::Underbaked);
            }
        }
        if all_diags.iter().any(is_strict_blocking_security_warning) {
            final_verdict = combine_verdict(final_verdict, OvenVerdict::Underbaked);
        }
    }

    // Belt-and-suspenders: a file with zero claims and zero proved theorems can NEVER
    // receive `Baked` or `Proofed`.
    if claims.claims.is_empty()
        && prover_report.theorems.is_empty()
        && matches!(final_verdict, OvenVerdict::Baked | OvenVerdict::Proofed)
    {
        final_verdict = OvenVerdict::NoClaims;
    }

    let open_admits: usize = ir
        .theorem_items
        .iter()
        .map(|t| t.admit_count)
        .sum::<usize>()
        .max(prover_report.theorems.iter().map(|t| t.admit_count).sum());
    if open_admits > 0 && final_verdict == OvenVerdict::Baked {
        final_verdict = OvenVerdict::ParBaked;
    }

    // Stage 4: Live Lean 4 Kernel / Pure-Rust `proofoven-certcheck` Certification (V3 / V2 / V1)
    let stage4_opts = Stage4CertOptions {
        export_lean: opts.export_lean,
        emit_cert: opts.emit_cert,
        lean_root_override: None,
        certify_rust: opts.certify_rust,
        certify_lean: opts.certify_lean,
        certify_both: opts.certify_both,
        strict: opts.strict,
        no_lean: opts.no_lean,
        no_certify: opts.no_certify,
        cert_v2: opts.cert_v2,
    };
    let stage4 = match certify_prover_report(ir, &prover_report, eff_level, stem, &stage4_opts) {
        Ok(s4) => s4,
        Err((target, msg)) => {
            emit_io_error(&target, &msg, cfg);
            return Err(1);
        }
    };
    if !stage4.v3_failed_indices.is_empty() {
        for (thm_idx, thm) in prover_report.theorems.iter_mut().enumerate() {
            if stage4.v3_failed_indices.contains(&thm_idx) {
                thm.verdict = OvenVerdict::Underbaked;
            }
        }
        prover_report.verdict = combine_verdict(prover_report.verdict, OvenVerdict::Underbaked);
    }
    // GW5 FAM-05 (Kimi:RT-1-25 / Kimi:RT-1-41): Post-Stage-4 residual guard — even after
    // Stage 4 runs, any theorem retaining a `HopStatus::Inconclusive` hop without an accepted
    // Stage 4 CoreV3 certificate (e.g. `scheme_notion_claim == None` via a decoy `by reduce`
    // hop or V1 fallback) MUST downgrade to `Underbaked` with `E_PROVER_UNCHECKED_TACTIC`.
    // Keyed by theorem index so distinct modules defining homonymous theorems (`M.t` / `N.t`)
    // cannot cross-certify or mask each other's residual inconclusive hops.
    let v3_certified_indices: BTreeSet<usize> = stage4
        .v3_outcomes
        .iter()
        .filter(|o| {
            o.outcome.rust_accepted
                && o.outcome.certificate.is_some()
                && !stage4.v3_failed_indices.contains(&o.theorem_index)
        })
        .map(|o| o.theorem_index)
        .collect();
    for (thm_idx, thm) in prover_report.theorems.iter_mut().enumerate() {
        let has_inconc = theorem_has_inconclusive_hop(thm);
        if has_inconc && !v3_certified_indices.contains(&thm_idx) {
            let already_flagged_v3_skip = v3_stage4_skipped && theorem_defers_to_v3(thm);
            let already_v3_failed = stage4.v3_failed_indices.contains(&thm_idx);
            thm.verdict = combine_verdict(thm.verdict, OvenVerdict::Underbaked);
            if let Some(ref mut est) = thm.complexity {
                est.meets_target = false;
            }
            prover_report.verdict =
                combine_verdict(prover_report.verdict, OvenVerdict::Underbaked);
            final_verdict = combine_verdict(final_verdict, OvenVerdict::Underbaked);
            if !already_flagged_v3_skip && !already_v3_failed {
                all_diags.push(
                    DiagnosticEnvelope::error(
                        "E_PROVER_UNCHECKED_TACTIC",
                        OvenVerdict::Underbaked,
                        Span::default(),
                        format!(
                            "Theorem `{}` retains inconclusive hop(s) that were not certified by Stage 4 CoreV3; cannot award PROOFED or BAKED.",
                            thm.theorem_name
                        ),
                    )
                    .with_cause(BurnCause::CapabilityGap)
                    .with_repair(
                        "Ensure the theorem targets a supported L3 CoreV3 proof form (without `--no-certify` or `--cert-v2`), or replace inconclusive hops with mechanically verified steps.",
                    ),
                );
            }
        }
    }
    // Spec 16 D2 / ES-10: a rejected or uncertified L3 theorem must not report
    // an information-theoretic `∞ (IT)` estimate or `✓ MEETS TARGET`.
    apply_l3_cert_conditional_estimates(
        eff_level,
        opts.no_certify,
        &mut prover_report,
        &stage4.v3_outcomes,
        &stage4.v3_failed_indices,
    );
    all_diags.extend(stage4.diagnostics);
    if let Some(impact) = stage4.verdict_impact {
        final_verdict = combine_verdict(final_verdict, impact);
    }
    let (emitted_lean_path, emitted_cert_path) =
        crate::scheme_correct::apply_correctness_artifacts(
            l3_correct,
            prover_report.theorems.is_empty(),
            stem,
            opts.emit_cert,
            opts.export_lean,
            stage4.emitted_lean_path,
            stage4.emitted_cert_path,
        );
    let lean_cert = stage4.lean_cert;
    let rust_cert_results = stage4.rust_cert_results;
    let differential_reports = stage4.differential_reports;
    let rust_certified = stage4.rust_certified;
    let v3_semantic_certified = stage4.v3_semantic_certified;
    let v3_outcomes = stage4.v3_outcomes;
    let v3_lean_results = stage4.v3_lean_results;
    let v3_lean_verified_indices = stage4.v3_lean_verified_indices;
    let lean_stage_note = stage4.lean_stage_note;

    // R2-UX-02 & FAM-22: Evaluated AFTER Stage 4 V3 certification so theorems certified by
    // CoreV3 (e.g., Slice 3 `CoreV3Sim`) cover their protocol/zk_tx cleanly, while any
    // uncovered protocol/zk_tx (even beside an unrelated decoy lemma) emits
    // `E_PROVER_EMPTY_PROOF` (`Underbaked`, rc=3).
    let mut symbolic_proved_protos: BTreeSet<&str> = BTreeSet::new();
    let mut symbolic_unknown_protos: BTreeSet<&str> = BTreeSet::new();
    if eff_level < Level::L3 {
        if let Some(sp) = symbolic_pass.as_ref() {
            for proto in &ir.proto_items {
                let sym_eligible = proto.threat.is_some()
                    && proto.assuming.is_empty()
                    && proto.realizes.is_none()
                    && proto.requires.is_empty();
                if !sym_eligible {
                    continue;
                }
                if sp.results.iter().enumerate().any(|(idx, r)| {
                    symbolic_result_matches_proto(sp, ir, idx, &r.protocol_name, &proto.name)
                        && r.verdict == EngineVerdictKind::Proved
                        && !r.experimental_badge
                        && (r.tamarin_report.is_some() || r.proverif_report.is_some())
                }) {
                    symbolic_proved_protos.insert(proto.name.as_str());
                } else if sp.results.iter().enumerate().any(|(idx, r)| {
                    symbolic_result_matches_proto(sp, ir, idx, &r.protocol_name, &proto.name)
                        && r.verdict == EngineVerdictKind::Unknown
                }) {
                    symbolic_unknown_protos.insert(proto.name.as_str());
                }
            }
        }
    }
    let (uncovered_diags, uncovered_underbaked) = collect_uncovered_security_target_diags(
        &loaded.ast,
        ir,
        &prover_report,
        &v3_certified_indices,
        &symbolic_proved_protos,
        &symbolic_unknown_protos,
    );
    if !uncovered_diags.is_empty() {
        prover_report.verdict = combine_verdict(prover_report.verdict, OvenVerdict::Underbaked);
        all_diags.extend(uncovered_diags);
    }
    if uncovered_underbaked {
        final_verdict = combine_verdict(final_verdict, OvenVerdict::Underbaked);
    }

    // Stage 5: Concrete Bit-Security & Tightness Probe
    let complexities: Vec<_> = prover_report
        .theorems
        .iter()
        .filter_map(|t| t.complexity.clone())
        .collect();

    // R5-VRD-04 / RT-H2: Re-check and escalate `--strict` blocking security warnings after Stage 4 diagnostics.
    if opts.strict {
        for d in &mut all_diags {
            if is_strict_blocking_security_warning(d) && d.severity != Severity::Error {
                d.severity = Severity::Error;
                d.verdict_impact = combine_verdict(d.verdict_impact, OvenVerdict::Underbaked);
            }
        }
        if all_diags.iter().any(is_strict_blocking_security_warning) {
            final_verdict = combine_verdict(final_verdict, OvenVerdict::Underbaked);
        }
    }

    // RT-BAKE-01: In default mode (not just `--strict`), an `E_INFOFLOW_SECRET_LEAK` on any
    // protocol NOT covered by an accepted `CoreV3Sim` simulation certificate MUST downgrade
    // `final_verdict` to `Underbaked` (never `Proofed` / `Baked` with `ok: true`).
    let sim_certified_protocols: BTreeSet<String> = v3_outcomes
        .iter()
        .filter(|item| {
            item.outcome.rust_accepted && !stage4.v3_failed_indices.contains(&item.theorem_index)
        })
        .filter_map(|item| match item.outcome.certificate.as_ref() {
            Some(V3AnyCert::Simulation(c)) => Some(qualify_sim_cert_protocol(
                ir,
                &item.theorem_name,
                &c.protocol_name,
            )),
            _ => None,
        })
        .collect();
    let has_uncertified_infoflow_leak = infoflow_report.findings.iter().any(|f| {
        f.code == "E_INFOFLOW_SECRET_LEAK"
            && !sim_certified_protocols
                .iter()
                .any(|p| sim_cert_covers_protocol(ir, p, &f.protocol))
    });
    if has_uncertified_infoflow_leak {
        final_verdict = combine_verdict(final_verdict, OvenVerdict::Underbaked);
    }
    // If a CoreV3Sim certificate covers a protocol's infoflow finding, demote that finding
    // from `Severity::Error` to `Severity::Warning` before enforcing the global error invariant.
    if !sim_certified_protocols.is_empty() {
        for d in &mut all_diags {
            if d.code == "E_INFOFLOW_SECRET_LEAK"
                && d.severity == Severity::Error
                && infoflow_diag_protocol(&d.message).is_some_and(|qp| {
                    sim_certified_protocols
                        .iter()
                        .any(|p| sim_cert_covers_protocol(ir, p, qp))
                })
            {
                d.severity = Severity::Warning;
                d.verdict_impact = OvenVerdict::NoClaims;
            }
        }
    }
    all_diags = dedup_diagnostics(all_diags);
    final_verdict = fold_error_verdict(final_verdict, &all_diags);
    let stage4_out = Stage4CertOutcome {
        emitted_lean_path: None,
        emitted_cert_path: None,
        lean_cert,
        rust_cert_results,
        differential_reports,
        rust_certified,
        v3_semantic_certified,
        v3_outcomes,
        v3_lean_results,
        v3_lean_verified_indices,
        v3_failed_indices: stage4.v3_failed_indices,
        certificates_verified: stage4.certificates_verified,
        certificates_failed: stage4.certificates_failed,
        cert_backend: stage4.cert_backend,
        cert_schema_version: stage4.cert_schema_version,
        cert_blake3: stage4.cert_blake3,
        lean_stage_note,
        diagnostics: Vec::new(),
        verdict_impact: stage4.verdict_impact,
    };
    Ok(BakeStage34Result {
        prover_report,
        final_verdict,
        all_diags,
        open_admits,
        stage4: stage4_out,
        emitted_lean_path,
        emitted_cert_path,
        complexities,
    })
}

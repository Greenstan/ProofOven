use crate::ast_scan::{
    ast_has_circuit_items, ast_has_diff_construct, ast_has_inline_tests_or_schemes,
};
use crate::common::{
    env_diags_to_wasm, fold_error_diagnostics, is_failing_verdict, promote_verdict, WasmDiag,
};
use proofoven_cryptanalysis::plugin_registry::DetectorRegistry;
use proofoven_cryptanalysis::witness::{
    AccessModel, AnalysisReport, AttackGoal, AttackWitness,
};
use proofoven_cryptanalysis::{
    verify_oven_trace_equiv, AttackOptions, EquivBudget, EquivVerdict,
};
use proofoven_eval::{run_tests, EvalOptions};
use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict, Severity, TypedIr};
use proofoven_pipeline::{
    ast_has_user_plugins, dedup_diagnostics, plugin_finding_to_diag, run_pure_stage1b_infoflow,
    run_pure_stage2_core, run_zk_bake_checks, validate_claim_notion_resolution, PurePipelineConfig,
};
use proofoven_prover::{HopStatus, ProverReport};
use proofoven_syntax::Span;

/// Run ZK/AC4 circuit detectors, user `detector`/`attack_model` plugins, and
/// `verify_oven_trace_equiv` (when `diff` protocol constructs are present),
/// folding findings into `analysis`. Shared by `run_wasm_stage1_stage2_gate` and `attack`.
pub(crate) fn run_extra_cryptanalysis_checks(ir: &TypedIr, analysis: &mut AnalysisReport) {
    run_extra_cryptanalysis_checks_impl(ir, analysis, true);
}

fn run_extra_cryptanalysis_checks_impl(
    ir: &TypedIr,
    analysis: &mut AnalysisReport,
    include_zk: bool,
) {
    let attack_opts = AttackOptions::default();

    // 1. Validate & execute user `detector` / `attack_model` plugins.
    if ast_has_user_plugins(&ir.ast.items) {
        let mut registry = DetectorRegistry::new();
        let (loaded_count, schema_diags) = registry.load_oven_plugins_checked(&ir.ast);
        for d in schema_diags {
            if d.severity == Severity::Error {
                analysis.verdict = promote_verdict(analysis.verdict, d.verdict_impact);
            }
            analysis.diagnostics.push(d);
        }
        if loaded_count > 0 {
            let report = registry.run_filtered_many_with_options(
                &ir.ast,
                ir,
                None,
                &[],
                Some(attack_opts),
            );
            for f in &report.findings {
                let (diag, is_error) = plugin_finding_to_diag(f);
                if is_error {
                    let witness = AttackWitness {
                        attack_id: format!("PLG-{}", f.code),
                        attack_class: "UserPluginFinding".to_string(),
                        target_name: f.target.clone(),
                        summary: format!("[{}] {}", f.strategy_id, f.message),
                        reexecuted_verified: f.reexecuted_verified,
                        trace_steps: vec![format!(
                            "User plugin `{}` matched `{}` (severity={})",
                            f.strategy_id, f.target, f.severity
                        )],
                        recovered_secret: None,
                        observed_advantage: Some(1.0),
                        claimed_bound: None,
                        goal: Some(AttackGoal::PolicyViolation),
                        access_model: Some(AccessModel::StaticAudit),
                        queries: None,
                        data_bytes: None,
                        repair_recipe: f
                            .repair_hint
                            .iter()
                            .filter(|h| !h.is_empty())
                            .cloned()
                            .collect(),
                        diagnostic: diag.clone(),
                    };
                    analysis.witnesses.push(witness);
                    analysis.verdict = promote_verdict(analysis.verdict, OvenVerdict::Burnt);
                }
                analysis.diagnostics.push(diag);
            }
        }
    }

    // 2. Run AC4 finite-field solver + `UnderConstrainedCircuitDetector` on `zk_tx` / `@circuit`.
    if include_zk && (!ir.zktx_items.is_empty() || ast_has_circuit_items(&ir.ast.items)) {
        let _ = run_zk_bake_checks(&ir.ast, ir, attack_opts, analysis);
    }

    // 3. Run trace-equivalence verification when `diff` protocol constructs are present.
    if ast_has_diff_construct(&ir.ast.items) {
        match verify_oven_trace_equiv(ir, &EquivBudget::default()) {
            Ok(results) => {
                for (protocol, verdict) in results {
                    match verdict {
                        EquivVerdict::Equivalent { .. } => {}
                        EquivVerdict::Distinguished(trace) => {
                            let diag = DiagnosticEnvelope::error(
                                "E_CA_ATTACK_VERIFIED",
                                OvenVerdict::Burnt,
                                Span::default(),
                                format!(
                                    "Protocol `{protocol}` failed trace equivalence: distinguishing trace found ({trace:?})."
                                ),
                            )
                            .with_cause(BurnCause::AttackWitness)
                            .with_repair(
                                "Ensure `diff(...)` branches remain observationally indistinguishable to the adversary.",
                            );
                            let witness = AttackWitness {
                                attack_id: "EQUIV-DISTINGUISHED".to_string(),
                                attack_class: "TraceEquivalenceBreak".to_string(),
                                target_name: protocol,
                                summary: "Observational/trace-equivalence distinguisher found"
                                    .to_string(),
                                reexecuted_verified: true,
                                trace_steps: vec![format!("{trace:?}")],
                                recovered_secret: None,
                                observed_advantage: Some(1.0),
                                claimed_bound: Some(0.0),
                                goal: Some(AttackGoal::Distinguisher),
                                access_model: Some(AccessModel::ActiveProtocol),
                                queries: None,
                                data_bytes: None,
                                repair_recipe: vec![
                                    "Remove observable differences between left and right `diff(...)` branches."
                                        .to_string(),
                                ],
                                diagnostic: diag.clone(),
                            };
                            analysis.witnesses.push(witness);
                            analysis.diagnostics.push(diag);
                            analysis.verdict = promote_verdict(analysis.verdict, OvenVerdict::Burnt);
                        }
                        EquivVerdict::Inconclusive { reason, .. } => {
                            let diag = DiagnosticEnvelope::error(
                                "W_ATTACK_INCONCLUSIVE",
                                OvenVerdict::Underbaked,
                                Span::default(),
                                format!(
                                    "Protocol `{protocol}` trace equivalence was inconclusive: {reason}"
                                ),
                            )
                            .with_cause(BurnCause::CapabilityGap);
                            analysis.diagnostics.push(diag);
                            analysis.verdict =
                                promote_verdict(analysis.verdict, OvenVerdict::Underbaked);
                        }
                    }
                }
            }
            Err(err) => {
                let diag = DiagnosticEnvelope::error(
                    "W_ATTACK_INCONCLUSIVE",
                    OvenVerdict::Underbaked,
                    Span::default(),
                    format!("Trace equivalence verification failed: {err}"),
                )
                .with_cause(BurnCause::CapabilityGap);
                analysis.diagnostics.push(diag);
                analysis.verdict = promote_verdict(analysis.verdict, OvenVerdict::Underbaked);
            }
        }
    }
}

/// `S17-A-06` gate: WASM does not run CoreV3 / Lean certification, so any theorem retaining
/// `HopStatus::Inconclusive` fails closed as `Underbaked` (`E_PROVER_UNCHECKED_TACTIC`).
pub(crate) fn collect_s17_a_06_inconclusive_diags(report: &ProverReport) -> Vec<DiagnosticEnvelope> {
    let mut diags = Vec::new();
    for thm in &report.theorems {
        if thm.hops.iter().any(|h| h.status == HopStatus::Inconclusive) {
            diags.push(
                DiagnosticEnvelope::error(
                    "E_PROVER_UNCHECKED_TACTIC",
                    OvenVerdict::Underbaked,
                    Span::default(),
                    format!(
                        "Theorem `{}` retains inconclusive hop(s) that were not certified in WASM; failing closed as Underbaked.",
                        thm.theorem_name
                    ),
                )
                .with_cause(BurnCause::CapabilityGap)
                .with_repair(
                    "Verify the deferred hop(s) with the native CLI at `level L3` (Stage 4 CoreV3 / Lean).",
                ),
            );
        }
    }
    diags
}

/// Outcome of the shared fail-closed Stage 1 (preheat/typecheck/infoflow) + Stage 2
/// (L1 falsifier, ZK/AC4, user plugins, inline tests, trace equivalence) gate used by all
/// WASM `bake*` entrypoints (`S17-A-05`, `FAM-21`).
pub(crate) struct WasmPreProverOutcome {
    pub(crate) failed: bool,
    pub(crate) verdict: OvenVerdict,
    pub(crate) diagnostics: Vec<WasmDiag>,
    pub(crate) stage2_report: Option<serde_json::Value>,
}

pub(crate) fn run_wasm_stage1_stage2_gate(
    source: &str,
    compiled: &proofoven_ir::CompileResult,
) -> WasmPreProverOutcome {
    let mut stage1_env = compiled.diagnostics.clone();
    stage1_env.extend(DetectorRegistry::validate_oven_plugins(&compiled.ir.ast));
    stage1_env.extend(validate_claim_notion_resolution(
        &compiled.ir.ast,
        &compiled.ir,
    ));
    stage1_env = dedup_diagnostics(stage1_env);

    let mut all_diags = env_diags_to_wasm(source, &stage1_env);
    let (stage1_verdict, stage1_has_errors) =
        fold_error_diagnostics(OvenVerdict::Baked, &stage1_env);

    // If Stage 1 produced syntax/type/structural `Raw` errors, fail closed immediately
    // before running Stage 2 on ill-typed IR.
    if stage1_verdict == OvenVerdict::Raw {
        return WasmPreProverOutcome {
            failed: true,
            verdict: stage1_verdict,
            diagnostics: all_diags,
            stage2_report: None,
        };
    }

    let pipeline_cfg = PurePipelineConfig {
        strict: false,
        ..PurePipelineConfig::default()
    };
    let mut stage_audits = Vec::new();

    // Stage 1b: Fast Owl-style information-flow pre-pass via shared pipeline stage.
    let (_infoflow_report, infoflow_diags) =
        run_pure_stage1b_infoflow(&compiled.ir.ast, &compiled.ir, &pipeline_cfg, &mut stage_audits);
    all_diags.extend(env_diags_to_wasm(source, &infoflow_diags));
    let (after_infoflow_verdict, infoflow_has_errors) =
        fold_error_diagnostics(stage1_verdict, &infoflow_diags);

    // Stage 2: run L1 falsifier, legacy primitive witnesses, and ZK/AC4 checks via
    // shared pipeline stage, then user plugins and trace equivalence without duplicating ZK.
    let mut analysis = run_pure_stage2_core(
        &compiled.ir.ast,
        &compiled.ir,
        None,
        &pipeline_cfg,
        &mut stage_audits,
    );
    run_extra_cryptanalysis_checks_impl(&compiled.ir, &mut analysis, false);

    // Stage 2b: inline tests & scheme auto-properties (non-I/O, bounded steps).
    let mut test_diags = Vec::new();
    if ast_has_inline_tests_or_schemes(&compiled.ir.ast.items) || !compiled.ir.schemes.is_empty() {
        let mut opts = EvalOptions::default();
        opts.allow_io = false;
        opts.max_steps = 5_000_000;
        opts.seed = 0x5052_4F4F_4630_3031;
        match run_tests(&compiled.ir.ast, opts) {
            Ok(outcomes) => {
                for t in outcomes {
                    if t.passed {
                        continue;
                    }
                    if t.inconclusive {
                        let reason = t
                            .error
                            .unwrap_or_else(|| "test/property inconclusive".to_string());
                        test_diags.push(DiagnosticEnvelope::error(
                            "W_ATTACK_INCONCLUSIVE",
                            OvenVerdict::Underbaked,
                            Span::default(),
                            format!(
                                "Inline test/property `{}` was inconclusive: {reason}",
                                t.name
                            ),
                        ));
                    } else {
                        let detail = t
                            .error
                            .unwrap_or_else(|| "assertion failed".to_string());
                        let ce = t
                            .shrunk_counterexample
                            .map(|c| format!(" (counterexample: {c})"))
                            .unwrap_or_default();
                        test_diags.push(
                            DiagnosticEnvelope::error(
                                "E_TEST_FAILED",
                                OvenVerdict::Burnt,
                                Span::default(),
                                format!(
                                    "Inline test/property `{}` failed: {detail}{ce}",
                                    t.name
                                ),
                            )
                            .with_cause(BurnCause::AttackWitness),
                        );
                    }
                }
            }
            Err(err) => {
                test_diags.push(DiagnosticEnvelope::error(
                    "E_TEST_FAILED",
                    OvenVerdict::Underbaked,
                    Span::default(),
                    format!("Inline test/property runner failed: {err}"),
                ));
            }
        }
    }

    let mut stage2_env = dedup_diagnostics(analysis.diagnostics.clone());
    stage2_env.extend(test_diags);
    all_diags.extend(env_diags_to_wasm(source, &stage2_env));

    let (mut combined_verdict, stage2_has_errors) =
        fold_error_diagnostics(after_infoflow_verdict, &stage2_env);
    // DEEP-AUX-08: `run_l1_falsifier` honestly returns `Underbaked` / `NoClaims` when no
    // attack witness is found (bounded L1 cannot prove security). Only hard Stage 2 failures
    // (`Burnt`, `BurntWeak`, `Raw`), error diagnostics, verified witnesses, or
    // `W_ATTACK_INCONCLUSIVE` should block Stage 3 from running.
    let stage2_inconclusive = stage2_env
        .iter()
        .any(|d| d.code == "W_ATTACK_INCONCLUSIVE");
    if matches!(
        analysis.verdict,
        OvenVerdict::Raw | OvenVerdict::Burnt | OvenVerdict::BurntWeak
    ) {
        combined_verdict = promote_verdict(combined_verdict, analysis.verdict);
    }
    if stage2_inconclusive {
        combined_verdict = promote_verdict(combined_verdict, OvenVerdict::Underbaked);
    }
    if analysis.witnesses.iter().any(|w| w.reexecuted_verified) {
        combined_verdict = promote_verdict(combined_verdict, OvenVerdict::Burnt);
    }

    let failed = stage1_has_errors
        || infoflow_has_errors
        || stage2_has_errors
        || stage2_inconclusive
        || is_failing_verdict(combined_verdict);
    let stage2_report = if failed {
        Some(serde_json::json!({
            "attack_witnesses": analysis.witnesses,
            "horizon": analysis.horizon,
        }))
    } else {
        None
    };

    WasmPreProverOutcome {
        failed,
        verdict: combined_verdict,
        diagnostics: all_diags,
        stage2_report,
    }
}

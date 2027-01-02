use proofoven_cryptanalysis::{
    AccessModel,
    AnalysisReport,
    AttackGoal,
    AttackOptions,
    AttackWitness,
};
use proofoven_cryptanalysis::plugin_registry::DetectorRegistry;
use proofoven_eval::EvalOptions;
use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict, Severity, TypedIr};
use proofoven_pipeline::{ast_has_user_plugins, combine_verdict, plugin_finding_to_diag};
use proofoven_syntax::{Level, SourceFile, Span};
use std::path::Path;
use super::bake_budgets::run_inline_tests_for_bake;

/// Spec 13 Step 3 / Wave 4 Stage B: L1+ Scheme Auto-Correctness Falsifier runner.
/// Shared directly between `oven bake`, `verify-cert --source`, and `cook --to lean`
/// via `check_source_bake_gates` so scheme round-trip checks never drift.
pub(super) fn run_scheme_roundtrip_checks_for_bake(
    ast: &SourceFile,
    ir: &TypedIr,
    file: &Path,
    display_path: &str,
    max_steps: usize,
    seed: Option<&str>,
    property_trials: Option<usize>,
    using_args: &[String],
) -> (Vec<DiagnosticEnvelope>, Vec<AttackWitness>, Option<String>) {
    let mut roundtrip_witnesses: Vec<AttackWitness> = Vec::new();
    let mut roundtrip_diags: Vec<DiagnosticEnvelope> = Vec::new();
    let mut property_seed_notice: Option<String> = None;
    if ir.level >= Level::L1 && !ir.schemes.is_empty() {
        let mut eval_opts = EvalOptions::default();
        let mut used_os_seed = false;
        if let Some(s) = seed {
            let trimmed = s.trim();
            if trimmed.eq_ignore_ascii_case("os") || trimmed.eq_ignore_ascii_case("random") {
                eval_opts = eval_opts.with_os_entropy();
                used_os_seed = true;
            } else if let Ok(parsed) = crate::common::parse_seed(Some(trimmed)) {
                eval_opts.seed = parsed;
            }
        }
        if !using_args.is_empty()
            && let Ok(parsed_using) = crate::common::parse_using_overrides(using_args)
        {
            eval_opts.using_overrides = parsed_using;
        }
        if max_steps > 0 {
            eval_opts.max_steps = max_steps;
        }
        if let Some(trials) = property_trials {
            eval_opts.default_property_trials = Some(trials);
        }
        crate::common::apply_discovered_io_sandbox(&mut eval_opts, Some(file));
        property_seed_notice = Some(if used_os_seed {
            format!(
                "scheme property checks use OS entropy seed 0x{:016x} (--seed os)",
                eval_opts.seed
            )
        } else if seed.is_some() {
            format!(
                "scheme property checks use deterministic seed 0x{:016x} (--seed)",
                eval_opts.seed
            )
        } else {
            format!(
                "scheme property checks use deterministic seed 0x{:016x} (pass `--seed os` for real randomness)",
                eval_opts.seed
            )
        });
        eval_opts.base_dir = file
            .parent()
            .filter(|parent| !parent.as_os_str().is_empty())
            .map(|parent| parent.display().to_string());
        match proofoven_eval::runner::execute_scheme_auto_properties(ast, eval_opts) {
            Ok((auto_outcomes, untestable_notes)) => {
                if !crate::scheme_correct::is_embedded_self_hosted_stdlib(ir) {
                    for note in untestable_notes {
                        roundtrip_diags.push(DiagnosticEnvelope::warning(
                            "W_SCHEME_ROUNDTRIP_UNTESTABLE",
                            Span::default(),
                            note,
                        ));
                    }
                }
                for outcome in auto_outcomes {
                    if !outcome.passed {
                        let scheme_prefix = outcome
                            .name
                            .split(':')
                            .next()
                            .unwrap_or(&outcome.name)
                            .trim();
                        let span = ir
                            .schemes
                            .iter()
                            .find(|s| s.qualified_name == scheme_prefix || s.name == scheme_prefix)
                            .map(|s| s.span)
                            .unwrap_or_default();
                        let err_msg = outcome.error.clone().unwrap_or_else(|| {
                            format!(
                                "E_SCHEME_ROUNDTRIP_FAILED: scheme `{scheme_prefix}` failed auto-correctness check"
                            )
                        });
                        let mut trace_steps = vec![format!(
                            "Executed auto-generated scheme correctness property `{}` ({} trial(s))",
                            outcome.name, outcome.trials
                        )];
                        if let Some(ref ce) = outcome.shrunk_counterexample {
                            trace_steps.push(format!("Concrete counterexample: {ce}"));
                        }
                        let repairs = vec![format!(
                            "Fix the round-trip mismatch in `{scheme_prefix}` and re-run `oven test {display_path}`."
                        )];
                        let mut diag = DiagnosticEnvelope::error(
                            "E_SCHEME_ROUNDTRIP_FAILED",
                            OvenVerdict::Burnt,
                            span,
                            err_msg.clone(),
                        )
                        .with_cause(BurnCause::AttackWitness);
                        for tip in &repairs {
                            diag = diag.with_repair(tip.clone());
                        }
                        let witness = AttackWitness {
                            attack_id: "E_SCHEME_ROUNDTRIP_FAILED".to_string(),
                            attack_class: "SchemeCorrectnessFailure".to_string(),
                            target_name: scheme_prefix.to_string(),
                            summary: err_msg,
                            reexecuted_verified: true,
                            trace_steps,
                            recovered_secret: outcome.shrunk_counterexample.clone(),
                            observed_advantage: Some(1.0),
                            claimed_bound: Some(0.0),
                            goal: Some(AttackGoal::SoundnessBreak),
                            access_model: Some(AccessModel::ChosenPlaintext),
                            queries: Some(outcome.trials as u64),
                            data_bytes: None,
                            repair_recipe: repairs,
                            diagnostic: diag.clone(),
                        };
                        roundtrip_diags.push(diag);
                        roundtrip_witnesses.push(witness);
                    }
                }
            }
            Err(err) => {
                let msg = format!(
                    "E_SCHEME_ROUNDTRIP_FAILED: scheme auto-correctness evaluator error: {err}"
                );
                roundtrip_diags.push(DiagnosticEnvelope::error(
                    "E_SCHEME_ROUNDTRIP_FAILED",
                    OvenVerdict::Burnt,
                    proofoven_syntax::Span::default(),
                    msg,
                ));
            }
        }
    }
    (roundtrip_diags, roundtrip_witnesses, property_seed_notice)
}

/// Unified source-bake gate shared by `bake`, `verify-cert --source`, and `cook --to lean`.
/// Returns `(diagnostic_code, message)` pairs for every blocking source failure:
///   1. Stage-1 static error diagnostics (`Severity::Error`),
///   2. Scheme round-trip correctness checks (`E_SCHEME_ROUNDTRIP_FAILED`),
///   3. Inline `test` / `property` execution (`E_POLICY_TEST_FAILED`).
pub(crate) fn check_source_bake_gates(
    ast: &SourceFile,
    ir: &TypedIr,
    static_diagnostics: &[DiagnosticEnvelope],
    source_path: &Path,
    max_steps: usize,
    seed: Option<&str>,
) -> Vec<(String, String)> {
    let mut failures = Vec::new();
    for d in static_diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
    {
        failures.push((d.code.clone(), d.message.clone()));
    }
    let display_path = source_path.display().to_string();
    let (roundtrip_diags, _, _) = run_scheme_roundtrip_checks_for_bake(
        ast,
        ir,
        source_path,
        &display_path,
        max_steps,
        seed,
        None,
        &[],
    );
    for d in roundtrip_diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
    {
        failures.push((d.code.clone(), d.message.clone()));
    }
    let inline_test_diags = run_inline_tests_for_bake(ast, source_path, max_steps, seed, None, &[]);
    for d in inline_test_diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
    {
        failures.push((d.code.clone(), d.message.clone()));
    }
    failures
}

/// R3-BRG-09: Execute declared user `detector` / `attack_model` plugins inside `oven bake`
/// and fold `severity == "error"` findings into `analysis`.
pub(super) fn run_user_plugins_for_bake(
    ast: &SourceFile,
    ir: &TypedIr,
    attack_opts: AttackOptions,
    analysis: &mut AnalysisReport,
) {
    if !ast_has_user_plugins(&ast.items) {
        return;
    }
    let mut registry = DetectorRegistry::new();
    let (loaded_count, _) = registry.load_oven_plugins_checked(ast);
    if loaded_count == 0 {
        return;
    }
    let report = registry.run_filtered_many_with_options(ast, ir, None, &[], Some(attack_opts));
    for f in &report.findings {
        let (diag, is_error) = plugin_finding_to_diag(f);
        if is_error {
            let witness = AttackWitness {
                attack_id: format!("PLG-{}", f.code),
                attack_class: "UserPluginFinding".to_string(),
                target_name: f.target.clone(),
                summary: format!("[{}] {}", f.strategy_id, f.message),
                reexecuted_verified: false,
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
            analysis.verdict = combine_verdict(analysis.verdict, OvenVerdict::Burnt);
        }
        analysis.diagnostics.push(diag);
    }
}

use proofoven_cryptanalysis::{
    AnalysisReport,
    AttackOptions,
    EpistemicHorizonReceipt,
    run_l1_falsifier_with_options,
};
use proofoven_eval::EvalOptions;
use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict, TypedIr};
use proofoven_syntax::{SourceFile, Span, Spanned, TopDecl};
use std::path::{Path, PathBuf};
use std::sync::mpsc;
use std::time::Duration;

pub(super) fn attack_options_for_seed(seed: Option<&str>) -> Result<AttackOptions, String> {
    match seed {
        None => Ok(AttackOptions::os_entropy()),
        Some(raw) => {
            let trimmed = raw.trim();
            if trimmed.eq_ignore_ascii_case("os") || trimmed.eq_ignore_ascii_case("random") {
                Ok(AttackOptions::os_entropy())
            } else {
                Ok(AttackOptions::with_seed(crate::common::parse_seed(Some(trimmed))?))
            }
        }
    }
}

/// AUD-ROB-1: Resolve manifest `falsify_budget_secs`, `max_steps`, and explicit
/// `exec.property_trials` for `oven bake` from CLI `--manifest`/`--profile` flags
/// or a `ProofOven.kitchen` near `file`/cwd.
pub(super) fn discover_bake_budgets(file: &Path) -> (u64, usize, Option<usize>) {
    let args: Vec<std::ffi::OsString> = std::env::args_os().collect();
    let mut manifest_arg: Option<PathBuf> = None;
    let mut profile_arg: Option<String> = None;
    let mut i = 1usize;
    while i < args.len() {
        let a = args[i].to_string_lossy();
        if a == "--manifest" && i + 1 < args.len() {
            manifest_arg = Some(PathBuf::from(&args[i + 1]));
            i += 2;
            continue;
        } else if let Some(v) = a.strip_prefix("--manifest=") {
            manifest_arg = Some(PathBuf::from(v));
        } else if a == "--profile" && i + 1 < args.len() {
            profile_arg = Some(args[i + 1].to_string_lossy().into_owned());
            i += 2;
            continue;
        } else if let Some(v) = a.strip_prefix("--profile=") {
            profile_arg = Some(v.to_string());
        }
        i += 1;
    }

    let extract_trials = |loaded: &crate::kitchen::LoadedKitchen| -> Option<usize> {
        let prof_trials = loaded
            .resolved
            .profile_name
            .as_deref()
            .and_then(|p| loaded.manifest.profile.get(p))
            .and_then(|p| p.property_trials);
        prof_trials.or(loaded.manifest.exec.property_trials)
    };

    if let Ok(Some(loaded)) =
        crate::kitchen::discover_kitchen(manifest_arg.as_deref(), profile_arg.as_deref())
    {
        return (
            loaded.resolved.falsify_budget_secs,
            loaded.resolved.max_steps,
            extract_trials(&loaded),
        );
    }

    // Also walk parent directories of `file` for a colocated `ProofOven.kitchen`.
    let mut cur = file.parent().map(Path::to_path_buf);
    while let Some(dir) = cur {
        let candidate = dir.join("ProofOven.kitchen");
        if candidate.is_file()
            && let Ok(Some(loaded)) =
                crate::kitchen::discover_kitchen(Some(&candidate), profile_arg.as_deref())
        {
            return (
                loaded.resolved.falsify_budget_secs,
                loaded.resolved.max_steps,
                extract_trials(&loaded),
            );
        }
        cur = dir.parent().map(Path::to_path_buf);
    }

    (15, 0, None)
}

/// AUD-ROB-1: Run Stage 2 L1 falsifier with a hard wall-clock timeout derived from
/// `ProofOven.kitchen`'s `falsify_budget_secs` so `oven bake` never hangs indefinitely.
pub(super) fn run_l1_falsifier_with_budget(
    ir: &TypedIr,
    attack_opts: AttackOptions,
    budget_secs: u64,
) -> AnalysisReport {
    if budget_secs == 0 {
        return run_l1_falsifier_with_options(ir, attack_opts);
    }
    let ir_owned = ir.clone();
    let (tx, rx) = mpsc::channel();
    let _ = std::thread::Builder::new()
        .name("oven-l1-falsifier".to_string())
        .spawn(move || {
            let report = run_l1_falsifier_with_options(&ir_owned, attack_opts);
            let _ = tx.send(report);
        });
    match rx.recv_timeout(Duration::from_secs(budget_secs)) {
        Ok(report) => report,
        Err(_) => {
            let msg = format!(
                "Stage 2 L1 falsifier exceeded configured budget (`falsify_budget_secs = {budget_secs}s`); analysis aborted cleanly as INCONCLUSIVE."
            );
            let diag = DiagnosticEnvelope::warning("W_ATTACK_INCONCLUSIVE", Span::default(), msg)
                .with_repair(
                    "Increase `falsify_budget_secs` in `ProofOven.kitchen` or reduce the instance size / loop bound.",
                );
            AnalysisReport {
                verdict: OvenVerdict::Underbaked,
                witnesses: Vec::new(),
                diagnostics: vec![diag],
                horizon: EpistemicHorizonReceipt::for_l1_with_status(
                    false,
                    false,
                    true,
                    ir.proto_items.len(),
                    ir.theorem_items.len(),
                    ir.bitword_items.len() + ir.alglatq_items.len(),
                ),
            }
        }
    }
}

fn count_inline_tests(items: &[Spanned<TopDecl>]) -> usize {
    let mut n = 0usize;
    for item in items {
        match &item.node {
            TopDecl::Test { .. } | TopDecl::Property { .. } => n += 1,
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => n += count_inline_tests(body),
            _ => {}
        }
    }
    n
}

/// R5-VRD-03: Execute all declared inline `test` / `property` blocks during `oven bake`
/// under bounded step/trial limits, returning error diagnostics for any failing test.
pub(super) fn run_inline_tests_for_bake(
    ast: &SourceFile,
    file: &Path,
    max_steps: usize,
    seed: Option<&str>,
    property_trials: Option<usize>,
    using_args: &[String],
) -> Vec<DiagnosticEnvelope> {
    let inline_count = count_inline_tests(&ast.items);
    if inline_count == 0 {
        return Vec::new();
    }
    let mut eval_opts = EvalOptions::default();
    if let Some(s) = seed {
        let trimmed = s.trim();
        if trimmed.eq_ignore_ascii_case("os") || trimmed.eq_ignore_ascii_case("random") {
            eval_opts = eval_opts.with_os_entropy();
        } else if let Ok(parsed) = crate::common::parse_seed(Some(trimmed)) {
            eval_opts.seed = parsed;
        }
    }
    if !using_args.is_empty()
        && let Ok(parsed_using) = crate::common::parse_using_overrides(using_args)
    {
        eval_opts.using_overrides = parsed_using;
    }
    eval_opts.base_dir = file
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .map(|p| p.display().to_string());
    eval_opts.max_steps = if max_steps > 0 { max_steps } else { 500_000 };
    eval_opts.default_property_trials = property_trials.or(Some(32));
    crate::common::apply_discovered_io_sandbox(&mut eval_opts, Some(file));

    let mut diags = Vec::new();
    match proofoven_eval::runner::execute_tests(ast, eval_opts) {
        Ok(outcomes) => {
            for outcome in outcomes.into_iter().take(inline_count) {
                if outcome.passed {
                    continue;
                }
                if outcome.inconclusive {
                    let reason = outcome
                        .error
                        .unwrap_or_else(|| "test/property inconclusive (budget/trial limit)".to_string());
                    diags.push(
                        DiagnosticEnvelope::warning(
                            "W_ATTACK_INCONCLUSIVE",
                            Span::default(),
                            format!("Inline test/property `{}` was inconclusive: {reason}", outcome.name),
                        )
                        .with_repair("Adjust test/property budgets or run `oven test` to diagnose."),
                    );
                } else {
                    let detail = outcome
                        .error
                        .unwrap_or_else(|| "assertion failed".to_string());
                    let mut msg = format!(
                        "Inline test/property `{}` failed during `oven bake`: {detail}",
                        outcome.name
                    );
                    if let Some(ref ce) = outcome.shrunk_counterexample {
                        msg.push_str(&format!(" (counterexample: {ce})"));
                    }
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_POLICY_TEST_FAILED",
                            OvenVerdict::Raw,
                            Span::default(),
                            msg,
                        )
                        .with_cause(BurnCause::AttackWitness)
                        .with_repair(format!(
                            "Fix the failing inline test/property `{}` and verify with `oven test`.",
                            outcome.name
                        )),
                    );
                }
            }
        }
        Err(err) => {
            diags.push(
                DiagnosticEnvelope::error(
                    "E_POLICY_TEST_FAILED",
                    OvenVerdict::Raw,
                    Span::default(),
                    format!("Inline test/property runner failed during `oven bake`: {err}"),
                )
                .with_repair("Run `oven test` to inspect the evaluator error."),
            );
        }
    }
    diags
}

use super::types::{is_hard_static_error, EvalOverrides};
use crate::common::{
    apply_eval_overrides, build_eval_options, dedup_diagnostics, emit_io_error, parse_file_only,
};
use crate::render::{render_card, render_diagnostics, RenderConfig};
use proofoven_eval::run_sweep;
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict};
use std::path::Path;

#[allow(clippy::too_many_arguments)]
pub fn cmd_sweep(
    file: &Path,
    expr_str: Option<&str>,
    runs: usize,
    seed: Option<&str>,
    device: &str,
    overrides: &EvalOverrides<'_>,
    cfg: &RenderConfig,
) -> i32 {
    if runs == 0 {
        emit_io_error("sweep", "invalid --runs 0: must be >= 1", cfg);
        return 1;
    }
    let (display, source, ast) = match parse_file_only(file, cfg) {
        Ok(x) => x,
        Err(code) => return code,
    };
    let compiled = proofoven_ir::lower_and_check(ast.clone());
    let static_errors: Vec<DiagnosticEnvelope> = dedup_diagnostics(compiled.diagnostics)
        .into_iter()
        .filter(is_hard_static_error)
        .collect();
    if !static_errors.is_empty() {
        if cfg.is_sarif() {
            cfg.print_json(&crate::sarif::build_sarif(
                "sweep",
                &display,
                &source,
                &static_errors,
            ));
        } else if cfg.is_json() {
            cfg.print_json(&serde_json::json!({
                "ok": false,
                "verdict": OvenVerdict::Raw,
                "file": display,
                "diagnostics": static_errors,
            }));
        } else {
            let lines = render_diagnostics(&display, &source, &static_errors, cfg);
            let sections = vec![
                vec![format!(
                    "{}    {}  ({} static error(s))",
                    cfg.dim("File"),
                    cfg.bold(&display),
                    static_errors.len()
                )],
                lines,
            ];
            print!(
                "{}",
                render_card(
                    "ProofOven Roast",
                    &cfg.crimson("✗ RAW"),
                    &sections,
                    cfg,
                    Some((239, 68, 68)),
                )
            );
        }
        return 1;
    }
    let parsed_expr = match expr_str {
        Some(s) => match proofoven_syntax::parse_expr(s) {
            Ok(e) => Some(e),
            Err(errs) => {
                crate::common::emit_parse_errors("<sweep-expr>", s, &errs, cfg);
                return 1;
            }
        },
        None => None,
    };
    let mut opts = match build_eval_options(seed, device, &[]) {
        Ok(o) => o,
        Err(e) => {
            emit_io_error(&display, &e, cfg);
            return 1;
        }
    };
    if let Err(e) = apply_eval_overrides(
        &mut opts,
        Some(file),
        overrides.resolved,
        overrides.manifest_dir,
        overrides.scenario,
        overrides.inputs,
        overrides.gen_override,
        overrides.random_inputs,
        overrides.redact_secrets,
    ) {
        emit_io_error(&display, &e, cfg);
        return 1;
    }
    if let Some(ms) = overrides.max_steps {
        opts.max_steps = ms;
    }
    let used_seed = opts.seed;

    let report = match run_sweep(&ast, parsed_expr.as_ref(), runs, opts) {
        Ok(r) => r,
        Err(e) => {
            emit_io_error(&display, &e, cfg);
            return 1;
        }
    };

    if cfg.is_sarif() {
        let diags = if report.failed > 0 {
            vec![DiagnosticEnvelope::error(
                "E_SWEEP_FAILED",
                OvenVerdict::Raw,
                proofoven_syntax::Span::default(),
                format!(
                    "sweep failed on {} of {} trial(s)",
                    report.failed, report.runs
                ),
            )]
        } else {
            Vec::new()
        };
        cfg.print_json(&crate::sarif::build_sarif("sweep", &display, &source, &diags));
        return if report.failed == 0 { 0 } else { 1 };
    }

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": report.failed == 0,
            "file": display,
            "seed": format!("0x{used_seed:016x}"),
            "expr": expr_str,
            "report": report,
        }));
        return if report.failed == 0 { 0 } else { 1 };
    }

    let status_badge = if report.failed == 0 {
        cfg.emerald("✓ PASS")
    } else {
        cfg.crimson(&format!("✗ {} FAILED", report.failed))
    };
    let sec = vec![
        format!("File        {}  (seed: deterministic 0x{used_seed:016x})", cfg.bold(&display)),
        format!("Expression  {}", expr_str.unwrap_or("<top-level>")),
        format!("Runs        {}", report.runs),
        format!(
            "Passed      {}  ·  Failed: {}",
            cfg.emerald(&report.passed.to_string()),
            if report.failed == 0 {
                "0".to_string()
            } else {
                cfg.crimson(&report.failed.to_string())
            }
        ),
        format!("Mean Ops    {:.1}", report.mean_ops),
        format!("Duration    {:.2} ms", report.duration_ms),
        format!("Throughput  {:.1} trials/s", report.throughput_per_sec),
    ];
    print!(
        "{}",
        render_card(
            "ProofOven Sweep",
            &status_badge,
            &[sec],
            cfg,
            Some(if report.failed == 0 {
                (52, 211, 153)
            } else {
                (239, 68, 68)
            })
        )
    );
    if report.failed == 0 { 0 } else { 1 }
}


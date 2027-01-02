use super::types::is_hard_static_error;
use crate::common::{
    apply_eval_overrides, build_eval_options, dedup_diagnostics, emit_io_error, parse_file_only,
    validate_bench_vary_ranges,
};
use crate::kitchen::ResolvedConfig;
use crate::render::{render_bench_table, render_card, render_diagnostics, RenderConfig};
use proofoven_eval::run_benches;
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict};
use std::path::Path;

pub fn cmd_bench(
    file: &Path,
    device: &str,
    seed: Option<&str>,
    resolved: &ResolvedConfig,
    manifest_dir: Option<&Path>,
    cfg: &RenderConfig,
) -> i32 {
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
                "bench",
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
        resolved,
        manifest_dir,
        None,
        &[],
        None,
        false,
        false,
    ) {
        emit_io_error(&display, &e, cfg);
        return 1;
    }
    if let Err(e) = validate_bench_vary_ranges(&ast) {
        emit_io_error(&display, &e, cfg);
        return 1;
    }
    let outcomes = match run_benches(&ast, opts) {
        Ok(o) => o,
        Err(e) => {
            emit_io_error(&display, &e, cfg);
            return 1;
        }
    };

    if cfg.is_sarif() {
        cfg.print_json(&crate::sarif::build_sarif("bench", &display, &source, &[]));
        return 0;
    }

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": true,
            "file": display,
            "benchmarks": outcomes,
        }));
        return 0;
    }

    let mut sections = vec![vec![format!(
        "File  {}  ·  {} benchmark result(s)",
        cfg.bold(&display),
        outcomes.len()
    )]];
    if outcomes.is_empty() {
        sections.push(vec!["(no `bench` blocks found)".to_string()]);
    } else {
        sections.push(
            render_bench_table(&outcomes, cfg)
                .lines()
                .map(|l| l.to_string())
                .collect(),
        );
    }
    print!(
        "{}",
        render_card(
            "ProofOven Bench",
            &format!("{} items", outcomes.len()),
            &sections,
            cfg,
            Some((245, 180, 65))
        )
    );
    0
}

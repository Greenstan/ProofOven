use super::test_helpers::{refine_inconclusive_test_outcomes, resolve_kitchen_property_trials};
use super::types::is_hard_static_error;
use crate::common::{
    apply_eval_overrides, dedup_diagnostics, emit_io_error, parse_file_only,
};
use crate::kitchen::ResolvedConfig;
use crate::render::{render_card, render_diagnostics, render_test_table, RenderConfig};
use proofoven_eval::run_tests;
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict};
use std::path::{Path, PathBuf};

pub fn cmd_test(
    files: &[PathBuf],
    seed: Option<&str>,
    device: &str,
    resolved: &ResolvedConfig,
    manifest_dir: Option<&Path>,
    cfg: &RenderConfig,
) -> i32 {
    if files.is_empty() {
        emit_io_error("test", "no `.oven` files specified", cfg);
        return 1;
    }
    let base_opts = match crate::common::build_eval_options_fixed(seed, device, &[]) {
        Ok(o) => o,
        Err(e) => {
            emit_io_error("test", &e, cfg);
            return 1;
        }
    };

    let mut all_rows = Vec::new();
    let mut file_errors = Vec::new();
    let mut static_diags: Vec<DiagnosticEnvelope> = Vec::new();
    let mut passed = 0usize;
    let mut failed = 0usize;
    let mut inconclusive = 0usize;

    for path in files {
        let machine_out = cfg.is_json() || cfg.is_sarif();
        // RT-TEST-02: Under `--format json` or `--format sarif`, never call `parse_file_only`
        // (which prints a standalone JSON document on stdout before `cmd_test` prints its output).
        let (display, source, ast) = if machine_out {
            let (disp, src) = match crate::common::read_source_file(path) {
                Ok(x) => x,
                Err(msg) => {
                    file_errors.push(format!("{}: {msg}", path.display()));
                    static_diags.push(DiagnosticEnvelope::error(
                        "E_IO_OR_CLI",
                        OvenVerdict::Raw,
                        proofoven_syntax::Span::default(),
                        msg,
                    ));
                    failed += 1;
                    continue;
                }
            };
            match proofoven_syntax::parse(&src) {
                Ok(a) => (disp, src, a),
                Err(errs) => {
                    for pe in errs {
                        file_errors.push(format!("{disp}: [E_SYN_PARSE] {}", pe.message));
                        static_diags.push(DiagnosticEnvelope::error(
                            "E_SYN_PARSE",
                            OvenVerdict::Raw,
                            pe.span,
                            pe.message,
                        ));
                    }
                    failed += 1;
                    continue;
                }
            }
        } else {
            match parse_file_only(path, cfg) {
                Ok(x) => x,
                Err(_) => {
                    file_errors.push(path.display().to_string());
                    failed += 1;
                    continue;
                }
            }
        };
        let compiled = proofoven_ir::lower_and_check(ast.clone());
        let static_errors: Vec<DiagnosticEnvelope> = dedup_diagnostics(compiled.diagnostics)
            .into_iter()
            .filter(is_hard_static_error)
            .collect();
        if !static_errors.is_empty() {
            for d in &static_errors {
                file_errors.push(format!("{display}: [{}] {}", d.code, d.message));
            }
            if !machine_out {
                for line in render_diagnostics(&display, &source, &static_errors, cfg) {
                    eprintln!("{line}");
                }
            }
            failed += static_errors.len();
            static_diags.extend(static_errors);
            continue;
        }
        let mut opts = base_opts.clone();
        if let Err(e) = apply_eval_overrides(
            &mut opts,
            Some(path),
            resolved,
            manifest_dir,
            None,
            &[],
            None,
            false,
            false,
        ) {
            file_errors.push(format!("{display}: {e}"));
            static_diags.push(DiagnosticEnvelope::error(
                "E_TEST_CONFIG",
                OvenVerdict::Raw,
                proofoven_syntax::Span::default(),
                format!("{display}: {e}"),
            ));
            failed += 1;
            continue;
        }
        opts.default_property_trials = resolve_kitchen_property_trials(path, resolved, manifest_dir);
        match run_tests(&ast, opts.clone()) {
            Ok(mut outcomes) => {
                refine_inconclusive_test_outcomes(&ast, &opts, &mut outcomes);
                for o in outcomes {
                    if o.passed {
                        passed += 1;
                    } else if o.inconclusive {
                        inconclusive += 1;
                    } else {
                        failed += 1;
                    }
                    all_rows.push((display.clone(), o));
                }
            }
            Err(e) => {
                file_errors.push(format!("{display}: {e}"));
                static_diags.push(DiagnosticEnvelope::error(
                    "E_TEST_RUNTIME",
                    OvenVerdict::Raw,
                    proofoven_syntax::Span::default(),
                    format!("{display}: {e}"),
                ));
                failed += 1;
            }
        }
    }

    let exit_code = if failed > 0 {
        1
    } else if inconclusive > 0 {
        2
    } else {
        0
    };
    let ok = exit_code == 0;

    if cfg.is_sarif() {
        let mut sarif_diags = static_diags.clone();
        for (file, o) in &all_rows {
            if !o.passed {
                if o.inconclusive {
                    let diag_code = if o
                        .error
                        .as_deref()
                        .is_some_and(|e| e.starts_with("W_SCHEME_ROUNDTRIP_UNTESTABLE"))
                    {
                        "W_SCHEME_ROUNDTRIP_UNTESTABLE"
                    } else {
                        "W_TEST_INCONCLUSIVE"
                    };
                    sarif_diags.push(DiagnosticEnvelope::warning(
                        diag_code,
                        proofoven_syntax::Span::default(),
                        format!(
                            "{file}: test `{}` inconclusive: {}",
                            o.name,
                            o.error.as_deref().unwrap_or("inconclusive")
                        ),
                    ));
                } else {
                    sarif_diags.push(DiagnosticEnvelope::error(
                        "E_TEST_FAILED",
                        OvenVerdict::Raw,
                        proofoven_syntax::Span::default(),
                        format!(
                            "{file}: test `{}` failed: {}",
                            o.name,
                            o.error.as_deref().unwrap_or("failed")
                        ),
                    ));
                }
            }
        }
        let target_uri = files
            .first()
            .map(|p| p.display().to_string())
            .unwrap_or_else(|| "<test>".to_string());
        cfg.print_json(&crate::sarif::build_sarif(
            "test",
            &target_uri,
            "",
            &sarif_diags,
        ));
        return exit_code;
    }

    if cfg.is_json() {
        let json_rows: Vec<_> = all_rows
            .iter()
            .map(|(f, o)| {
                serde_json::json!({
                    "file": f,
                    "outcome": o,
                })
            })
            .collect();
        cfg.print_json(&serde_json::json!({
            "ok": ok,
            "exit_code": exit_code,
            "passed": passed,
            "failed": failed,
            "seed": format!("0x{:016x}", base_opts.seed),
            "seed_source": if base_opts.seed_bytes.is_some() { "os" } else { "deterministic" },
            "seed_notice": "test/property blocks keep a fixed deterministic seed by default; pass `--seed os` for real randomness",
            "inconclusive": inconclusive,
            "file_errors": file_errors,
            "diagnostics": static_diags,
            "results": json_rows,
        }));
        return exit_code;
    }

    let badge = if failed > 0 {
        cfg.crimson(&format!("✗ {failed} FAILED"))
    } else if inconclusive > 0 {
        cfg.amber(&format!("⚠ {inconclusive} INCONCLUSIVE ({passed} passed)"))
    } else {
        cfg.emerald(&format!("✓ {passed} PASSED"))
    };
    let mut sections = vec![vec![format!(
        "Files  {}  ·  Passed: {}  ·  Failed: {}  ·  Inconclusive: {}",
        files.len(),
        passed,
        failed,
        inconclusive
    )]];
    let test_seed_label = if base_opts.seed_bytes.is_some() {
        format!("os-entropy (0x{:016x})", base_opts.seed)
    } else {
        format!(
            "deterministic 0x{:016x} (pass `--seed os` for real randomness)",
            base_opts.seed
        )
    };
    sections[0].push(format!("Seed   {test_seed_label}"));
    if !all_rows.is_empty() {
        sections.push(
            render_test_table(&all_rows, cfg)
                .lines()
                .map(|l| l.to_string())
                .collect(),
        );
    }
    if !file_errors.is_empty() {
        let mut esec = vec![cfg.crimson("File Errors")];
        for e in &file_errors {
            esec.push(format!("  • {e}"));
        }
        sections.push(esec);
    }
    let border_rgb = if failed > 0 {
        (239, 68, 68)
    } else if inconclusive > 0 {
        (245, 194, 66)
    } else {
        (52, 211, 153)
    };
    print!(
        "{}",
        render_card(
            "ProofOven Test",
            &badge,
            &sections,
            cfg,
            Some(border_rgb)
        )
    );
    exit_code
}

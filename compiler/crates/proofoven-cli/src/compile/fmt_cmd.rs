use crate::common::{emit_io_error, parse_file_only};
use crate::render::RenderConfig;
use crate::sarif::build_sarif;
use proofoven_ir::{lower_and_check, DiagnosticEnvelope, OvenVerdict, Severity};
use proofoven_syntax::Span;
use std::fs;
use std::path::{Path, PathBuf};

pub fn cmd_fmt(files: &[PathBuf], check: bool, write: bool, cfg: &RenderConfig) -> i32 {
    if files.is_empty() {
        emit_io_error("fmt", "no `.oven` files specified", cfg);
        return 1;
    }
    let mut worst = 0;
    for file in files {
        let code = cmd_fmt_one(file, check, write, cfg);
        if code != 0 {
            worst = code;
        }
    }
    worst
}

fn check_format_preserves_validity(source_ast: &proofoven_syntax::SourceFile, formatted: &str) -> Result<(), String> {
    let formatted_ast = proofoven_syntax::parse(formatted).map_err(|errs| {
        let msg = errs
            .first()
            .map(|e| e.message.as_str())
            .unwrap_or("parse error");
        format!("formatter produced unparseable output: {msg}")
    })?;
    let before = lower_and_check(source_ast.clone());
    let after = lower_and_check(formatted_ast);
    let before_errs = before
        .diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .count();
    let after_errs: Vec<&DiagnosticEnvelope> = after
        .diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    if after_errs.len() > before_errs {
        let detail = after_errs
            .first()
            .map(|d| format!("[{}] {}", d.code, d.message))
            .unwrap_or_default();
        return Err(format!(
            "formatter rewrite would introduce new static error(s) (refusing to break file): {detail}"
        ));
    }
    Ok(())
}

fn cmd_fmt_one(file: &Path, check: bool, write: bool, cfg: &RenderConfig) -> i32 {
    let (display, source, ast) = match parse_file_only(file, cfg) {
        Ok(x) => x,
        Err(code) => return code,
    };
    let formatted = match proofoven_syntax::format_source(&source) {
        Ok(f) => f,
        Err(errs) => {
            crate::common::emit_parse_errors(&display, &source, &errs, cfg);
            return 1;
        }
    };
    // R2-CMP-13: refuse formatter rewrites that break parseability or introduce
    // new static errors (e.g. legacy `scheme S: SymEnc` -> `scheme S is SymEnc`).
    if formatted != source
        && let Err(msg) = check_format_preserves_validity(&ast, &formatted)
    {
        emit_io_error(&display, &msg, cfg);
        return 1;
    }
    let changed = formatted != source;

    if check {
        if cfg.is_sarif() {
            let diags = if changed {
                vec![DiagnosticEnvelope::warning(
                    "W_FMT_UNFORMATTED",
                    Span::default(),
                    format!("`{display}` needs formatting (run `oven fmt --write {display}`)"),
                )]
            } else {
                Vec::new()
            };
            cfg.print_json(&build_sarif("fmt", &display, &source, &diags));
        } else if cfg.is_json() {
            cfg.print_json(&serde_json::json!({
                "ok": !changed,
                "file": display,
                "changed": changed,
            }));
        } else if changed {
            eprintln!(
                "{} `{display}` needs formatting (run `oven fmt --write {display}`)",
                cfg.amber("fmt:")
            );
        } else if !cfg.quiet {
            println!("{} `{display}` is formatted", cfg.emerald("✓"));
        }
        return if changed { 1 } else { 0 };
    }

    if write {
        if let Err(e) = fs::write(file, &formatted) {
            emit_io_error(&display, &format!("failed to write formatted file: {e}"), cfg);
            return 1;
        }
        if cfg.is_sarif() {
            cfg.print_json(&build_sarif("fmt", &display, &formatted, &[]));
        } else if cfg.is_json() {
            cfg.print_json(&serde_json::json!({
                "ok": true,
                "file": display,
                "changed": changed,
                "wrote": true,
            }));
        } else if !cfg.quiet {
            println!(
                "{} formatted `{display}` ({})",
                cfg.emerald("✓"),
                if changed { "updated" } else { "unchanged" }
            );
        }
        return 0;
    }

    if cfg.is_sarif() {
        let diags = if changed {
            let mut d = DiagnosticEnvelope::warning(
                "W_FMT_UNFORMATTED",
                Span::default(),
                format!("`{display}` has formatting changes"),
            );
            d.severity = Severity::Note;
            d.verdict_impact = OvenVerdict::NoClaims;
            vec![d]
        } else {
            Vec::new()
        };
        cfg.print_json(&build_sarif("fmt", &display, &source, &diags));
    } else if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": true,
            "file": display,
            "changed": changed,
            "formatted": formatted,
        }));
    } else {
        print!("{formatted}");
    }
    0
}

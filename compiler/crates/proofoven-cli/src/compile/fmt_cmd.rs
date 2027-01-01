use crate::common::{emit_io_error, parse_file_only};
use crate::render::RenderConfig;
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

fn cmd_fmt_one(file: &Path, check: bool, write: bool, cfg: &RenderConfig) -> i32 {
    let (display, source, _ast) = match parse_file_only(file, cfg) {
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
    let changed = formatted != source;

    if check {
        if cfg.is_json() {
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
        if cfg.is_json() {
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

    if cfg.is_json() {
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

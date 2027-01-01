use super::ir_lean::{cook_to_ir, cook_to_lean};
use super::latex::cook_to_latex;
use super::native_bin::compile_to_native_bin;
use super::options::cook_verdict_rank;
use super::rust_export::cook_to_rust;
use crate::common::{emit_io_error, parse_and_lower_file};
use crate::render::{render_diagnostics, RenderConfig};
use crate::sarif::build_sarif;
use std::path::Path;

#[allow(clippy::too_many_arguments)]
pub fn cmd_cook(
    file: &Path,
    to: &str,
    style: &str,
    bib: bool,
    out_dir: Option<&Path>,
    kitchen_out_dir: Option<&Path>,
    kitchen_bin_out_dir: Option<&Path>,
    entry: Option<&str>,
    verify_lean: bool,
    certify: bool,
    verify_aeneas: bool,
    check: bool,
    strict_camera_ready: bool,
    cfg: &RenderConfig,
) -> i32 {
    let loaded = match parse_and_lower_file(file, cfg) {
        Ok(l) => l,
        Err(code) => return code,
    };

    // GW5 FAM-23 (DS:EXT-GW5-171): Enforce Stage-1 static gates (type mismatches,
    // undefined symbols, adequacy errors, Stage-1 Burnt nonce reuse, etc.) before
    // dispatching to ANY cook target (`latex`, `ir`, `lean`, `rust`, `bin`).
    let stage1_errors: Vec<&proofoven_ir::DiagnosticEnvelope> = loaded
        .diagnostics
        .iter()
        .filter(|d| d.severity == proofoven_ir::Severity::Error)
        .collect();
    if !stage1_errors.is_empty() {
        let worst = stage1_errors
            .iter()
            .map(|d| match d.verdict_impact {
                proofoven_ir::OvenVerdict::Raw
                | proofoven_ir::OvenVerdict::Underbaked
                | proofoven_ir::OvenVerdict::BurntWeak
                | proofoven_ir::OvenVerdict::Burnt => d.verdict_impact,
                _ => proofoven_ir::OvenVerdict::Raw,
            })
            .max_by_key(|v| cook_verdict_rank(*v))
            .unwrap_or(proofoven_ir::OvenVerdict::Raw);
        let exit_code = worst.exit_code(false).max(1);
        if cfg.is_sarif() {
            cfg.print_json(&build_sarif(
                "cook",
                &loaded.path,
                &loaded.source,
                &loaded.diagnostics,
            ));
        } else if cfg.is_json() {
            cfg.print_json(&serde_json::json!({
                "ok": false,
                "verified": false,
                "to": to.to_ascii_lowercase(),
                "verdict": worst,
                "exit_code": exit_code,
                "file": loaded.path,
                "diagnostics": loaded.diagnostics,
                "error": format!(
                    "source failed Stage-1 check(s) ({} error(s)); refusing `cook --to {to}`",
                    stage1_errors.len()
                ),
            }));
        } else {
            for line in render_diagnostics(&loaded.path, &loaded.source, &loaded.diagnostics, cfg) {
                println!("{line}");
            }
        }
        return exit_code;
    }
    let stem = file
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("module");

    match to.to_ascii_lowercase().as_str() {
        "latex" | "tex" => {
            cook_to_latex(
                &loaded,
                file,
                stem,
                style,
                bib,
                out_dir,
                kitchen_out_dir,
                check,
                strict_camera_ready,
                cfg,
            )
        }
        "ir" => cook_to_ir(&loaded, stem, out_dir, cfg),
        "lean" => cook_to_lean(&loaded, stem, out_dir, verify_lean, cfg),
        "rust" | "rs" => cook_to_rust(
            &loaded,
            stem,
            out_dir,
            verify_lean,
            certify,
            verify_aeneas,
            cfg,
        ),
        "bin" => compile_to_native_bin(
            &loaded.path,
            &loaded.source,
            &loaded.ast,
            stem,
            entry,
            out_dir,
            kitchen_bin_out_dir,
            cfg,
        ),
        other => {
            emit_io_error(
                other,
                "invalid --to target (expected latex|lean|ir|rust|bin)",
                cfg,
            );
            1
        }
    }
}

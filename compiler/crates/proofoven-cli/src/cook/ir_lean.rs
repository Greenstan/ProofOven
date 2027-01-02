use crate::common::{emit_io_error, find_lean_root, LoadedFile};
use crate::render::RenderConfig;
use proofoven_lean_bridge::{emit_lean_certificate, verify_with_lean};
use proofoven_prover::{prove_ir, ProverConfig};
use proofoven_syntax::Level;
use std::fs;
use std::path::Path;

pub(super) fn cook_to_ir(
    loaded: &LoadedFile,
    stem: &str,
    out_dir: Option<&Path>,
    cfg: &RenderConfig,
) -> i32 {
    let json = match serde_json::to_string_pretty(&loaded.ir) {
        Ok(j) => j,
        Err(e) => {
            emit_io_error(&loaded.path, &e.to_string(), cfg);
            return 1;
        }
    };
    if let Some(dir) = out_dir {
        if let Err(e) = fs::create_dir_all(dir) {
            emit_io_error(
                &dir.display().to_string(),
                &format!("failed to create output dir: {e}"),
                cfg,
            );
            return 1;
        }
        let p = dir.join(format!("{stem}.ovenir.json"));
        if let Err(e) = fs::write(&p, &json) {
            emit_io_error(&p.display().to_string(), &e.to_string(), cfg);
            return 1;
        }
        if cfg.is_json() {
            cfg.print_json(&serde_json::json!({
                "ok": true,
                "to": "ir",
                "written": [p.display().to_string()],
            }));
        } else {
            println!("→ {}", p.display());
        }
    } else {
        println!("{json}");
    }
    0
}

pub(super) fn cook_to_lean(
    loaded: &LoadedFile,
    stem: &str,
    out_dir: Option<&Path>,
    verify_lean: bool,
    cfg: &RenderConfig,
) -> i32 {
    // Kimi:RT-1-30: Enforce unified source-bake gates (Stage-1 static errors, scheme
    // round-trip auto-correctness, inline `test`/`property` execution) before proving
    // or claiming `ok: true` / `verified: true` in Lean export.
    let gate_failures = crate::bake::check_source_bake_gates(
        &loaded.ast,
        &loaded.ir,
        &loaded.diagnostics,
        Path::new(&loaded.path),
        0,
        None,
    );
    if !gate_failures.is_empty() {
        let has_roundtrip = gate_failures
            .iter()
            .any(|(code, _)| code == "E_SCHEME_ROUNDTRIP_FAILED");
        let primary_code = if has_roundtrip {
            "E_SCHEME_ROUNDTRIP_FAILED"
        } else {
            gate_failures[0].0.as_str()
        };
        let exit_code = if has_roundtrip { 5 } else { 1 };
        let errors: Vec<String> = gate_failures
            .iter()
            .map(|(code, msg)| format!("[{code}] {msg}"))
            .collect();
        let diagnostics: Vec<serde_json::Value> = gate_failures
            .iter()
            .map(|(code, msg)| {
                serde_json::json!({
                    "severity": "error",
                    "code": code,
                    "message": msg,
                })
            })
            .collect();
        let summary = format!(
            "source failed bake gate(s); refusing Lean export ({}): {}",
            primary_code,
            errors.join("; ")
        );
        if cfg.is_json() {
            cfg.print_json(&serde_json::json!({
                "ok": false,
                "verified": false,
                "to": "lean",
                "code": primary_code,
                "exit_code": exit_code,
                "errors": errors,
                "diagnostics": diagnostics,
                "error": summary,
            }));
        } else {
            emit_io_error(&loaded.path, &summary, cfg);
        }
        return exit_code;
    }
    let prover_cfg = ProverConfig {
        strict_l3: loaded.ir.level == Level::L3,
        ..ProverConfig::default()
    };
    let prover_report = prove_ir(&loaded.ir, &prover_cfg);
    let prover_has_error = prover_report
        .diagnostics
        .iter()
        .any(|d| d.severity == proofoven_ir::Severity::Error);
    let prover_failing = matches!(
        prover_report.verdict,
        proofoven_ir::OvenVerdict::Burnt
            | proofoven_ir::OvenVerdict::BurntWeak
            | proofoven_ir::OvenVerdict::Raw
            | proofoven_ir::OvenVerdict::Underbaked
    ) || prover_has_error;
    if prover_failing {
        let code = prover_report.verdict.exit_code(false);
        let exit_code = if code == 0 {
            proofoven_ir::OvenVerdict::Underbaked.exit_code(false)
        } else {
            code
        };
        if cfg.is_json() {
            cfg.print_json(&serde_json::json!({
                "ok": false,
                "to": "lean",
                "verdict": prover_report.verdict,
                "exit_code": exit_code,
                "diagnostics": prover_report.diagnostics,
                "error": format!(
                    "proof failed ({:?}); refusing to report ok for Lean export",
                    prover_report.verdict
                ),
            }));
        } else {
            emit_io_error(
                &loaded.path,
                &format!(
                    "proof failed ({:?}); refusing to emit passing Lean certificate",
                    prover_report.verdict
                ),
                cfg,
            );
        }
        return exit_code;
    }
    let lean = emit_lean_certificate(&loaded.ir, &prover_report);

    let mut verified_res = None;
    if verify_lean {
        let lean_root = match find_lean_root(None) {
            Some(r) => r,
            None => {
                emit_io_error("cook", "could not locate `lean/` directory for --verify", cfg);
                return 5;
            }
        };
        match verify_with_lean(&loaded.ir, &prover_report, &lean_root) {
            Ok(res) => {
                if !res.verified || !res.axiom_audit_clean {
                    emit_io_error(
                        &loaded.path,
                        &format!("Lean 4 verification failed:\n{}", res.stderr),
                        cfg,
                    );
                    return 5;
                }
                verified_res = Some(res);
            }
            Err(e) => {
                emit_io_error(&loaded.path, &e, cfg);
                return 5;
            }
        }
    }

    let manifest_lean_out = if out_dir.is_none() {
        crate::kitchen::discover_kitchen(None, None)
            .ok()
            .flatten()
            .and_then(|k| {
                k.manifest
                    .cook
                    .lean
                    .as_ref()
                    .and_then(|l| l.out_dir.as_ref())
                    .map(|d| crate::kitchen::resolve_dir_against_manifest(d, Some(&k.dir)))
            })
    } else {
        None
    };
    let effective_out = out_dir.or(manifest_lean_out.as_deref());

    if let Some(dir) = effective_out {
        if let Err(e) = fs::create_dir_all(dir) {
            emit_io_error(
                &dir.display().to_string(),
                &format!("failed to create output dir: {e}"),
                cfg,
            );
            return 1;
        }
        let p = dir.join(format!("{stem}.lean"));
        if let Err(e) = fs::write(&p, &lean) {
            emit_io_error(&p.display().to_string(), &e.to_string(), cfg);
            return 1;
        }
        if cfg.is_json() {
            cfg.print_json(&serde_json::json!({
                "ok": true,
                "to": "lean",
                "written": [p.display().to_string()],
                "verified": verified_res.as_ref().map(|r| r.verified),
                "axioms_used": verified_res.as_ref().map(|r| &r.axioms_used),
            }));
        } else {
            println!("→ {}", p.display());
        }
    } else if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": true,
            "to": "lean",
            "lean": lean,
            "verified": verified_res.as_ref().map(|r| r.verified),
            "axioms_used": verified_res.as_ref().map(|r| &r.axioms_used),
        }));
    } else {
        print!("{lean}");
    }
    0
}

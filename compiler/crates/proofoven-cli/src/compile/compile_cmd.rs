use super::derived::collect_derived_source;
use crate::common::{
    dedup_diagnostics, effect_label, emit_io_error, level_name, parse_and_lower_file, short_digest,
};
use crate::render::{render_card, render_diagnostics, RenderConfig};
use crate::sarif::build_sarif;
use proofoven_cryptanalysis::plugin_registry::DetectorRegistry;
use proofoven_ir::{OvenVerdict, Severity, TypedIr};
use proofoven_lean_bridge::emit_lean_certificate;
use proofoven_prover::{prove_ir, ProverConfig};
use proofoven_syntax::Level;
use std::fs;
use std::path::{Path, PathBuf};

pub fn render_lean_module(ir: &TypedIr) -> String {
    let prover_cfg = ProverConfig {
        strict_l3: ir.level == Level::L3,
        ..ProverConfig::default()
    };
    let prover_report = prove_ir(ir, &prover_cfg);
    emit_lean_certificate(ir, &prover_report)
}

pub fn cmd_compile(
    file: &Path,
    emit: Option<&str>,
    out_dir: Option<&Path>,
    show_derived: bool,
    cfg: &RenderConfig,
) -> i32 {
    let loaded = match parse_and_lower_file(file, cfg) {
        Ok(l) => l,
        Err(code) => return code,
    };

    let ir = &loaded.ir;
    let derived_items: Vec<(String, String, String)> = if show_derived {
        collect_derived_source(&loaded.ast)
    } else {
        Vec::new()
    };
    let diagnostics = dedup_diagnostics(
        loaded
            .diagnostics
            .into_iter()
            .chain(DetectorRegistry::validate_oven_plugins(&loaded.ast))
            .collect(),
    );
    let error_count = diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .count();
    let warn_count = diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Warning)
        .count();
    let has_burnt = diagnostics
        .iter()
        .any(|d| d.severity == Severity::Error && d.verdict_impact == OvenVerdict::Burnt);
    let has_burnt_weak = diagnostics
        .iter()
        .any(|d| d.severity == Severity::Error && d.verdict_impact == OvenVerdict::BurntWeak);

    let mut emitted_paths = Vec::new();
    let stem = file
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("module");

    if let Some(emit_kind) = emit {
        let target_dir = out_dir
            .map(PathBuf::from)
            .unwrap_or_else(|| PathBuf::from("target/oven"));
        if let Err(e) = fs::create_dir_all(&target_dir) {
            emit_io_error(
                &target_dir.display().to_string(),
                &format!("failed to create output dir: {e}"),
                cfg,
            );
            return 1;
        }
        let ek = emit_kind.to_ascii_lowercase();
        if ek == "ir" || ek == "all" {
            let ir_path = target_dir.join(format!("{stem}.ovenir.json"));
            match serde_json::to_string_pretty(ir) {
                Ok(json) => {
                    if let Err(e) = fs::write(&ir_path, json) {
                        emit_io_error(&ir_path.display().to_string(), &e.to_string(), cfg);
                        return 1;
                    }
                    emitted_paths.push(ir_path.display().to_string());
                }
                Err(e) => {
                    emit_io_error(&ir_path.display().to_string(), &e.to_string(), cfg);
                    return 1;
                }
            }
        }
        if ek == "lean" || ek == "all" {
            let lean_path = target_dir.join(format!("{stem}.lean"));
            if let Err(e) = fs::write(&lean_path, render_lean_module(ir)) {
                emit_io_error(&lean_path.display().to_string(), &e.to_string(), cfg);
                return 1;
            }
            emitted_paths.push(lean_path.display().to_string());
        }
        if ek != "ir" && ek != "lean" && ek != "all" {
            emit_io_error(
                emit_kind,
                "invalid --emit value (expected ir|lean|all)",
                cfg,
            );
            return 1;
        }
    }

    let (verdict, exit_code) = if error_count == 0 {
        (None, 0)
    } else if has_burnt {
        (Some(OvenVerdict::Burnt), 5)
    } else if has_burnt_weak {
        (Some(OvenVerdict::BurntWeak), 4)
    } else {
        (Some(OvenVerdict::Raw), 1)
    };
    let ok = exit_code == 0;
    let status_label = if ok { "Ok" } else { "Error" };

    if cfg.is_sarif() {
        cfg.print_json(&build_sarif("compile", &loaded.path, &loaded.source, &diagnostics));
        return exit_code;
    }

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": ok,
            "status": status_label,
            "verdict": verdict,
            "exit_code": exit_code,
            "file": loaded.path,
            "level": level_name(ir.level),
            "elapsed_ms": loaded.elapsed_ms,
            "blake3_digest": ir.blake3_digest,
            "proof_pure_digest": ir.proof_pure_digest,
            "counts": {
                "bitword": ir.bitword_items.len(),
                "alglatq": ir.alglatq_items.len(),
                "proto": ir.proto_items.len(),
                "zktx": ir.zktx_items.len(),
                "theorem": ir.theorem_items.len(),
                "stripped_non_semantic": ir.stripped_non_semantic_count,
            },
            "effects": ir.effects.iter().map(effect_label).collect::<Vec<_>>(),
            "bigo_estimates": ir.bigo_estimates,
            "diagnostics": diagnostics,
            "emitted": emitted_paths,
            "derived": derived_items.iter().map(|(target, wrt, source)| serde_json::json!({
                "target": target,
                "wrt": wrt,
                "source": source,
            })).collect::<Vec<_>>(),
        }));
        return exit_code;
    }

    let status = if ok {
        format!(
            "{} (0 errors, {} warnings)",
            cfg.emerald("✓ COMPILED"),
            warn_count
        )
    } else {
        format!(
            "{} ({} error(s), {} warnings · {})",
            cfg.bright_red("✗ FAILED"),
            error_count,
            warn_count,
            verdict.map(|v| v.label()).unwrap_or("Error")
        )
    };

    let header = vec![
        format!("Source      {}", cfg.bold(&loaded.path)),
        format!(
            "BLAKE3      {}  (short: {})",
            cfg.cyan(&ir.blake3_digest),
            short_digest(&ir.blake3_digest)
        ),
        format!(
            "Proof-Pure  {}  (short: {})",
            cfg.dim(&ir.proof_pure_digest),
            short_digest(&ir.proof_pure_digest)
        ),
        format!("Status      {status}"),
    ];

    let effects_str = if ir.effects.is_empty() {
        "Pure".to_string()
    } else {
        ir.effects
            .iter()
            .map(effect_label)
            .collect::<Vec<_>>()
            .join(", ")
    };
    let bigo_str = if ir.bigo_estimates.is_empty() {
        "none inferred".to_string()
    } else {
        ir.bigo_estimates
            .iter()
            .take(4)
            .map(|b| format!("{}: {}", b.target, b.time))
            .collect::<Vec<_>>()
            .join(" · ")
    };

    let summary = vec![
        cfg.bold("Stratified TypedIR Summary"),
        format!(
            "  • BitWordIR : {:>2} item(s)",
            ir.bitword_items.len()
        ),
        format!(
            "  • AlgLatQIR : {:>2} item(s)",
            ir.alglatq_items.len()
        ),
        format!(
            "  • ProtoIR   : {:>2} protocol(s)",
            ir.proto_items.len()
        ),
        format!(
            "  • ZkTx      : {:>2} transaction(s)",
            ir.zktx_items.len()
        ),
        format!(
            "  • Theorems  : {:>2} theorem(s) / lemma(s)",
            ir.theorem_items.len()
        ),
        format!("  • Effects   : {effects_str}"),
        format!("  • Big-O     : {bigo_str}"),
        format!(
            "  • Stripped  : {} non-semantic item(s)",
            ir.stripped_non_semantic_count
        ),
    ];

    let mut sections = vec![header, summary];

    if !diagnostics.is_empty() && (!cfg.quiet || !ok) {
        let mut dsec = vec![cfg.bold("Diagnostics")];
        dsec.extend(render_diagnostics(
            &loaded.path,
            &loaded.source,
            &diagnostics,
            cfg,
        ));
        sections.push(dsec);
    }

    if show_derived {
        let mut dsec = vec![cfg.bold("Derived Inverses (Tier C)")];
        if derived_items.is_empty() {
            dsec.push(format!("  {}", cfg.dim("(no Tier C inverse usages found)")));
        } else {
            for (target, wrt, source) in &derived_items {
                dsec.push(format!(
                    "  • {} (wrt = {})",
                    cfg.cyan(target),
                    wrt
                ));
                for line in source.lines() {
                    dsec.push(format!("    {line}"));
                }
            }
        }
        sections.push(dsec);
    }

    if !emitted_paths.is_empty() {
        let mut esec = vec![cfg.bold("Emitted Artifacts")];
        for p in &emitted_paths {
            esec.push(format!("  → {p}"));
        }
        sections.push(esec);
    }

    let badge = format!("[{} · {:.1}ms]", level_name(ir.level), loaded.elapsed_ms);
    let accent = if ok {
        (52, 211, 153)
    } else {
        (255, 85, 85)
    };
    print!(
        "{}",
        render_card("ProofOven Compile", &badge, &sections, cfg, Some(accent))
    );
    exit_code
}

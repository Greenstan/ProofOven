use super::engine::resolve_source_full;
use super::materialize::materialize_resolved_source;
use super::types::ResolvedStubJson;
use crate::common::{emit_io_error, read_source_file};
use crate::render::{render_card, RenderConfig};
use proofoven_ir::ResolveOutcome;
use std::fs;
use std::path::Path;

/// Format resolved entries for rendering in `oven resolve` or `oven bake --suggest-primitives`.
pub fn format_resolve_sections(
    entries: &[ResolvedStubJson],
    cfg: &RenderConfig,
) -> Vec<Vec<String>> {
    let mut sections = Vec::new();
    for entry in entries {
        let mut lines = Vec::new();
        let kind_lbl = entry
            .query
            .kind
            .map(|k| format!(" : {}", k.label()))
            .unwrap_or_default();
        lines.push(format!(
            "{}  {}{kind_lbl}",
            cfg.bold("Stub"),
            cfg.cyan(&entry.stub_name)
        ));

        match &entry.outcome {
            ResolveOutcome::Resolved { candidates } => {
                lines.push(format!(
                    "  Status     {}",
                    cfg.emerald(&format!("✓ {} candidate(s) matched", candidates.len()))
                ));
                for cand in candidates.iter().take(5) {
                    let badge = if cand.is_combinator {
                        "combinator"
                    } else if cand.runtime_backed {
                        "runtime-backed"
                    } else {
                        "metadata-only"
                    };
                    let qbits = if cand.quantum_bits == u16::MAX {
                        "∞".to_string()
                    } else {
                        cand.quantum_bits.to_string()
                    };
                    let cbits = if cand.classical_bits == u16::MAX {
                        "∞".to_string()
                    } else {
                        cand.classical_bits.to_string()
                    };
                    let sh_suffix = match &cand.self_hosted_module {
                        Some(m) => format!(" | self-hosted (uncertified): {m}"),
                        None => String::new(),
                    };
                    lines.push(format!(
                        "  #{} {} [{} | {badge}{sh_suffix} | classical={}b, quantum={}b, tier={}]",
                        cand.rank,
                        cfg.bold(&cand.name),
                        cand.kind.label(),
                        cbits,
                        qbits,
                        cand.perf_tier
                    ));
                    for note in &cand.tradeoff_notes {
                        lines.push(format!("      • {note}"));
                    }
                    if !cand.is_combinator && !cand.runtime_backed {
                        lines.push(format!(
                            "      {}",
                            cfg.amber("⚠ warning: metadata-only primitive (no executable proofoven-eval backend)")
                        ));
                    }
                }
                if let Some(ref flag) = entry.using_flag {
                    lines.push(format!("  Bind Flag  {}", cfg.cyan(flag)));
                }
            }
            ResolveOutcome::Impossible {
                code,
                theorem_ref,
                reason,
            } => {
                lines.push(format!(
                    "  Status     {} ({})",
                    cfg.crimson("✗ THEORETICALLY IMPOSSIBLE"),
                    cfg.crimson(code)
                ));
                lines.push(format!("  Theorem    {theorem_ref}"));
                lines.push(format!("  Reason     {reason}"));
            }
            ResolveOutcome::LegacyOnly {
                code,
                legacy_candidates,
                reason,
            } => {
                lines.push(format!(
                    "  Status     {} ({})",
                    cfg.amber("⚠ LEGACY / BROKEN PRIMITIVES ONLY"),
                    cfg.amber(code)
                ));
                lines.push(format!("  Reason     {reason}"));
                for cand in legacy_candidates.iter().take(5) {
                    lines.push(format!(
                        "  [legacy #{}] {} ({:?})",
                        cand.rank, cand.name, cand.status
                    ));
                }
            }
            ResolveOutcome::NoMatch {
                code,
                minimal_unsat_subset,
                rejected_near_misses,
                reason,
            } => {
                lines.push(format!(
                    "  Status     {} ({})",
                    cfg.amber("◌ NO CATALOG MATCH"),
                    cfg.amber(code)
                ));
                lines.push(format!("  Reason     {reason}"));
                if !minimal_unsat_subset.is_empty() {
                    lines.push(format!(
                        "  Exact MUS  [{}]",
                        minimal_unsat_subset.join(", ")
                    ));
                }
                if !rejected_near_misses.is_empty() {
                    lines.push("  Near-Misses:".to_string());
                    for nm in rejected_near_misses.iter().take(5) {
                        lines.push(format!(
                            "    ✗ {} — failed: {}",
                            nm.name,
                            nm.failed_constraints.join("; ")
                        ));
                    }
                }
            }
        }

        if !entry.law_rejections.is_empty() {
            lines.push(cfg.amber(&format!(
                "  Behavioral Law Rejections ({}):",
                entry.law_rejections.len()
            )));
            for rej in &entry.law_rejections {
                let inputs_str: Vec<String> = rej
                    .inputs
                    .iter()
                    .map(|(k, v)| format!("{k}={v}"))
                    .collect();
                lines.push(format!(
                    "    ✗ {} failed `law {}` (trial #{}): {}{}",
                    rej.candidate,
                    rej.law_name,
                    rej.trial,
                    rej.reason,
                    if inputs_str.is_empty() {
                        String::new()
                    } else {
                        format!(" [inputs: {}]", inputs_str.join(", "))
                    }
                ));
            }
        }

        sections.push(lines);
    }
    sections
}

/// CLI entrypoint for `oven resolve <file.oven> [--emit-using] [--write] [--allow-legacy] [--quantum]`.
/// JSON output is selected with the global `--format json` flag.
pub fn cmd_resolve(
    file: &Path,
    emit_using_only: bool,
    write_in_place: bool,
    allow_legacy: bool,
    quantum: bool,
    cfg: &RenderConfig,
) -> i32 {
    let (display, source) = match read_source_file(file) {
        Ok(x) => x,
        Err(msg) => {
            emit_io_error(&file.display().to_string(), &msg, cfg);
            return 1;
        }
    };

    let full = resolve_source_full(&source, allow_legacy, quantum, false, false, false);
    if let Some(ref err) = full.json.error {
        if cfg.is_json() {
            let text = serde_json::to_string(&full.json)
                .unwrap_or_else(|e| format!(r#"{{"ok":false,"error":"{e}"}}"#));
            println!("{text}");
        } else {
            emit_io_error(&display, err, cfg);
        }
        return 1;
    }

    if write_in_place {
        if !full.json.ok {
            if cfg.is_json() {
                let text = serde_json::to_string(&full.json)
                    .unwrap_or_else(|e| format!(r#"{{"ok":false,"error":"{e}"}}"#));
                println!("{text}");
            } else {
                emit_io_error(
                    &display,
                    "cannot --write while one or more stubs failed to resolve",
                    cfg,
                );
            }
            return 1;
        }
        match materialize_resolved_source(&source, &full.spans) {
            Ok((updated, bindings)) => {
                if let Err(e) = fs::write(file, &updated) {
                    emit_io_error(&display, &format!("failed writing `{display}`: {e}"), cfg);
                    return 1;
                }
                if !cfg.is_json() && !emit_using_only && !cfg.quiet {
                    for (stub_name, cand_name) in &bindings {
                        eprintln!(
                            "[resolve --write] Materialized stub `{stub_name}` -> `{cand_name}` in `{display}`"
                        );
                    }
                }
            }
            Err(e) => {
                emit_io_error(&display, &e, cfg);
                return 1;
            }
        }
    }

    let exit_code = if full.json.ok { 0 } else { 1 };

    // Byte-identical JSON parity with `proofoven_wasm::resolve`!
    if cfg.is_json() {
        let text = serde_json::to_string(&full.json)
            .unwrap_or_else(|e| format!(r#"{{"ok":false,"error":"{e}"}}"#));
        println!("{text}");
        return exit_code;
    }

    if emit_using_only {
        if !full.json.emit_using.is_empty() {
            println!("{}", full.json.emit_using.join(" "));
        }
        return exit_code;
    }

    let mut sections = vec![vec![
        format!(
            "Target  {}  ·  Level: {}  ·  Stubs: {}",
            cfg.bold(&display),
            full.json.level,
            full.json.entries.len()
        ),
        format!(
            "Flags   allow_legacy={}  ·  quantum={}{}",
            allow_legacy,
            quantum,
            if write_in_place { "  ·  written=true" } else { "" }
        ),
    ]];

    if full.json.entries.is_empty() {
        sections.push(vec![
            "No constrained `stub` declarations found in this file.".to_string(),
        ]);
    } else {
        sections.extend(format_resolve_sections(&full.json.entries, cfg));
    }

    let (badge, border) = if full.json.ok {
        (cfg.emerald("✓ RESOLVED"), (52, 211, 153))
    } else if full
        .json
        .diagnostics
        .iter()
        .any(|d| d.code == "E_RESOLVE_IMPOSSIBLE_SPEC")
    {
        (cfg.crimson("✗ IMPOSSIBLE"), (239, 68, 68))
    } else {
        (cfg.amber("◌ UNRESOLVED"), (245, 194, 66))
    };

    print!(
        "{}",
        render_card(
            "ProofOven Pillar 6.6 Primitive Resolver",
            &badge,
            &sections,
            cfg,
            Some(border),
        )
    );
    exit_code
}

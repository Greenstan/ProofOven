use super::redact::redact_eval_report;
use super::types::{is_hard_static_error, write_trace_jsonl, EvalOverrides};
use crate::common::{
    apply_eval_overrides, build_eval_options, dedup_diagnostics, emit_io_error, parse_file_only,
};
use crate::render::{render_card, render_diagnostics, render_party_views, RenderConfig};
use proofoven_eval::{roast_file, Value};
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict};
use std::path::Path;
use std::time::Instant;

#[allow(clippy::too_many_arguments)]
pub fn cmd_roast(
    file: &Path,
    using: &[String],
    device: &str,
    seed: Option<&str>,
    save_trace: Option<&Path>,
    overrides: &EvalOverrides<'_>,
    cfg: &RenderConfig,
) -> i32 {
    let start = Instant::now();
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
                "roast",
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
    let mut effective_using: Vec<String> = using.to_vec();
    let mut auto_wiring = None;
    if overrides.auto_resolve {
        let level = ast
            .items
            .iter()
            .find_map(|d| match d.node {
                proofoven_syntax::TopDecl::Level(lvl) => Some(lvl),
                _ => None,
            })
            .unwrap_or(proofoven_syntax::Level::L1);
        let wiring = crate::resolve::run_auto_resolve(&ast, level, false, false, true, using);
        if !wiring.diagnostics.is_empty() {
            let msg = wiring
                .diagnostics
                .iter()
                .map(|d| format!("[{}] {}", d.code, d.message))
                .collect::<Vec<_>>()
                .join("; ");
            emit_io_error(&display, &msg, cfg);
            return 1;
        }
        effective_using.extend(wiring.using_args.iter().cloned());
        if !cfg.is_json() && !cfg.quiet {
            for line in &wiring.banner_lines {
                eprintln!("{line}");
            }
        }
        auto_wiring = Some(wiring);
    }
    let mut opts = match build_eval_options(seed, device, &effective_using) {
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
    let used_os_entropy = opts.seed_bytes.is_some();
    let used_device = opts.device.clone();

    let mut report = match roast_file(&ast, opts) {
        Ok(r) => r,
        Err(e) => {
            emit_io_error(&display, &e, cfg);
            return 1;
        }
    };
    if overrides.redact_secrets {
        redact_eval_report(&mut report, &ast);
    }
    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;

    if let Some(tp) = save_trace
        && let Err(e) = write_trace_jsonl(
            tp,
            &report.trace,
            &report.party_views,
            Some(&display),
            Some(used_seed),
        )
    {
        emit_io_error(&tp.display().to_string(), &e, cfg);
        return 1;
    }

    if cfg.is_sarif() {
        cfg.print_json(&crate::sarif::build_sarif("roast", &display, &source, &[]));
        return 0;
    }

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": true,
            "file": display,
            "seed": format!("0x{used_seed:016x}"),
            "seed_source": if used_os_entropy { "os" } else { "deterministic" },
            "device": used_device,
            "elapsed_ms": elapsed_ms,
            "op_count": report.op_count,
            "last_value": report.last_value.to_display_string(),
            "prints": report.prints,
            "logs": report.logs,
            "warnings": report.warnings,
            "party_views": report.party_views,
            "trace_events": report.trace.len(),
            "trace_saved_to": save_trace.map(|p| p.display().to_string()),
            "auto_resolved": auto_wiring.as_ref().map(|w| &w.bindings),
        }));
        return 0;
    }

    let seed_label = if used_os_entropy {
        format!("os-entropy 256-bit (0x{used_seed:016x})")
    } else {
        format!("deterministic 0x{used_seed:016x}")
    };
    let mut sections = vec![vec![
        format!(
            "{}    {}  (seed: {seed_label}, device: {used_device})",
            cfg.dim("File"),
            cfg.bold(&display)
        ),
        format!(
            "{}   {} ops · {:.2}ms · {} trace event(s)",
            cfg.dim("Stats"),
            report.op_count,
            elapsed_ms,
            report.trace.len()
        ),
    ]];
    if let Some(ref w) = auto_wiring
        && !w.banner_lines.is_empty()
    {
        let mut asec = vec![cfg.cyan("Auto-Resolved Stub Bindings (Pillar 6.6)")];
        for b in &w.banner_lines {
            asec.push(format!("  {b}"));
        }
        sections.push(asec);
    }

    if !report.warnings.is_empty() {
        let mut wsec = vec![cfg.amber("Warnings")];
        for w in &report.warnings {
            wsec.push(format!("  ⚠ {w}"));
        }
        sections.push(wsec);
    }

    if !report.prints.is_empty() || !report.logs.is_empty() {
        let mut osec = vec![cfg.bold("Output")];
        for line in &report.prints {
            osec.push(line.clone());
        }
        for line in &report.logs {
            osec.push(format!("{} {line}", cfg.dim("[log]")));
        }
        sections.push(osec);
    }

    if !report.party_views.is_empty() {
        let mut psec = vec![cfg.bold("Party Views")];
        psec.extend(
            render_party_views(&report.party_views, cfg)
                .lines()
                .map(|l| l.to_string()),
        );
        sections.push(psec);
    }

    if report.last_value != Value::Unit {
        sections.push(vec![format!(
            "{}  {}",
            cfg.dim("Result"),
            cfg.emerald(&report.last_value.to_display_string())
        )]);
    }

    if let Some(tp) = save_trace {
        sections.push(vec![format!(
            "{}   saved {} event(s) → {}",
            cfg.dim("Trace"),
            report.trace.len(),
            tp.display()
        )]);
    }

    print!(
        "{}",
        render_card(
            "ProofOven Roast",
            &format!("[{:.1}ms]", elapsed_ms),
            &sections,
            cfg,
            Some((245, 180, 65))
        )
    );
    0
}

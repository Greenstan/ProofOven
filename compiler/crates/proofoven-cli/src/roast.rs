use crate::common::{
    apply_eval_overrides, build_eval_options, emit_io_error, parse_file_only,
};
use crate::kitchen::ResolvedConfig;
use crate::render::{
    render_bench_table, render_card, render_party_views, render_test_table, render_trace_table,
    RenderConfig,
};
use crate::tui::{run_trace_tui, TraceTuiApp};
use proofoven_eval::{
    eval_expr, roast_file, run_benches, run_sweep, run_tests, TraceEvent, Value,
};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

pub struct EvalOverrides<'a> {
    pub scenario: Option<&'a str>,
    pub inputs: &'a [String],
    pub gen_override: Option<&'a str>,
    pub random_inputs: bool,
    pub redact_secrets: bool,
    pub resolved: &'a ResolvedConfig,
    pub manifest_dir: Option<&'a Path>,
}

/// Write a deterministic, replayable trace JSONL (schema v2).
///
/// Line kinds:
/// - `meta`: `{ "record": "meta", "version": 2, "file": ..., "seed": ..., "events": N, "party_views": M }`
/// - `event`: the `TraceEvent` fields flattened with `"record": "event", "version": 2`
/// - `party_view`: `{ "record": "party_view", "version": 2, "view": PartyView }`
///
/// Older readers that expect one raw `TraceEvent` per line are still accepted by
/// `proofoven_cryptanalysis::targeted_oven::parse_trace_jsonl`, which also reads
/// legacy v1 event-only files.
fn write_trace_jsonl(
    path: &Path,
    trace: &[TraceEvent],
    views: &std::collections::BTreeMap<String, proofoven_eval::PartyView>,
    file_label: Option<&str>,
    seed: Option<u64>,
) -> Result<(), String> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create dir `{}`: {e}", parent.display()))?;
    }
    let mut buf = String::new();
    let meta = serde_json::json!({
        "record": "meta",
        "version": 2,
        "file": file_label,
        "seed": seed.map(|s| format!("0x{s:016x}")),
        "events": trace.len(),
        "party_views": views.len(),
    });
    buf.push_str(&serde_json::to_string(&meta).map_err(|e| format!("failed to serialize trace meta: {e}"))?);
    buf.push('\n');
    for ev in trace {
        let mut value = serde_json::to_value(ev)
            .map_err(|e| format!("failed to serialize trace event: {e}"))?;
        if let Some(obj) = value.as_object_mut() {
            obj.insert("record".to_string(), serde_json::Value::String("event".to_string()));
            obj.insert("version".to_string(), serde_json::Value::from(2));
        }
        buf.push_str(
            &serde_json::to_string(&value)
                .map_err(|e| format!("failed to serialize trace event: {e}"))?,
        );
        buf.push('\n');
    }
    for view in views.values() {
        let value = serde_json::json!({
            "record": "party_view",
            "version": 2,
            "view": view,
        });
        buf.push_str(
            &serde_json::to_string(&value)
                .map_err(|e| format!("failed to serialize party view: {e}"))?,
        );
        buf.push('\n');
    }
    fs::write(path, buf).map_err(|e| format!("failed to write trace `{}`: {e}", path.display()))
}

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
    let (display, _source, ast) = match parse_file_only(file, cfg) {
        Ok(x) => x,
        Err(code) => return code,
    };
    let mut opts = match build_eval_options(seed, device, using) {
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
    let used_seed = opts.seed;
    let used_os_entropy = opts.seed_bytes.is_some();
    let used_device = opts.device.clone();

    let report = match roast_file(&ast, opts) {
        Ok(r) => r,
        Err(e) => {
            emit_io_error(&display, &e, cfg);
            return 1;
        }
    };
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
        }));
        return 0;
    }

    let seed_label = if used_os_entropy {
        format!("os-entropy 256-bit (0x{used_seed:016x})")
    } else {
        format!("0x{used_seed:016x}")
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

pub fn cmd_eval(
    args: &[String],
    using: &[String],
    seed: Option<&str>,
    device: &str,
    cfg: &RenderConfig,
) -> i32 {
    let (file_opt, expr_str) = match args {
        [expr] => (None, expr.as_str()),
        [file, expr] => (Some(PathBuf::from(file)), expr.as_str()),
        _ => {
            emit_io_error(
                "eval",
                "usage: oven eval [<file.oven>] <expr>",
                cfg,
            );
            return 1;
        }
    };

    let loaded_ast = if let Some(ref path) = file_opt {
        match parse_file_only(path, cfg) {
            Ok((_display, _src, ast)) => Some(ast),
            Err(code) => return code,
        }
    } else {
        None
    };

    let expr = match proofoven_syntax::parse_expr(expr_str) {
        Ok(e) => e,
        Err(errs) => {
            crate::common::emit_parse_errors("<eval>", expr_str, &errs, cfg);
            return 1;
        }
    };

    let opts = match build_eval_options(seed, device, using) {
        Ok(o) => o,
        Err(e) => {
            emit_io_error("<eval>", &e, cfg);
            return 1;
        }
    };

    let report = match eval_expr(loaded_ast.as_ref(), &expr, opts) {
        Ok(r) => r,
        Err(e) => {
            emit_io_error("<eval>", &e, cfg);
            return 1;
        }
    };

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": true,
            "file": file_opt.as_ref().map(|p| p.display().to_string()),
            "expr": expr_str,
            "type": report.last_value.type_name(),
            "value": report.last_value.to_display_string(),
            "prints": report.prints,
            "logs": report.logs,
            "warnings": report.warnings,
            "op_count": report.op_count,
        }));
        return 0;
    }

    for p in &report.prints {
        println!("{p}");
    }
    if cfg.verbose {
        for l in &report.logs {
            eprintln!("{} {l}", cfg.dim("[log]"));
        }
        for w in &report.warnings {
            eprintln!("{} {w}", cfg.amber("warning:"));
        }
    }
    println!("{}", report.last_value.to_display_string());
    0
}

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
    let (display, _source, ast) = match parse_file_only(file, cfg) {
        Ok(x) => x,
        Err(code) => return code,
    };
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
    let used_seed = opts.seed;

    let report = match run_sweep(&ast, parsed_expr.as_ref(), runs, opts) {
        Ok(r) => r,
        Err(e) => {
            emit_io_error(&display, &e, cfg);
            return 1;
        }
    };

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
        format!("File        {}  (seed: 0x{used_seed:016x})", cfg.bold(&display)),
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

#[derive(Debug, Clone)]
enum TraceBreakpoint {
    Abort,
    Oracle(String),
    NonceReuse,
    Round(u64),
}

fn parse_break_on(spec: &str) -> Result<TraceBreakpoint, String> {
    let trimmed = spec.trim();
    let lower = trimmed.to_ascii_lowercase();
    if lower == "abort" {
        return Ok(TraceBreakpoint::Abort);
    }
    if lower == "nonce_reuse" || lower == "nonce-reuse" {
        return Ok(TraceBreakpoint::NonceReuse);
    }
    if let Some(rest) = trimmed
        .strip_prefix("oracle:")
        .or_else(|| trimmed.strip_prefix("ORACLE:"))
    {
        return Ok(TraceBreakpoint::Oracle(rest.trim().to_string()));
    }
    if let Some(rest) = trimmed
        .strip_prefix("round:")
        .or_else(|| trimmed.strip_prefix("ROUND:"))
    {
        let r = rest
            .trim()
            .parse::<u64>()
            .map_err(|e| format!("invalid round number in `--break-on {spec}`: {e}"))?;
        return Ok(TraceBreakpoint::Round(r));
    }
    Err(format!(
        "invalid --break-on `{spec}` (expected abort | oracle:<name> | nonce_reuse | round:<r>)"
    ))
}

fn collect_breakpoint_hits(trace: &[TraceEvent], bp: &TraceBreakpoint) -> Vec<TraceEvent> {
    match bp {
        TraceBreakpoint::Abort => trace
            .iter()
            .filter(|ev| {
                ev.kind.eq_ignore_ascii_case("abort")
                    || ev.detail.to_ascii_lowercase().contains("abort")
            })
            .cloned()
            .collect(),
        TraceBreakpoint::Oracle(name) => {
            let name_lower = name.to_ascii_lowercase();
            trace
                .iter()
                .filter(|ev| {
                    let k = ev.kind.to_ascii_lowercase();
                    let is_oracle = k.contains("oracle") || k == "ro" || k.starts_with("ro_");
                    if !is_oracle {
                        return false;
                    }
                    if name_lower.is_empty() || name_lower == "*" {
                        true
                    } else {
                        ev.detail.to_ascii_lowercase().contains(&name_lower)
                    }
                })
                .cloned()
                .collect()
        }
        TraceBreakpoint::NonceReuse => {
            let mut seen_nonces = std::collections::HashSet::new();
            let mut hits = Vec::new();
            for ev in trace {
                let k = ev.kind.to_ascii_lowercase();
                let d_lower = ev.detail.to_ascii_lowercase();
                if d_lower.contains("nonce_reuse") {
                    hits.push(ev.clone());
                    continue;
                }
                if k == "sample" || k == "coin" || d_lower.contains("nonce") {
                    let val_key = ev
                        .detail
                        .split_once('=')
                        .map(|(_, rhs)| rhs.trim().to_string())
                        .unwrap_or_else(|| ev.detail.clone());
                    if !seen_nonces.insert(val_key) {
                        hits.push(ev.clone());
                    }
                }
            }
            hits
        }
        TraceBreakpoint::Round(r) => trace
            .iter()
            .filter(|ev| ev.round == *r)
            .cloned()
            .collect(),
    }
}

#[allow(clippy::too_many_arguments)]
pub fn cmd_trace(
    file: &Path,
    using: &[String],
    device: &str,
    seed: Option<&str>,
    save_trace: Option<&Path>,
    tui: bool,
    break_on: Option<&str>,
    resolved: &ResolvedConfig,
    manifest_dir: Option<&Path>,
    cfg: &RenderConfig,
) -> i32 {
    let parsed_bp = match break_on {
        Some(spec) => match parse_break_on(spec) {
            Ok(bp) => Some(bp),
            Err(e) => {
                emit_io_error("trace", &e, cfg);
                return 1;
            }
        },
        None => None,
    };

    let (display, _source, ast) = match parse_file_only(file, cfg) {
        Ok(x) => x,
        Err(code) => return code,
    };
    let mut opts = match build_eval_options(seed, device, using) {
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
    let used_seed = opts.seed;
    let report = match roast_file(&ast, opts) {
        Ok(r) => r,
        Err(e) => {
            emit_io_error(&display, &e, cfg);
            return 1;
        }
    };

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

    let breakpoint_hits = parsed_bp
        .as_ref()
        .map(|bp| collect_breakpoint_hits(&report.trace, bp))
        .unwrap_or_default();

    if tui && !cfg.is_json() {
        let mut app = TraceTuiApp::new(&display, report.trace, &report.party_views);
        return match run_trace_tui(&mut app) {
            Ok(()) => 0,
            Err(e) => {
                emit_io_error(&display, &format!("TUI error: {e}"), cfg);
                1
            }
        };
    }

    if cfg.is_json() {
        cfg.print_json(&serde_json::json!({
            "ok": true,
            "file": display,
            "break_on": break_on,
            "breakpoint_hit_count": breakpoint_hits.len(),
            "breakpoint_hits": breakpoint_hits,
            "trace": report.trace,
            "party_views": report.party_views,
            "trace_saved_to": save_trace.map(|p| p.display().to_string()),
        }));
        return 0;
    }

    let mut header = vec![format!(
        "File  {}  ·  {} trace event(s) · {} party view(s)",
        cfg.bold(&display),
        report.trace.len(),
        report.party_views.len()
    )];
    if let Some(spec) = break_on {
        header.push(format!(
            "Break {}  ·  {} hit(s)",
            cfg.amber(spec),
            cfg.bold(&breakpoint_hits.len().to_string())
        ));
    }
    let mut sections = vec![header];

    if let Some(spec) = break_on {
        let mut bsec = vec![cfg.bold(&format!(
            "Breakpoint Hits (`{spec}`: {} matched)",
            breakpoint_hits.len()
        ))];
        if breakpoint_hits.is_empty() {
            bsec.push("  (no trace events matched breakpoint)".to_string());
        } else {
            bsec.extend(
                render_trace_table(&breakpoint_hits, cfg)
                    .lines()
                    .map(|l| l.to_string()),
            );
        }
        sections.push(bsec);
    }

    if report.trace.is_empty() {
        sections.push(vec!["(no trace events recorded)".to_string()]);
    } else {
        sections.push(
            render_trace_table(&report.trace, cfg)
                .lines()
                .map(|l| l.to_string())
                .collect(),
        );
    }

    if !report.party_views.is_empty() {
        let mut psec = vec![cfg.bold("Per-Party Message Flow")];
        psec.extend(
            render_party_views(&report.party_views, cfg)
                .lines()
                .map(|l| l.to_string()),
        );
        sections.push(psec);
    }

    let badge = if break_on.is_some() {
        format!("{} events ({} hits)", report.trace.len(), breakpoint_hits.len())
    } else {
        format!("{} events", report.trace.len())
    };
    print!(
        "{}",
        render_card(
            "ProofOven Trace",
            &badge,
            &sections,
            cfg,
            Some((125, 211, 252))
        )
    );
    0
}

pub fn cmd_bench(
    file: &Path,
    device: &str,
    seed: Option<&str>,
    resolved: &ResolvedConfig,
    manifest_dir: Option<&Path>,
    cfg: &RenderConfig,
) -> i32 {
    let (display, _source, ast) = match parse_file_only(file, cfg) {
        Ok(x) => x,
        Err(code) => return code,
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
    let outcomes = match run_benches(&ast, opts) {
        Ok(o) => o,
        Err(e) => {
            emit_io_error(&display, &e, cfg);
            return 1;
        }
    };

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
    let base_opts = match build_eval_options(seed, device, &[]) {
        Ok(o) => o,
        Err(e) => {
            emit_io_error("test", &e, cfg);
            return 1;
        }
    };

    let mut all_rows = Vec::new();
    let mut file_errors = Vec::new();
    let mut passed = 0usize;
    let mut failed = 0usize;

    for path in files {
        let (display, _source, ast) = match parse_file_only(path, cfg) {
            Ok(x) => x,
            Err(_) => {
                file_errors.push(path.display().to_string());
                failed += 1;
                continue;
            }
        };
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
            failed += 1;
            continue;
        }
        match run_tests(&ast, opts) {
            Ok(outcomes) => {
                for o in outcomes {
                    if o.passed {
                        passed += 1;
                    } else {
                        failed += 1;
                    }
                    all_rows.push((display.clone(), o));
                }
            }
            Err(e) => {
                file_errors.push(format!("{display}: {e}"));
                failed += 1;
            }
        }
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
            "ok": failed == 0,
            "passed": passed,
            "failed": failed,
            "file_errors": file_errors,
            "results": json_rows,
        }));
        return if failed == 0 { 0 } else { 1 };
    }

    let badge = if failed == 0 {
        cfg.emerald(&format!("✓ {passed} PASSED"))
    } else {
        cfg.crimson(&format!("✗ {failed} FAILED"))
    };
    let mut sections = vec![vec![format!(
        "Files  {}  ·  Passed: {}  ·  Failed: {}",
        files.len(),
        passed,
        failed
    )]];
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
    print!(
        "{}",
        render_card(
            "ProofOven Test",
            &badge,
            &sections,
            cfg,
            Some(if failed == 0 {
                (52, 211, 153)
            } else {
                (239, 68, 68)
            })
        )
    );
    if failed == 0 { 0 } else { 1 }
}

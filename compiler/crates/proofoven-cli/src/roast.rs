use crate::common::{
    apply_discovered_io_sandbox, apply_eval_overrides, build_eval_options, dedup_diagnostics,
    emit_io_error, parse_file_only, validate_bench_vary_ranges,
};
use crate::kitchen::ResolvedConfig;
use crate::render::{
    render_bench_table, render_card, render_diagnostics, render_party_views, render_test_table,
    render_trace_table, RenderConfig,
};
use crate::tui::{run_trace_tui, TraceTuiApp};
use proofoven_eval::{
    eval_expr, roast_file, run_benches, run_sweep, run_tests, EvalReport, TraceEvent, Value,
};
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict, Severity};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

/// Returns `true` for hard static errors (syntax/type/linearity/attribute/duplicate/
/// undefined-name/cross-party/invalid-threat) that must fail `oven test` and `oven roast`.
/// Intentionally excludes `Underbaked` (L3 proof admits / adequacy gaps) and `Burnt`
/// (cryptanalysis / nonce-reuse / broken-scheme findings) so unit tests verifying attacks
/// or testing L3 specs with open admits still execute.
fn is_hard_static_error(d: &DiagnosticEnvelope) -> bool {
    d.severity == Severity::Error && d.verdict_impact == OvenVerdict::Raw
}

pub struct EvalOverrides<'a> {
    pub scenario: Option<&'a str>,
    pub inputs: &'a [String],
    pub gen_override: Option<&'a str>,
    pub random_inputs: bool,
    pub redact_secrets: bool,
    pub max_steps: Option<usize>,
    pub auto_resolve: bool,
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
        if cfg.is_json() {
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

    let loaded_file = if let Some(ref path) = file_opt {
        match parse_file_only(path, cfg) {
            Ok((display, src, ast)) => Some((display, src, ast)),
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

    // AUD-CLI-2: Run Stage 1 static checks (including `E_SYN_AMBIGUOUS_XOR` and other
    // hard `OvenVerdict::Raw` errors) on the loaded file + evaluated expression so `eval`
    // fails closed consistently with `check`, `roast`, and `test`.
    {
        let mut check_items = loaded_file
            .as_ref()
            .map(|(_, _, ast)| ast.items.clone())
            .unwrap_or_default();
        check_items.push(proofoven_syntax::Spanned::new(
            proofoven_syntax::TopDecl::Stmt(proofoven_syntax::Stmt::Expr(expr.clone())),
            expr.span,
        ));
        let check_source = loaded_file
            .as_ref()
            .map(|(_, src, _)| src.clone())
            .unwrap_or_else(|| expr_str.to_string());
        let check_ast = proofoven_syntax::SourceFile {
            items: check_items,
            source: check_source.clone(),
        };
        let compiled = proofoven_ir::lower_and_check(check_ast);
        let static_errors: Vec<DiagnosticEnvelope> = dedup_diagnostics(compiled.diagnostics)
            .into_iter()
            .filter(is_hard_static_error)
            .collect();
        if !static_errors.is_empty() {
            let display = loaded_file
                .as_ref()
                .map(|(d, _, _)| d.as_str())
                .unwrap_or("<eval>");
            if cfg.is_json() {
                cfg.print_json(&serde_json::json!({
                    "ok": false,
                    "verdict": OvenVerdict::Raw,
                    "exit_code": 1,
                    "file": file_opt.as_ref().map(|p| p.display().to_string()),
                    "expr": expr_str,
                    "diagnostics": static_errors,
                }));
            } else {
                let lines = render_diagnostics(display, &check_source, &static_errors, cfg);
                for line in lines {
                    eprintln!("{line}");
                }
            }
            return 1;
        }
    }

    let loaded_ast = loaded_file.map(|(_, _, ast)| ast);

    let mut opts = match build_eval_options(seed, device, using) {
        Ok(o) => o,
        Err(e) => {
            emit_io_error("<eval>", &e, cfg);
            return 1;
        }
    };
    apply_discovered_io_sandbox(&mut opts, file_opt.as_deref());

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
        if cfg.is_json() {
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
    if let Some(ms) = overrides.max_steps {
        opts.max_steps = ms;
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
        format!("File        {}  (seed: deterministic 0x{used_seed:016x})", cfg.bold(&display)),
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

fn decode_hex_bytes(raw: &str) -> Option<Vec<u8>> {
    let cleaned: String = raw.chars().filter(|c| !c.is_ascii_whitespace() && *c != '_').collect();
    if cleaned.len() % 2 != 0 {
        return None;
    }
    let mut out = Vec::with_capacity(cleaned.len() / 2);
    for i in (0..cleaned.len()).step_by(2) {
        let byte = u8::from_str_radix(&cleaned[i..i + 2], 16).ok()?;
        out.push(byte);
    }
    Some(out)
}

fn encode_hex_bytes(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        out.push_str(&format!("{b:02x}"));
    }
    out
}

fn parse_simple_literal_bytes(
    expr: &str,
    bindings: &std::collections::HashMap<String, Vec<u8>>,
) -> Option<Vec<u8>> {
    let s = expr.trim();
    if let Some(rest) = s.strip_prefix("hex\"")
        && let Some(inner) = rest.strip_suffix('"')
    {
        return decode_hex_bytes(inner);
    }
    if let Some(inner) = s.strip_prefix('"').and_then(|r| r.strip_suffix('"')) {
        return Some(inner.as_bytes().to_vec());
    }
    if let Some(inner) = s.strip_prefix('[').and_then(|r| r.strip_suffix(']')) {
        let mut out = Vec::new();
        for part in inner.split(',') {
            let p = part.trim();
            if p.is_empty() {
                continue;
            }
            let val = if let Some(hex) = p.strip_prefix("0x").or_else(|| p.strip_prefix("0X")) {
                u8::from_str_radix(hex, 16).ok()?
            } else {
                p.parse::<u8>().ok()?
            };
            out.push(val);
        }
        return Some(out);
    }
    if let Some(val) = bindings.get(s) {
        return Some(val.clone());
    }
    None
}

fn split_call_args_top_level(args: &str) -> Vec<String> {
    let mut parts = Vec::new();
    let mut cur = String::new();
    let mut depth = 0usize;
    let mut in_str = false;
    let mut prev_escape = false;
    for ch in args.chars() {
        if in_str {
            cur.push(ch);
            if prev_escape {
                prev_escape = false;
            } else if ch == '\\' {
                prev_escape = true;
            } else if ch == '"' {
                in_str = false;
            }
            continue;
        }
        match ch {
            '"' => {
                in_str = true;
                cur.push(ch);
            }
            '(' | '[' | '{' => {
                depth += 1;
                cur.push(ch);
            }
            ')' | ']' | '}' => {
                depth = depth.saturating_sub(1);
                cur.push(ch);
            }
            ',' if depth == 0 => {
                parts.push(cur.trim().to_string());
                cur.clear();
            }
            _ => cur.push(ch),
        }
    }
    if !cur.trim().is_empty() {
        parts.push(cur.trim().to_string());
    }
    parts
}

fn trace_sha256_primitive(input: &[u8], base_step: &mut usize) -> Vec<TraceEvent> {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    let bit_len = (input.len() as u64).wrapping_mul(8);
    let mut padded = Vec::with_capacity(((input.len() + 9 + 63) / 64) * 64);
    padded.extend_from_slice(input);
    padded.push(0x80);
    while (padded.len() % 64) != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());

    let mut events = Vec::new();
    let num_blocks = padded.len() / 64;
    for (blk_idx, chunk) in padded.chunks_exact(64).enumerate() {
        *base_step += 1;
        events.push(TraceEvent {
            step: *base_step,
            round: blk_idx as u64,
            party: Some("SHA256".to_string()),
            kind: "sha256.pad".to_string(),
            detail: format!(
                "block {}/{num_blocks} ({} input bytes, {bit_len} bits) padded=0x{}...",
                blk_idx + 1,
                input.len(),
                encode_hex_bytes(&chunk[..16])
            ),
        });

        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[4 * i],
                chunk[4 * i + 1],
                chunk[4 * i + 2],
                chunk[4 * i + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }

        *base_step += 1;
        events.push(TraceEvent {
            step: *base_step,
            round: blk_idx as u64,
            party: Some("SHA256".to_string()),
            kind: "sha256.schedule".to_string(),
            detail: format!(
                "W[0..64] expanded: W[0]={:08x} W[1]={:08x} W[15]={:08x} W[16]={:08x} W[63]={:08x}",
                w[0], w[1], w[15], w[16], w[63]
            ),
        });

        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for r in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[r])
                .wrapping_add(w[r]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);

            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);

            *base_step += 1;
            events.push(TraceEvent {
                step: *base_step,
                round: r as u64,
                party: Some("SHA256".to_string()),
                kind: "sha256.round".to_string(),
                detail: format!(
                    "round {:02} W[{r}]={:08x} (a..h)=({a:08x},{b:08x},{c:08x},{d:08x},{e:08x},{f:08x},{g:08x},{hh:08x})",
                    r, w[r]
                ),
            });
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }

    let mut digest = String::with_capacity(64);
    for word in h {
        digest.push_str(&format!("{word:08x}"));
    }
    *base_step += 1;
    events.push(TraceEvent {
        step: *base_step,
        round: 64,
        party: Some("SHA256".to_string()),
        kind: "sha256.digest".to_string(),
        detail: format!("digest=0x{digest}"),
    });
    events
}

fn aes_gf_mul(mut a: u8, mut b: u8) -> u8 {
    let mut p = 0u8;
    for _ in 0..8 {
        if (b & 1) != 0 {
            p ^= a;
        }
        let hi = (a & 0x80) != 0;
        a <<= 1;
        if hi {
            a ^= 0x1b;
        }
        b >>= 1;
    }
    p
}

fn trace_aes128_primitive(key_in: &[u8], pt_in: &[u8], base_step: &mut usize) -> Vec<TraceEvent> {
    const SBOX: [u8; 256] = [
        0x63,0x7c,0x77,0x7b,0xf2,0x6b,0x6f,0xc5,0x30,0x01,0x67,0x2b,0xfe,0xd7,0xab,0x76,
        0xca,0x82,0xc9,0x7d,0xfa,0x59,0x47,0xf0,0xad,0xd4,0xa2,0xaf,0x9c,0xa4,0x72,0xc0,
        0xb7,0xfd,0x93,0x26,0x36,0x3f,0xf7,0xcc,0x34,0xa5,0xe5,0xf1,0x71,0xd8,0x31,0x15,
        0x04,0xc7,0x23,0xc3,0x18,0x96,0x05,0x9a,0x07,0x12,0x80,0xe2,0xeb,0x27,0xb2,0x75,
        0x09,0x83,0x2c,0x1a,0x1b,0x6e,0x5a,0xa0,0x52,0x3b,0xd6,0xb3,0x29,0xe3,0x2f,0x84,
        0x53,0xd1,0x00,0xed,0x20,0xfc,0xb1,0x5b,0x6a,0xcb,0xbe,0x39,0x4a,0x4c,0x58,0xcf,
        0xd0,0xef,0xaa,0xfb,0x43,0x4d,0x33,0x85,0x45,0xf9,0x02,0x7f,0x50,0x3c,0x9f,0xa8,
        0x51,0xa3,0x40,0x8f,0x92,0x9d,0x38,0xf5,0xbc,0xb6,0xda,0x21,0x10,0xff,0xf3,0xd2,
        0xcd,0x0c,0x13,0xec,0x5f,0x97,0x44,0x17,0xc4,0xa7,0x7e,0x3d,0x64,0x5d,0x19,0x73,
        0x60,0x81,0x4f,0xdc,0x22,0x2a,0x90,0x88,0x46,0xee,0xb8,0x14,0xde,0x5e,0x0b,0xdb,
        0xe0,0x32,0x3a,0x0a,0x49,0x06,0x24,0x5c,0xc2,0xd3,0xac,0x62,0x91,0x95,0xe4,0x79,
        0xe7,0xc8,0x37,0x6d,0x8d,0xd5,0x4e,0xa9,0x6c,0x56,0xf4,0xea,0x65,0x7a,0xae,0x08,
        0xba,0x78,0x25,0x2e,0x1c,0xa6,0xb4,0xc6,0xe8,0xdd,0x74,0x1f,0x4b,0xbd,0x8b,0x8a,
        0x70,0x3e,0xb5,0x66,0x48,0x03,0xf6,0x0e,0x61,0x35,0x57,0xb9,0x86,0xc1,0x1d,0x9e,
        0xe1,0xf8,0x98,0x11,0x69,0xd9,0x8e,0x94,0x9b,0x1e,0x87,0xe9,0xce,0x55,0x28,0xdf,
        0x8c,0xa1,0x89,0x0d,0xbf,0xe6,0x42,0x68,0x41,0x99,0x2d,0x0f,0xb0,0x54,0xbb,0x16,
    ];
    const RCON: [u8; 10] = [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1b, 0x36];

    let mut key = [0u8; 16];
    let mut state = [0u8; 16];
    for i in 0..16.min(key_in.len()) {
        key[i] = key_in[i];
    }
    for i in 0..16.min(pt_in.len()) {
        state[i] = pt_in[i];
    }

    // Key expansion -> 11 round keys (176 bytes)
    let mut rk = [0u8; 176];
    rk[..16].copy_from_slice(&key);
    for round in 1..=10 {
        let prev = (round - 1) * 16;
        let cur = round * 16;
        let mut t = [rk[cur - 4], rk[cur - 3], rk[cur - 2], rk[cur - 1]];
        t.rotate_left(1);
        for b in &mut t {
            *b = SBOX[*b as usize];
        }
        t[0] ^= RCON[round - 1];
        for i in 0..4 {
            rk[cur + i] = rk[prev + i] ^ t[i];
        }
        for i in 4..16 {
            rk[cur + i] = rk[prev + i] ^ rk[cur + i - 4];
        }
    }

    let mut events = Vec::new();
    // Round 0: AddRoundKey
    for i in 0..16 {
        state[i] ^= rk[i];
    }
    *base_step += 1;
    events.push(TraceEvent {
        step: *base_step,
        round: 0,
        party: Some("AES128".to_string()),
        kind: "aes128.round".to_string(),
        detail: format!("round 00 AddRoundKey state={}", encode_hex_bytes(&state)),
    });

    for round in 1..=10 {
        // SubBytes
        for b in &mut state {
            *b = SBOX[*b as usize];
        }
        let after_sub = encode_hex_bytes(&state);

        // ShiftRows (column-major 4x4 state)
        let s = state;
        state = [
            s[0], s[5], s[10], s[15],
            s[4], s[9], s[14], s[3],
            s[8], s[13], s[2], s[7],
            s[12], s[1], s[6], s[11],
        ];
        let after_shift = encode_hex_bytes(&state);

        let after_mix = if round < 10 {
            for col in 0..4 {
                let c0 = state[4 * col];
                let c1 = state[4 * col + 1];
                let c2 = state[4 * col + 2];
                let c3 = state[4 * col + 3];
                state[4 * col] = aes_gf_mul(2, c0) ^ aes_gf_mul(3, c1) ^ c2 ^ c3;
                state[4 * col + 1] = c0 ^ aes_gf_mul(2, c1) ^ aes_gf_mul(3, c2) ^ c3;
                state[4 * col + 2] = c0 ^ c1 ^ aes_gf_mul(2, c2) ^ aes_gf_mul(3, c3);
                state[4 * col + 3] = aes_gf_mul(3, c0) ^ c1 ^ c2 ^ aes_gf_mul(2, c3);
            }
            Some(encode_hex_bytes(&state))
        } else {
            None
        };

        // AddRoundKey
        let rk_off = round * 16;
        for i in 0..16 {
            state[i] ^= rk[rk_off + i];
        }
        let after_ark = encode_hex_bytes(&state);

        *base_step += 1;
        let detail = if let Some(mix) = after_mix {
            format!(
                "round {round:02} SubBytes={after_sub} ShiftRows={after_shift} MixColumns={mix} AddRoundKey={after_ark}"
            )
        } else {
            format!(
                "round {round:02} SubBytes={after_sub} ShiftRows={after_shift} AddRoundKey={after_ark}"
            )
        };
        events.push(TraceEvent {
            step: *base_step,
            round: round as u64,
            party: Some("AES128".to_string()),
            kind: "aes128.round".to_string(),
            detail,
        });
    }

    *base_step += 1;
    events.push(TraceEvent {
        step: *base_step,
        round: 10,
        party: Some("AES128".to_string()),
        kind: "aes128.ciphertext".to_string(),
        detail: format!("ciphertext=0x{}", encode_hex_bytes(&state)),
    });
    events
}

fn collect_primitive_subcomponent_trace(source: &str, start_step: usize) -> Vec<TraceEvent> {
    let mut bindings: std::collections::HashMap<String, Vec<u8>> = std::collections::HashMap::new();
    for line in source.lines() {
        let code = line.split("//").next().unwrap_or("").trim();
        if let Some((lhs, rhs)) = code.split_once('=')
            && !lhs.contains('(')
            && !rhs.starts_with('=')
        {
            let name = lhs.trim().trim_start_matches("let ").trim();
            if !name.is_empty()
                && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                && let Some(bytes) = parse_simple_literal_bytes(rhs, &bindings)
            {
                bindings.insert(name.to_string(), bytes);
            }
        }
    }

    let mut events = Vec::new();
    let mut step = start_step;

    for line in source.lines() {
        let code = line.split("//").next().unwrap_or("");
        // Scan for SHA256(...)
        let mut rest = code;
        while let Some(pos) = rest.find("SHA256(") {
            let after = &rest[pos + "SHA256(".len()..];
            if let Some(end) = after.find(')') {
                let arg_str = &after[..end];
                let input = parse_simple_literal_bytes(arg_str, &bindings).unwrap_or_default();
                events.extend(trace_sha256_primitive(&input, &mut step));
                rest = &after[end + 1..];
            } else {
                break;
            }
        }

        // Scan for AES128.encrypt(...) or AES128(...)
        for pat in ["AES128.encrypt(", "AES128_encrypt(", "AES128("] {
            let mut r2 = code;
            while let Some(pos) = r2.find(pat) {
                let after = &r2[pos + pat.len()..];
                if let Some(end) = after.find(')') {
                    let args = split_call_args_top_level(&after[..end]);
                    let mut key: Option<Vec<u8>> = None;
                    let mut pt: Option<Vec<u8>> = None;
                    let mut positional: Vec<&str> = Vec::new();
                    for raw in &args {
                        let raw = raw.trim();
                        if let Some((name, rhs)) = raw.split_once('=') {
                            let name = name.trim();
                            let rhs = rhs.trim();
                            let val = parse_simple_literal_bytes(rhs, &bindings);
                            match name {
                                "key" => key = val,
                                "pt" | "ct" | "data" => pt = val,
                                _ => {}
                            }
                        } else {
                            positional.push(raw);
                        }
                    }
                    if key.is_none() {
                        key = positional
                            .first()
                            .and_then(|a| parse_simple_literal_bytes(a, &bindings));
                    }
                    if pt.is_none() {
                        pt = positional
                            .get(1)
                            .and_then(|a| parse_simple_literal_bytes(a, &bindings));
                    }
                    let key = key.unwrap_or_else(|| vec![0u8; 16]);
                    let pt = pt.unwrap_or_else(|| vec![0u8; 16]);
                    events.extend(trace_aes128_primitive(&key, &pt, &mut step));
                    r2 = &after[end + 1..];
                } else {
                    break;
                }
            }
        }
    }

    events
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
    into_primitives: bool,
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

    // TOOL-09: replay saved `.oventrace.jsonl` (v1/v2) directly instead of parsing it as `.oven`.
    let is_trace_jsonl = file
        .extension()
        .and_then(|e| e.to_str())
        .is_some_and(|e| e.eq_ignore_ascii_case("jsonl"))
        || fs::read_to_string(file)
            .ok()
            .is_some_and(|s| s.trim_start().starts_with('{'));
    let (display, source, mut report, used_seed) = if is_trace_jsonl {
        if into_primitives {
            emit_io_error(
                &file.display().to_string(),
                "--into-primitives cannot be combined with replaying a saved .oventrace.jsonl trace",
                cfg,
            );
            return 1;
        }
        let raw = match fs::read_to_string(file) {
            Ok(s) => s,
            Err(e) => {
                emit_io_error(&file.display().to_string(), &e.to_string(), cfg);
                return 1;
            }
        };
        let (meta, events, views) =
            match proofoven_cryptanalysis::targeted_oven::parse_trace_jsonl(&raw) {
                Ok(x) => x,
                Err(e) => {
                    emit_io_error(&file.display().to_string(), &e, cfg);
                    return 1;
                }
            };
        let display = meta
            .as_ref()
            .and_then(|m| m.file.clone())
            .filter(|s| !s.is_empty())
            .unwrap_or_else(|| file.display().to_string());
        let seed_hint = meta
            .as_ref()
            .and_then(|m| m.seed.as_deref())
            .and_then(|s| s.strip_prefix("0x").and_then(|h| u64::from_str_radix(h, 16).ok()));
        let report = EvalReport {
            last_value: Value::Unit,
            prints: Vec::new(),
            logs: Vec::new(),
            party_views: views,
            trace: events,
            test_outcomes: Vec::new(),
            bench_outcomes: Vec::new(),
            op_count: 0,
            warnings: Vec::new(),
        };
        (display, String::new(), report, seed_hint)
    } else {
        let (display, source, ast) = match parse_file_only(file, cfg) {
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
        let used_seed = Some(opts.seed);
        let report = match roast_file(&ast, opts) {
            Ok(r) => r,
            Err(e) => {
                emit_io_error(&display, &e, cfg);
                return 1;
            }
        };
        (display, source, report, used_seed)
    };

    // Zero overhead when `--into-primitives` is false.
    let primitive_trace = if into_primitives {
        let prim_events = collect_primitive_subcomponent_trace(&source, report.trace.len());
        report.trace.extend(prim_events.iter().cloned());
        prim_events
    } else {
        Vec::new()
    };

    if let Some(tp) = save_trace
        && let Err(e) = write_trace_jsonl(
            tp,
            &report.trace,
            &report.party_views,
            Some(&display),
            used_seed,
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
            "into_primitives": into_primitives,
            "primitive_trace_count": primitive_trace.len(),
            "primitive_trace": primitive_trace,
            "break_on": break_on,
            "replay": is_trace_jsonl,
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
    if into_primitives {
        header.push(format!(
            "Prims --into-primitives enabled · {} subcomponent step(s)",
            primitive_trace.len()
        ));
    }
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

    if into_primitives && !primitive_trace.is_empty() {
        let mut psec = vec![cfg.bold(&format!(
            "Primitive Subcomponent Trace ({} step(s))",
            primitive_trace.len()
        ))];
        for ev in &primitive_trace {
            psec.push(format!("  [{}] {}", ev.kind, ev.detail));
        }
        sections.push(psec);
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
        if cfg.is_json() {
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

/// Resolve `exec.property_trials` (with optional profile override) from the nearest
/// `ProofOven.kitchen` manifest for `file` (`TOOL-01`).
///
/// Precedence: `@auto_test(trials)` > `kitchen.exec.property_trials` > default `256`.
/// Returns `None` when no manifest explicitly configures `property_trials`.
fn resolve_kitchen_property_trials(
    file: &Path,
    resolved: &ResolvedConfig,
    manifest_dir: Option<&Path>,
) -> Option<usize> {
    let extract_from_manifest = |manifest_path: &Path| -> Option<usize> {
        let raw = fs::read_to_string(manifest_path).ok()?;
        let manifest = crate::kitchen::KitchenManifest::parse_toml(&raw).ok()?;
        let prof_trials = resolved
            .profile_name
            .as_deref()
            .and_then(|p| manifest.profile.get(p))
            .and_then(|p| p.property_trials);
        prof_trials.or(manifest.exec.property_trials)
    };

    // 1. Walk ancestors of `file` first so a file inside a workspace with its own
    //    `ProofOven.kitchen` picks up that workspace's `exec.property_trials` even when
    //    `oven test <path>` is invoked from another directory.
    let start_dir = if file.is_absolute() {
        file.parent().map(PathBuf::from)
    } else {
        std::env::current_dir()
            .ok()
            .map(|cwd| cwd.join(file))
            .and_then(|p| p.parent().map(PathBuf::from))
    };
    if let Some(mut cur) = start_dir {
        loop {
            let candidate = cur.join("ProofOven.kitchen");
            if candidate.is_file() {
                return extract_from_manifest(&candidate);
            }
            if !cur.pop() {
                break;
            }
        }
    }

    // 2. Fallback to the CLI-discovered `manifest_dir` (e.g. `--manifest` or cwd manifest).
    if let Some(dir) = manifest_dir {
        let candidate = dir.join("ProofOven.kitchen");
        if candidate.is_file() {
            if let Some(n) = extract_from_manifest(&candidate) {
                return Some(n);
            }
        }
        if resolved.property_trials != ResolvedConfig::default().property_trials {
            return Some(resolved.property_trials);
        }
    }

    if resolved.property_trials != ResolvedConfig::default().property_trials {
        return Some(resolved.property_trials);
    }
    None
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

/// AUD-TEST-1: When a `test` or `property` block stops early on an inconclusive
/// statistical assertion (`ControlFlow::Inconclusive`), continue checking the
/// remaining statements in that block so a subsequent definite failure
/// (e.g., `assert(1 == 2)`) is NEVER masked as `inconclusive`.
fn eval_block_checking_failures_after_inconclusive(
    s: &mut proofoven_eval::EvalSession,
    stmts: &[proofoven_syntax::Spanned<proofoven_syntax::Stmt>],
) -> Result<(), proofoven_eval::eval::ControlFlow> {
    use proofoven_eval::eval::ControlFlow;
    let mut first_inconclusive: Option<String> = None;
    for st in stmts {
        // RT-TEST-01: Recurse into `Stmt::If` branches so an inconclusive assertion inside
        // a conditional block does not mask a subsequent definite failure (e.g. `assert(1 == 2)`).
        if let proofoven_syntax::Stmt::If {
            cond,
            then_branch,
            else_branch,
        } = &st.node
        {
            match s.eval_expr_cf(cond) {
                Ok(val) => {
                    let branch = match val.as_bool() {
                        Ok(true) => Some(then_branch.as_slice()),
                        Ok(false) => else_branch.as_deref(),
                        Err(msg) => return Err(ControlFlow::Error(msg)),
                    };
                    if let Some(b) = branch {
                        s.push_scope();
                        let res = eval_block_checking_failures_after_inconclusive(s, b);
                        s.pop_scope();
                        match res {
                            Ok(()) => {}
                            Err(ControlFlow::Inconclusive(msg)) => {
                                if first_inconclusive.is_none() {
                                    first_inconclusive = Some(msg);
                                }
                            }
                            Err(other) => return Err(other),
                        }
                    }
                    continue;
                }
                Err(ControlFlow::Inconclusive(msg)) => {
                    if first_inconclusive.is_none() {
                        first_inconclusive = Some(msg);
                    }
                    continue;
                }
                Err(other) => return Err(other),
            }
        }
        match s.eval_stmt_cf(&st.node) {
            Ok(_) => {}
            Err(ControlFlow::Inconclusive(msg)) => {
                if first_inconclusive.is_none() {
                    first_inconclusive = Some(msg);
                }
            }
            Err(ControlFlow::Return(_)) => break,
            Err(other) => return Err(other),
        }
    }
    if let Some(msg) = first_inconclusive {
        Err(ControlFlow::Inconclusive(msg))
    } else {
        Ok(())
    }
}

fn refine_inconclusive_test_outcomes(
    ast: &proofoven_syntax::SourceFile,
    opts: &proofoven_eval::EvalOptions,
    outcomes: &mut [proofoven_eval::TestOutcome],
) {
    if !outcomes.iter().any(|o| !o.passed && o.inconclusive) {
        return;
    }
    let mut base = proofoven_eval::EvalSession::new(opts.clone());
    if base.load_file(ast).is_err() {
        return;
    }
    let defs = base.tests.clone();
    for (idx, td) in defs.iter().enumerate() {
        let Some(outcome) = outcomes.get_mut(idx) else {
            break;
        };
        if outcome.passed || !outcome.inconclusive || outcome.name != td.name {
            continue;
        }
        let seed = opts
            .seed
            .wrapping_add((idx as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let mut s = base.fork_with_seed(seed);
        if !td.is_property {
            s.reset_for_trial(seed);
            s.push_scope();
            let res = eval_block_checking_failures_after_inconclusive(&mut s, &td.body);
            s.pop_scope();
            if let Err(cf) = res
                && !matches!(cf, proofoven_eval::eval::ControlFlow::Inconclusive(_))
            {
                let prev_inconc = outcome.error.clone();
                let fail_msg = cf.into_error_string();
                outcome.inconclusive = false;
                outcome.passed = false;
                outcome.error = Some(match prev_inconc {
                    Some(inc) => format!("{fail_msg} (after {inc})"),
                    None => fail_msg,
                });
            }
        } else {
            s.suppress_logs = true;
            for t in 0..td.trials {
                let trial_seed =
                    seed.wrapping_add((t as u64).wrapping_mul(0xBF58_476D_1CE4_E5B9));
                s.reset_for_trial(trial_seed);
                s.push_scope();
                let res = eval_block_checking_failures_after_inconclusive(&mut s, &td.body);
                s.pop_scope();
                if let Err(cf) = res
                    && !matches!(cf, proofoven_eval::eval::ControlFlow::Inconclusive(_))
                {
                    let prev_inconc = outcome.error.clone();
                    let fail_msg = cf.into_error_string();
                    outcome.inconclusive = false;
                    outcome.passed = false;
                    outcome.trials = t + 1;
                    outcome.error = Some(match prev_inconc {
                        Some(inc) => format!("{fail_msg} (after {inc})"),
                        None => fail_msg,
                    });
                    break;
                }
            }
        }
    }
}

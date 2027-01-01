use super::primitives::collect_primitive_subcomponent_trace;
use super::types::write_trace_jsonl;
use crate::common::{apply_eval_overrides, build_eval_options, emit_io_error, parse_file_only};
use crate::kitchen::ResolvedConfig;
use crate::render::{render_card, render_party_views, render_trace_table, RenderConfig};
use crate::tui::{run_trace_tui, TraceTuiApp};
use proofoven_eval::{roast_file, EvalReport, TraceEvent, Value};
use std::fs;
use std::path::Path;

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

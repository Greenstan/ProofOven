use crate::common::{
    apply_manifest_or_discovered_io_sandbox, build_eval_options, emit_io_error, read_source_file,
};
use crate::kitchen::ResolvedConfig;
use crate::render::{make_table, render_card, RenderConfig};
use comfy_table::{Cell, Color};
use proofoven_eval::{Session, Value};
use proofoven_ir::{
    lower_and_check, scan_legacy_primitives, DiagnosticEnvelope, OvenVerdict, PrimitiveStatus,
    Severity,
};
use proofoven_syntax::Span;
use serde::Serialize;
use serde_json::{json, Value as JsonValue};
use std::collections::BTreeSet;
use std::fs;
use std::io::{self, BufRead, Write};
use std::path::{Path, PathBuf};
use std::time::Instant;

#[derive(Debug, Clone)]
enum MdSegment {
    Prose(String),
    CodeCell(NotebookCell),
}

#[derive(Debug, Clone)]
struct NotebookCell {
    index: usize,
    start_line: usize,
    lang: String,
    raw_block: String,
    code: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct CellTestReport {
    pub name: String,
    pub passed: bool,
    pub error: Option<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct CellExecutionReport {
    pub index: usize,
    pub line: usize,
    pub lang: String,
    pub ok: bool,
    pub status: String,
    pub prints: Vec<String>,
    pub logs: Vec<String>,
    pub result: Option<String>,
    pub tests: Vec<CellTestReport>,
    pub error: Option<String>,
    pub elapsed_ms: f64,
}

fn is_oven_fence_lang(info: &str) -> Option<String> {
    let token = info.split_whitespace().next()?.trim().to_ascii_lowercase();
    if token == "oven" || token == "proofoven" {
        Some(token)
    } else {
        None
    }
}

fn fence_marker(line: &str) -> Option<(char, usize, &str)> {
    let trimmed = line.trim_start();
    let ch = trimmed.chars().next()?;
    if ch != '`' && ch != '~' {
        return None;
    }
    let count = trimmed.chars().take_while(|&c| c == ch).count();
    if count < 3 {
        return None;
    }
    Some((ch, count, trimmed[count * ch.len_utf8()..].trim()))
}

fn parse_literate_markdown(src: &str) -> Vec<MdSegment> {
    let mut segments = Vec::new();
    let mut prose_buf = String::new();
    let mut cell_index = 0usize;
    // R4-UI-05: track outer non-oven fences (e.g. ````markdown) so nested ```oven
    // documentation blocks are preserved as prose and never executed.
    let mut outer_fence: Option<(char, usize)> = None;

    let lines: Vec<&str> = src.split_inclusive('\n').collect();
    let mut i = 0usize;
    while i < lines.len() {
        let line = lines[i];
        if let Some((fch, flen)) = outer_fence {
            prose_buf.push_str(line);
            if let Some((ch, count, rest)) = fence_marker(line)
                && ch == fch
                && count >= flen
                && rest.is_empty()
            {
                outer_fence = None;
            }
            i += 1;
            continue;
        }
        if let Some((ch, count, info)) = fence_marker(line) {
            if let Some(lang) = is_oven_fence_lang(info) {
                if !prose_buf.is_empty() {
                    segments.push(MdSegment::Prose(std::mem::take(&mut prose_buf)));
                }
                cell_index += 1;
                let start_line = i + 1;
                let mut raw_block = String::from(line);
                let mut code = String::new();
                i += 1;
                while i < lines.len() {
                    let inner = lines[i];
                    raw_block.push_str(inner);
                    if let Some((ich, icount, irest)) = fence_marker(inner)
                        && ich == ch
                        && icount >= count
                        && irest.is_empty()
                    {
                        i += 1;
                        break;
                    }
                    code.push_str(inner);
                    i += 1;
                }
                segments.push(MdSegment::CodeCell(NotebookCell {
                    index: cell_index,
                    start_line,
                    lang,
                    raw_block,
                    code,
                }));
                continue;
            }
            outer_fence = Some((ch, count));
        }
        prose_buf.push_str(line);
        i += 1;
    }

    if !prose_buf.is_empty() {
        segments.push(MdSegment::Prose(prose_buf));
    }

    segments
}

fn validate_cell_static(ast: &proofoven_syntax::SourceFile) -> Result<(), String> {
    let compiled = lower_and_check(ast.clone());
    for d in &compiled.diagnostics {
        if d.severity == Severity::Error && d.code != "E_NAME_UNDEFINED" {
            return Err(format!("[{}] {}", d.code, d.message));
        }
    }
    let broken_legacy: Vec<&'static str> = scan_legacy_primitives(ast)
        .into_iter()
        .filter(|f| {
            (f.in_protocol.is_some() || f.is_import)
                && matches!(f.primitive.status, PrimitiveStatus::Broken)
        })
        .map(|f| f.primitive.name)
        .collect();
    if !broken_legacy.is_empty() {
        return Err(format!(
            "[E_BROKEN_PRIMITIVE] broken legacy primitive(s) imported: {}",
            broken_legacy.join(", ")
        ));
    }
    Ok(())
}

fn eval_code_in_session(session: &mut Session, code: &str) -> Result<Value, String> {
    let trimmed = code.trim();
    if trimmed.is_empty() {
        return Ok(Value::Unit);
    }

    // 1. Primary path: full ProofOven file / multi-statement cell (with static checks)
    match proofoven_syntax::parse(code) {
        Ok(ast) => {
            validate_cell_static(&ast)?;
            session.load_file(&ast)
        }
        Err(primary_errs) => {
            // 2. Fallback: single expression
            if let Ok(expr) = proofoven_syntax::parse_expr(trimmed) {
                return session.eval_expr(&expr);
            }
            // 3. Fallback: standalone statements wrapped in a synthetic test block
            let mut wrapped = String::from("test \"__kernel_cell__\":\n");
            for line in code.lines() {
                if line.trim().is_empty() {
                    wrapped.push('\n');
                } else {
                    wrapped.push_str("  ");
                    wrapped.push_str(line);
                    wrapped.push('\n');
                }
            }
            if let Ok(ast) = proofoven_syntax::parse(&wrapped)
                && let Some(decl) = ast.items.first()
                && let proofoven_syntax::TopDecl::Test { body, .. } = &decl.node
            {
                let mut last = Value::Unit;
                for stmt in body {
                    last = session.eval_stmt(stmt)?;
                }
                return Ok(last);
            }
            Err(format!("parse error: {}", primary_errs[0].message))
        }
    }
}

fn execute_cell(
    session: &mut Session,
    index: usize,
    line: usize,
    lang: &str,
    code: &str,
) -> CellExecutionReport {
    let prev_prints = session.prints.len();
    let prev_logs = session.logs.len();
    let prev_tests = session.tests.len();
    let t0 = Instant::now();

    let eval_res = eval_code_in_session(session, code);
    let mut test_reports = Vec::new();
    let mut first_test_err: Option<String> = None;

    if eval_res.is_ok() && session.tests.len() > prev_tests {
        let new_tests = session.tests[prev_tests..].to_vec();
        for t in new_tests {
            match session.eval_stmts(&t.body) {
                Ok(_) => test_reports.push(CellTestReport {
                    name: t.name,
                    passed: true,
                    error: None,
                }),
                Err(e) => {
                    if first_test_err.is_none() {
                        first_test_err = Some(format!("test `{}` failed: {e}", t.name));
                    }
                    test_reports.push(CellTestReport {
                        name: t.name,
                        passed: false,
                        error: Some(e),
                    });
                }
            }
        }
    }

    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let prints = session.prints[prev_prints..].to_vec();
    let logs = session.logs[prev_logs..].to_vec();

    match (eval_res, first_test_err) {
        (Ok(val), None) => CellExecutionReport {
            index,
            line,
            lang: lang.to_string(),
            ok: true,
            status: "PASS".to_string(),
            prints,
            logs,
            result: if val != Value::Unit {
                Some(val.to_display_string())
            } else {
                None
            },
            tests: test_reports,
            error: None,
            elapsed_ms,
        },
        (Ok(_), Some(err_msg)) | (Err(err_msg), _) => CellExecutionReport {
            index,
            line,
            lang: lang.to_string(),
            ok: false,
            status: "FAIL".to_string(),
            prints,
            logs,
            result: None,
            tests: test_reports,
            error: Some(err_msg),
            elapsed_ms,
        },
    }
}

fn render_executed_markdown(
    segments: &[MdSegment],
    reports: &[CellExecutionReport],
) -> String {
    let passed = reports.iter().filter(|r| r.ok).count();
    let total = reports.len();
    let header_badge = if passed == total {
        format!("<!-- ProofOven Kernel: ✓ PASS ({passed}/{total} cells) -->\n\n")
    } else {
        format!("<!-- ProofOven Kernel: ✗ FAIL ({passed}/{total} cells passed) -->\n\n")
    };

    let mut out = String::from(header_badge);
    let mut cell_cursor = 0usize;

    for seg in segments {
        match seg {
            MdSegment::Prose(p) => out.push_str(p),
            MdSegment::CodeCell(cell) => {
                out.push_str(&cell.raw_block);
                if !cell.raw_block.ends_with('\n') {
                    out.push('\n');
                }
                if let Some(rep) = reports.get(cell_cursor) {
                    let badge = if rep.ok { "✓ PASS" } else { "✗ FAIL" };
                    out.push_str(&format!(
                        "\n> **Cell {}** · `{badge}` ({:.2} ms)\n",
                        rep.index, rep.elapsed_ms
                    ));

                    let mut lines = Vec::new();
                    for p in &rep.prints {
                        lines.push(p.clone());
                    }
                    for l in &rep.logs {
                        lines.push(format!("[log] {l}"));
                    }
                    for t in &rep.tests {
                        if t.passed {
                            lines.push(format!("✓ test `{}` passed", t.name));
                        } else {
                            lines.push(format!(
                                "✗ test `{}` failed: {}",
                                t.name,
                                t.error.as_deref().unwrap_or("assertion failed")
                            ));
                        }
                    }
                    if let Some(res) = &rep.result {
                        lines.push(format!("=> {res}"));
                    }
                    if let Some(err) = &rep.error {
                        lines.push(format!("error: {err}"));
                    }

                    if !lines.is_empty() {
                        // R4-UI-05: split embedded newlines so every line stays inside the
                        // blockquote and pick a fence strictly longer than any backtick run.
                        let mut expanded = Vec::new();
                        let mut max_ticks = 2usize;
                        for entry in lines {
                            for sub in entry.split('\n') {
                                let mut run = 0usize;
                                for c in sub.chars() {
                                    if c == '`' {
                                        run += 1;
                                        if run > max_ticks {
                                            max_ticks = run;
                                        }
                                    } else {
                                        run = 0;
                                    }
                                }
                                expanded.push(sub.to_string());
                            }
                        }
                        let fence = "`".repeat(max_ticks + 1);
                        out.push_str("> Output:\n");
                        out.push_str(&format!("> {fence}text\n"));
                        for line in expanded {
                            out.push_str("> ");
                            out.push_str(&line);
                            out.push('\n');
                        }
                        out.push_str(&format!("> {fence}\n"));
                    }
                    out.push('\n');
                }
                cell_cursor += 1;
            }
        }
    }

    out
}

fn default_kernelspec_dir() -> PathBuf {
    if let Ok(home) = std::env::var("HOME") {
        PathBuf::from(home).join(".local/share/jupyter/kernels/proofoven")
    } else {
        PathBuf::from(".jupyter/kernels/proofoven")
    }
}

fn cmd_install_jupyter(kernelspec_dir: Option<&Path>, cfg: &RenderConfig) -> i32 {
    let target_dir = kernelspec_dir
        .map(Path::to_path_buf)
        .unwrap_or_else(default_kernelspec_dir);
    let kernel_json_path = if target_dir
        .file_name()
        .and_then(|n| n.to_str())
        .is_some_and(|n| n == "kernel.json")
    {
        target_dir
    } else {
        target_dir.join("kernel.json")
    };

    if let Some(parent) = kernel_json_path.parent()
        && let Err(e) = fs::create_dir_all(parent)
    {
        emit_io_error(
            &kernel_json_path.display().to_string(),
            &format!("failed to create kernelspec directory: {e}"),
            cfg,
        );
        return 1;
    }

    let oven_bin = std::env::current_exe()
        .ok()
        .map(|p| p.display().to_string())
        .unwrap_or_else(|| "oven".to_string());

    let kernelspec = json!({
        "argv": [oven_bin, "kernel", "--stdio", "{connection_file}"],
        "display_name": "ProofOven",
        "language": "oven",
        "interrupt_mode": "message",
        "metadata": {
            "debugger": false,
            "wire_protocol": "stdio-jsonrpc-only",
            "jupyter_zmq_supported": false,
            "note": "Jupyter ZMQ/HMAC wire protocol is not implemented; `oven kernel --stdio` speaks line-delimited JSON-RPC only.",
            "proofoven_version": env!("CARGO_PKG_VERSION"),
        }
    });

    let serialized = match serde_json::to_string_pretty(&kernelspec) {
        Ok(s) => format!("{s}\n"),
        Err(e) => {
            emit_io_error(
                "kernel",
                &format!("failed to serialize kernelspec: {e}"),
                cfg,
            );
            return 1;
        }
    };

    if let Err(e) = fs::write(&kernel_json_path, &serialized) {
        emit_io_error(
            &kernel_json_path.display().to_string(),
            &format!("failed to write kernel.json: {e}"),
            cfg,
        );
        return 1;
    }

    let note = "Jupyter ZMQ/HMAC wire protocol is not yet implemented; this kernelspec invokes the line-delimited JSON-RPC bridge (`oven kernel --stdio`).";
    if cfg.is_sarif() {
        let diags = vec![DiagnosticEnvelope::warning(
            "W_KERNEL_NO_ZMQ",
            Span::default(),
            note.to_string(),
        )];
        cfg.print_json(&crate::sarif::build_sarif(
            "kernel",
            &kernel_json_path.display().to_string(),
            "",
            &diags,
        ));
        return 0;
    }

    if cfg.is_json() {
        cfg.print_json(&json!({
            "ok": true,
            "mode": "install-jupyter",
            "jupyter_zmq_supported": false,
            "warning": note,
            "kernelspec_path": kernel_json_path.display().to_string(),
            "kernelspec": kernelspec,
        }));
        return 0;
    }

    let sec = vec![
        format!(
            "{}  {}",
            cfg.dim("Kernelspec"),
            cfg.cyan(&kernel_json_path.display().to_string())
        ),
        format!("{}    oven (ProofOven v{})", cfg.dim("Language"), env!("CARGO_PKG_VERSION")),
        format!("{}       `oven kernel --stdio` (JSON-RPC bridge)", cfg.dim("Bridge")),
        format!("{}     {note}", cfg.amber("Note")),
    ];
    print!(
        "{}",
        render_card(
            "ProofOven Jupyter Kernelspec",
            &cfg.amber("⚠ STDIO BRIDGE ONLY"),
            &[sec],
            cfg,
            Some((245, 194, 66)),
        )
    );
    0
}

fn collect_completions(session: &Session, prefix: &str) -> Vec<String> {
    let mut candidates = BTreeSet::new();
    for kw in [
        "import",
        "fn",
        "let",
        "const",
        "return",
        "if",
        "else",
        "for",
        "in",
        "while",
        "test",
        "property",
        "protocol",
        "assert",
        "print",
        "log",
        "verify",
        "SHA256",
        "AES128",
        "P256",
        "Ristretto255",
        "crt",
        "egcd",
        "mod_inv",
        "mod_pow",
        "is_prime",
    ] {
        candidates.insert(kw.to_string());
    }
    for scope in &session.scopes {
        for name in scope.keys() {
            candidates.insert(name.clone());
        }
    }
    for name in session.fns.keys() {
        candidates.insert(name.clone());
    }
    for name in session.protocols.keys() {
        candidates.insert(name.clone());
    }
    for name in session.sboxes.keys() {
        candidates.insert(name.clone());
    }
    for name in session.modules.keys() {
        candidates.insert(name.clone());
    }

    candidates
        .into_iter()
        .filter(|c| prefix.is_empty() || c.starts_with(prefix))
        .collect()
}

fn extract_completion_prefix(code: &str, cursor_pos: Option<usize>) -> (usize, usize, &str) {
    // R4-UI-03: clamp byte cursor to a valid UTF-8 char boundary and advance by `ch.len_utf8()`.
    let mut end = cursor_pos.unwrap_or(code.len()).min(code.len());
    while end > 0 && !code.is_char_boundary(end) {
        end -= 1;
    }
    let slice = &code[..end];
    let start = slice
        .char_indices()
        .rev()
        .find(|&(_, c)| !(c.is_ascii_alphanumeric() || c == '_'))
        .map(|(idx, c)| idx + c.len_utf8())
        .unwrap_or(0);
    (start, end, &code[start..end])
}

fn cmd_stdio_kernel(
    seed: Option<&str>,
    device: &str,
    resolved: &ResolvedConfig,
    manifest_dir: Option<&Path>,
    cfg: &RenderConfig,
) -> i32 {
    let mut opts = match build_eval_options(seed, device, &[]) {
        Ok(o) => o,
        Err(e) => {
            emit_io_error("kernel", &e, cfg);
            return 1;
        }
    };
    apply_manifest_or_discovered_io_sandbox(&mut opts, None, resolved, manifest_dir);
    let mut session = Session::new(opts.clone());
    let mut execution_count = 0usize;

    let stdin = io::stdin();
    let mut stdout = io::stdout();

    for line_res in stdin.lock().lines() {
        let line = match line_res {
            Ok(l) => l,
            Err(e) => {
                let err_resp = json!({
                    "id": JsonValue::Null,
                    "ok": false,
                    "error": format!("stdin read error: {e}"),
                });
                let _ = writeln!(stdout, "{err_resp}");
                let _ = stdout.flush();
                return 1;
            }
        };
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }

        let req: JsonValue = match serde_json::from_str(trimmed) {
            Ok(v) => v,
            Err(e) => {
                let err_resp = json!({
                    "id": JsonValue::Null,
                    "ok": false,
                    "error": format!("invalid JSON request: {e}"),
                });
                let _ = writeln!(stdout, "{err_resp}");
                let _ = stdout.flush();
                continue;
            }
        };

        let id = req.get("id").cloned().unwrap_or(JsonValue::Null);
        let method = req
            .get("method")
            .and_then(|v| v.as_str())
            .unwrap_or("");
        let params = req.get("params");

        match method {
            "execute" | "exec" | "eval" => {
                let code = req
                    .get("code")
                    .and_then(|v| v.as_str())
                    .or_else(|| params.and_then(|p| p.get("code")).and_then(|v| v.as_str()))
                    .unwrap_or("");
                execution_count += 1;
                let report = execute_cell(&mut session, execution_count, 1, "oven", code);
                let resp = json!({
                    "id": id,
                    "ok": report.ok,
                    "status": if report.ok { "ok" } else { "error" },
                    "execution_count": execution_count,
                    "result": report.result,
                    "stdout": report.prints,
                    "logs": report.logs,
                    "tests": report.tests,
                    "error": report.error,
                    "elapsed_ms": report.elapsed_ms,
                });
                let _ = writeln!(stdout, "{resp}");
                let _ = stdout.flush();
            }
            "complete" => {
                let code = req
                    .get("code")
                    .and_then(|v| v.as_str())
                    .or_else(|| req.get("prefix").and_then(|v| v.as_str()))
                    .or_else(|| params.and_then(|p| p.get("code")).and_then(|v| v.as_str()))
                    .unwrap_or("");
                let cursor_pos = req
                    .get("cursor_pos")
                    .and_then(|v| v.as_u64())
                    .or_else(|| {
                        params
                            .and_then(|p| p.get("cursor_pos"))
                            .and_then(|v| v.as_u64())
                    })
                    .map(|n| n as usize);
                let (cursor_start, cursor_end, prefix) =
                    extract_completion_prefix(code, cursor_pos);
                let matches = collect_completions(&session, prefix);
                let resp = json!({
                    "id": id,
                    "ok": true,
                    "matches": matches,
                    "cursor_start": cursor_start,
                    "cursor_end": cursor_end,
                });
                let _ = writeln!(stdout, "{resp}");
                let _ = stdout.flush();
            }
            "kernel_info" | "ping" | "status" => {
                let resp = json!({
                    "id": id,
                    "ok": true,
                    "language": "oven",
                    "version": env!("CARGO_PKG_VERSION"),
                    "execution_count": execution_count,
                });
                let _ = writeln!(stdout, "{resp}");
                let _ = stdout.flush();
            }
            "reset" => {
                session = Session::new(opts.clone());
                execution_count = 0;
                let resp = json!({
                    "id": id,
                    "ok": true,
                    "status": "reset",
                });
                let _ = writeln!(stdout, "{resp}");
                let _ = stdout.flush();
            }
            "shutdown" | "quit" | "exit" => {
                let resp = json!({
                    "id": id,
                    "ok": true,
                    "status": "shutdown",
                });
                let _ = writeln!(stdout, "{resp}");
                let _ = stdout.flush();
                break;
            }
            other => {
                let resp = json!({
                    "id": id,
                    "ok": false,
                    "error": format!("unknown kernel method `{other}`"),
                });
                let _ = writeln!(stdout, "{resp}");
                let _ = stdout.flush();
            }
        }
    }

    0
}

fn truncate_cell_summary(s: &str, max_chars: usize) -> String {
    let single_line = s.replace('\n', " | ");
    if single_line.chars().count() <= max_chars {
        single_line
    } else {
        let head: String = single_line.chars().take(max_chars.saturating_sub(1)).collect();
        format!("{head}…")
    }
}

pub fn cmd_kernel(
    notebook: Option<&Path>,
    out: Option<&Path>,
    install_jupyter: bool,
    kernelspec_dir: Option<&Path>,
    stdio: bool,
    seed: Option<&str>,
    device: &str,
    resolved: &ResolvedConfig,
    manifest_dir: Option<&Path>,
    cfg: &RenderConfig,
) -> i32 {
    if install_jupyter {
        return cmd_install_jupyter(kernelspec_dir, cfg);
    }

    if stdio {
        return cmd_stdio_kernel(seed, device, resolved, manifest_dir, cfg);
    }

    let nb_path = match notebook {
        Some(p) => p,
        None => {
            emit_io_error(
                "kernel",
                "specify a `.oven.md` notebook path, `--stdio`, or `--install-jupyter`",
                cfg,
            );
            return 1;
        }
    };

    let (display_path, source) = match read_source_file(nb_path) {
        Ok(x) => x,
        Err(e) => {
            emit_io_error(&nb_path.display().to_string(), &e, cfg);
            return 1;
        }
    };

    let mut opts = match build_eval_options(seed, device, &[]) {
        Ok(o) => o,
        Err(e) => {
            emit_io_error(&display_path, &e, cfg);
            return 1;
        }
    };
    apply_manifest_or_discovered_io_sandbox(&mut opts, Some(nb_path), resolved, manifest_dir);

    let segments = parse_literate_markdown(&source);
    let mut session = Session::new(opts);
    let t_total = Instant::now();
    let mut reports = Vec::new();

    for seg in &segments {
        if let MdSegment::CodeCell(cell) = seg {
            let rep = execute_cell(
                &mut session,
                cell.index,
                cell.start_line,
                &cell.lang,
                &cell.code,
            );
            reports.push(rep);
        }
    }

    let total_elapsed_ms = t_total.elapsed().as_secs_f64() * 1000.0;
    let total_cells = reports.len();
    let passed_cells = reports.iter().filter(|r| r.ok).count();
    let failed_cells = total_cells.saturating_sub(passed_cells);
    let all_ok = failed_cells == 0;

    if let Some(out_path) = out {
        if let Some(parent) = out_path.parent()
            && !parent.as_os_str().is_empty()
            && let Err(e) = fs::create_dir_all(parent)
        {
            emit_io_error(
                &out_path.display().to_string(),
                &format!("failed to create output directory: {e}"),
                cfg,
            );
            return 1;
        }
        let rendered_md = render_executed_markdown(&segments, &reports);
        if let Err(e) = fs::write(out_path, rendered_md) {
            emit_io_error(
                &out_path.display().to_string(),
                &format!("failed to write executed markdown: {e}"),
                cfg,
            );
            return 1;
        }
    }

    if cfg.is_sarif() {
        let mut diags = Vec::new();
        for rep in &reports {
            if !rep.ok {
                diags.push(DiagnosticEnvelope::error(
                    "E_KERNEL_CELL_FAILED",
                    OvenVerdict::Raw,
                    Span {
                        start: 0,
                        end: 0,
                        line: rep.line,
                        col: 1,
                    },
                    format!(
                        "cell #{} failed: {}",
                        rep.index,
                        rep.error.as_deref().unwrap_or("execution failed")
                    ),
                ));
            }
        }
        cfg.print_json(&crate::sarif::build_sarif("kernel", &display_path, &source, &diags));
        return if all_ok { 0 } else { 1 };
    }

    if cfg.is_json() {
        cfg.print_json(&json!({
            "ok": all_ok,
            "status": if all_ok { "PASS" } else { "FAIL" },
            "notebook": display_path,
            "out": out.map(|p| p.display().to_string()),
            "total_cells": total_cells,
            "passed_cells": passed_cells,
            "failed_cells": failed_cells,
            "elapsed_ms": total_elapsed_ms,
            "cells": reports,
        }));
        return if all_ok { 0 } else { 1 };
    }

    let badge = if all_ok {
        cfg.emerald(&format!("✓ PASS ({passed_cells}/{total_cells})"))
    } else {
        cfg.crimson(&format!("✗ FAIL ({failed_cells}/{total_cells})"))
    };
    let accent = if all_ok {
        (52, 211, 153)
    } else {
        (239, 68, 68)
    };

    let mut summary = vec![
        format!("{}  {}", cfg.dim("Notebook"), cfg.cyan(&display_path)),
        format!(
            "{}     {} total · {} passed · {} failed · {:.2} ms",
            cfg.dim("Cells"),
            total_cells,
            passed_cells,
            failed_cells,
            total_elapsed_ms
        ),
    ];
    if let Some(out_path) = out {
        summary.push(format!(
            "{}    {}",
            cfg.dim("Rendered"),
            cfg.cyan(&out_path.display().to_string())
        ));
    }

    let mut sections = vec![summary];
    if !reports.is_empty() {
        let mut table = make_table(&["Cell", "Line", "Status", "Time (ms)", "Output / Error"], cfg);
        for rep in &reports {
            let status_text = if rep.ok { "✓ PASS" } else { "✗ FAIL" };
            let status_cell = if cfg.use_color {
                let c = if rep.ok {
                    Color::Rgb {
                        r: 52,
                        g: 211,
                        b: 153,
                    }
                } else {
                    Color::Rgb {
                        r: 239,
                        g: 68,
                        b: 68,
                    }
                };
                Cell::new(status_text).fg(c)
            } else {
                Cell::new(status_text)
            };

            let detail = if let Some(err) = &rep.error {
                truncate_cell_summary(err, 56)
            } else if !rep.prints.is_empty() {
                truncate_cell_summary(&rep.prints.join(" | "), 56)
            } else if let Some(res) = &rep.result {
                truncate_cell_summary(&format!("=> {res}"), 56)
            } else {
                "ok".to_string()
            };

            table.add_row(vec![
                Cell::new(format!("#{}", rep.index)),
                Cell::new(rep.line.to_string()),
                status_cell,
                Cell::new(format!("{:.2}", rep.elapsed_ms)),
                Cell::new(detail),
            ]);
        }
        sections.push(table.to_string().lines().map(str::to_string).collect());
    }

    print!(
        "{}",
        render_card(
            "ProofOven Literate Kernel",
            &badge,
            &sections,
            cfg,
            Some(accent),
        )
    );

    if all_ok { 0 } else { 1 }
}

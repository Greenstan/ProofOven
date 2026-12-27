use proofoven_ir::{check_adequacy, lower_and_check, Severity};
use proofoven_syntax::Span;
use serde_json::{json, Value};
use std::io::{self, BufRead, Write};

fn read_lsp_message(reader: &mut impl BufRead) -> io::Result<Option<Value>> {
    let mut content_length: Option<usize> = None;
    let mut header_line = String::new();
    loop {
        header_line.clear();
        let n = reader.read_line(&mut header_line)?;
        if n == 0 {
            return Ok(None);
        }
        let trimmed = header_line.trim();
        if trimmed.is_empty() {
            break;
        }
        if let Some((k, v)) = trimmed.split_once(':')
            && k.eq_ignore_ascii_case("Content-Length")
        {
            content_length = v.trim().parse::<usize>().ok();
        }
    }

    let len = match content_length {
        Some(l) => l,
        None => {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "missing Content-Length header",
            ));
        }
    };
    let mut body = vec![0u8; len];
    reader.read_exact(&mut body)?;
    let msg: Value = serde_json::from_slice(&body)
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
    Ok(Some(msg))
}

fn write_lsp_message(writer: &mut impl Write, payload: &Value) -> io::Result<()> {
    let bytes = serde_json::to_vec(payload)
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
    write!(writer, "Content-Length: {}\r\n\r\n", bytes.len())?;
    writer.write_all(&bytes)?;
    writer.flush()
}

fn span_to_lsp_range(source: &str, span: Span) -> Value {
    let (start_line, start_col) = if span.line > 0 {
        (span.line.saturating_sub(1), span.col.saturating_sub(1))
    } else {
        let (l, c) = crate::render::offset_to_line_col(source, span.start);
        (l.saturating_sub(1), c.saturating_sub(1))
    };
    let width = span.end.saturating_sub(span.start).max(1);
    json!({
        "start": { "line": start_line, "character": start_col },
        "end":   { "line": start_line, "character": start_col + width },
    })
}

fn analyze_for_lsp(text: &str) -> Vec<Value> {
    let ast = match proofoven_syntax::parse(text) {
        Ok(a) => a,
        Err(errs) => {
            return errs
                .into_iter()
                .map(|e| {
                    json!({
                        "range": span_to_lsp_range(text, e.span),
                        "severity": 1,
                        "code": e.code,
                        "source": "proofoven",
                        "message": e.message,
                    })
                })
                .collect();
        }
    };

    let compiled = lower_and_check(ast);
    let mut diags = compiled.diagnostics;
    diags.extend(check_adequacy(&compiled.ir));
    let diags = crate::common::dedup_diagnostics(diags);

    diags
        .into_iter()
        .map(|d| {
            let sev = match d.severity {
                Severity::Error => 1,
                Severity::Warning => 2,
                Severity::Note => 3,
            };
            json!({
                "range": span_to_lsp_range(text, d.primary_span),
                "severity": sev,
                "code": d.code,
                "source": "proofoven",
                "message": d.message,
            })
        })
        .collect()
}

pub fn cmd_lsp(_stdio: bool) -> i32 {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut reader = io::BufReader::new(stdin.lock());
    let mut writer = io::BufWriter::new(stdout.lock());
    let mut shutdown_requested = false;

    loop {
        let msg = match read_lsp_message(&mut reader) {
            Ok(Some(m)) => m,
            Ok(None) => return if shutdown_requested { 0 } else { 1 },
            Err(e) => {
                eprintln!("oven-lsp read error: {e}");
                return 1;
            }
        };

        let method = msg.get("method").and_then(Value::as_str).unwrap_or("");
        let id = msg.get("id").cloned();

        match method {
            "initialize" => {
                let resp = json!({
                    "jsonrpc": "2.0",
                    "id": id.unwrap_or(Value::Null),
                    "result": {
                        "capabilities": {
                            "textDocumentSync": 1,
                        },
                        "serverInfo": {
                            "name": "oven-lsp",
                            "version": env!("CARGO_PKG_VERSION"),
                        }
                    }
                });
                if write_lsp_message(&mut writer, &resp).is_err() {
                    return 1;
                }
            }
            "initialized" => {}
            "textDocument/didOpen" => {
                if let Some(doc) = msg.pointer("/params/textDocument") {
                    let uri = doc.get("uri").and_then(Value::as_str).unwrap_or("");
                    let text = doc.get("text").and_then(Value::as_str).unwrap_or("");
                    let diagnostics = analyze_for_lsp(text);
                    let notif = json!({
                        "jsonrpc": "2.0",
                        "method": "textDocument/publishDiagnostics",
                        "params": {
                            "uri": uri,
                            "diagnostics": diagnostics,
                        }
                    });
                    if write_lsp_message(&mut writer, &notif).is_err() {
                        return 1;
                    }
                }
            }
            "textDocument/didChange" => {
                let uri = msg
                    .pointer("/params/textDocument/uri")
                    .and_then(Value::as_str)
                    .unwrap_or("");
                let text = msg
                    .pointer("/params/contentChanges/0/text")
                    .and_then(Value::as_str)
                    .unwrap_or("");
                let diagnostics = analyze_for_lsp(text);
                let notif = json!({
                    "jsonrpc": "2.0",
                    "method": "textDocument/publishDiagnostics",
                    "params": {
                        "uri": uri,
                        "diagnostics": diagnostics,
                    }
                });
                if write_lsp_message(&mut writer, &notif).is_err() {
                    return 1;
                }
            }
            "textDocument/didClose" => {
                let uri = msg
                    .pointer("/params/textDocument/uri")
                    .and_then(Value::as_str)
                    .unwrap_or("");
                let notif = json!({
                    "jsonrpc": "2.0",
                    "method": "textDocument/publishDiagnostics",
                    "params": {
                        "uri": uri,
                        "diagnostics": [],
                    }
                });
                if write_lsp_message(&mut writer, &notif).is_err() {
                    return 1;
                }
            }
            "shutdown" => {
                shutdown_requested = true;
                let resp = json!({
                    "jsonrpc": "2.0",
                    "id": id.unwrap_or(Value::Null),
                    "result": Value::Null,
                });
                if write_lsp_message(&mut writer, &resp).is_err() {
                    return 1;
                }
            }
            "exit" => {
                return if shutdown_requested { 0 } else { 1 };
            }
            _ => {
                if let Some(req_id) = id {
                    let resp = json!({
                        "jsonrpc": "2.0",
                        "id": req_id,
                        "error": {
                            "code": -32601,
                            "message": format!("method not found: {method}"),
                        }
                    });
                    if write_lsp_message(&mut writer, &resp).is_err() {
                        return 1;
                    }
                }
            }
        }
    }
}

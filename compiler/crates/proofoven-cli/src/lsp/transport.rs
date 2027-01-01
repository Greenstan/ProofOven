use super::position::span_to_lsp_range;
use proofoven_ir::{check_adequacy, lower_and_check, Severity, TypedIr};
use proofoven_syntax::SourceFile;
use serde_json::{json, Value};
use std::io::{self, BufRead, Write};

pub(super) fn read_lsp_message(reader: &mut impl BufRead) -> io::Result<Option<Value>> {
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

pub(super) fn write_lsp_message(writer: &mut impl Write, payload: &Value) -> io::Result<()> {
    let bytes = serde_json::to_vec(payload)
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
    write!(writer, "Content-Length: {}\r\n\r\n", bytes.len())?;
    writer.write_all(&bytes)?;
    writer.flush()
}

pub(super) fn analyze_for_lsp(text: &str) -> (Option<SourceFile>, Option<TypedIr>, Vec<Value>) {
    let ast = match proofoven_syntax::parse(text) {
        Ok(a) => a,
        Err(errs) => {
            let diags = errs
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
            return (None, None, diags);
        }
    };

    let compiled = lower_and_check(ast.clone());
    let mut diags = compiled.diagnostics;
    diags.extend(check_adequacy(&compiled.ir));
    let diags = crate::common::dedup_diagnostics(diags);

    let json_diags = diags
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
        .collect();
    (Some(ast), Some(compiled.ir), json_diags)
}

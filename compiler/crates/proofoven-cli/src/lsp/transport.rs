use super::position::span_to_lsp_range;
use proofoven_cryptanalysis::plugin_registry::DetectorRegistry;
use proofoven_ir::{check_adequacy, lower_and_check, Severity, TypedIr};
use proofoven_syntax::SourceFile;
use serde_json::{json, Value};
use std::io::{self, BufRead, Write};
use std::path::PathBuf;

fn file_uri_to_path(uri: &str) -> Option<PathBuf> {
    let raw = uri.strip_prefix("file://")?;
    let mut bytes = Vec::with_capacity(raw.len());
    let raw_bytes = raw.as_bytes();
    let mut i = 0usize;
    while i < raw_bytes.len() {
        if raw_bytes[i] == b'%'
            && i + 2 < raw_bytes.len()
            && let (Some(h), Some(l)) = (
                (raw_bytes[i + 1] as char).to_digit(16),
                (raw_bytes[i + 2] as char).to_digit(16),
            )
        {
            bytes.push(((h << 4) | l) as u8);
            i += 3;
        } else {
            bytes.push(raw_bytes[i]);
            i += 1;
        }
    }
    let decoded = String::from_utf8(bytes).ok()?;
    let path = PathBuf::from(decoded);
    if path.exists() { Some(path) } else { None }
}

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

pub(super) fn analyze_for_lsp_with_uri(
    uri: Option<&str>,
    text: &str,
) -> (Option<SourceFile>, Option<TypedIr>, Vec<Value>) {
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
    diags.extend(DetectorRegistry::validate_oven_plugins(&ast));
    diags.extend(crate::bake::validate_claim_notion_resolution(
        &ast,
        &compiled.ir,
    ));
    if let Some(path) = uri.and_then(file_uri_to_path) {
        diags.extend(crate::compile::validate_file_imports(
            &path,
            &ast,
            compiled.ir.level,
            None,
            None,
        ));
    }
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

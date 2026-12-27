use crate::common::{effect_label, short_digest};
use proofoven_ir::{
    check_adequacy, lookup_primitive, lower_and_check, PrimitiveInfo, PrimitiveStatus, Severity,
    TypedIr,
};
use proofoven_syntax::Span;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::io::{self, BufRead, Write};

struct CachedDoc {
    blake3_hex: String,
    text: String,
    ir: Option<TypedIr>,
    diagnostics: Vec<Value>,
}

#[derive(Default)]
pub struct LspState {
    cache: BTreeMap<String, CachedDoc>,
    pub cache_hits: usize,
    pub shutdown_requested: bool,
}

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

fn analyze_for_lsp(text: &str) -> (Option<TypedIr>, Vec<Value>) {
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
            return (None, diags);
        }
    };

    let compiled = lower_and_check(ast);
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
    (Some(compiled.ir), json_diags)
}

fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn ident_at_position(text: &str, line: usize, character: usize) -> Option<String> {
    let target_line = text.lines().nth(line)?;
    let bytes = target_line.as_bytes();
    if bytes.is_empty() {
        return None;
    }
    let mut idx = character.min(bytes.len().saturating_sub(1));
    if !is_ident_byte(bytes[idx]) {
        if character > 0 && character <= bytes.len() && is_ident_byte(bytes[character - 1]) {
            idx = character - 1;
        } else {
            return None;
        }
    }
    let mut start = idx;
    while start > 0 && is_ident_byte(bytes[start - 1]) {
        start -= 1;
    }
    let mut end = idx + 1;
    while end < bytes.len() && is_ident_byte(bytes[end]) {
        end += 1;
    }
    Some(target_line[start..end].to_string())
}

fn format_effects(ir: &TypedIr) -> String {
    if ir.effects.is_empty() {
        "Pure".to_string()
    } else {
        ir.effects
            .iter()
            .map(effect_label)
            .collect::<Vec<_>>()
            .join(", ")
    }
}

fn build_hover_markdown(ir: &TypedIr, ident: &str) -> Option<String> {
    let bigo = ir.bigo_estimates.iter().find(|b| b.target == ident);
    let mut lines: Vec<String> = Vec::new();
    let mut found = false;

    if let Some(item) = ir.alglatq_items.iter().find(|i| i.name == ident) {
        found = true;
        lines.push(format!("### `{}` (*{} · AlgLatQIR*)", item.name, item.kind));
        if !item.params.is_empty() {
            lines.push(format!("- **Params**: `{}`", item.params.join(", ")));
        }
        if let Some(ref dev) = item.device_hint {
            lines.push(format!("- **Device Hint**: `{dev}`"));
        }
    } else if let Some(item) = ir.bitword_items.iter().find(|i| i.name == ident) {
        found = true;
        lines.push(format!("### `{}` (*{} · BitWordIR*)", item.name, item.kind));
        lines.push(format!(
            "- **Constant-Time**: `{}`",
            if item.constant_time { "yes" } else { "no" }
        ));
    } else if let Some(item) = ir.proto_items.iter().find(|i| i.name == ident) {
        found = true;
        lines.push(format!("### `{}` (*Protocol · ProtoIR*)", item.name));
        if let Some(ref real) = item.realizes {
            lines.push(format!("- **Realizes**: `{real}`"));
        }
        lines.push(format!(
            "- **Parties**: `{}` · **Rounds**: `{}` · **Stateful**: `{}`",
            item.parties.join(", "),
            item.rounds_expr,
            item.stateful
        ));
        lines.push(format!(
            "- **Guards**: verify=`{}`, replay_guard=`{}`",
            item.has_verify, item.has_replay_guard
        ));
        if let Some(ref threat) = item.threat {
            lines.push(format!("- **Threat**: `{threat}`"));
        }
        if !item.assuming.is_empty() {
            lines.push(format!("- **Assumptions**: {}", item.assuming.join(", ")));
        }
        if !item.requires.is_empty() {
            lines.push(format!("- **Requires**: {}", item.requires.join(", ")));
        }
    } else if let Some(item) = ir.zktx_items.iter().find(|i| i.name == ident) {
        found = true;
        lines.push(format!("### `{}` (*zk_tx*)", item.name));
        lines.push(format!(
            "- **Public Inputs**: `{}`",
            if item.public_inputs.is_empty() {
                "none".to_string()
            } else {
                item.public_inputs.join(", ")
            }
        ));
        lines.push(format!(
            "- **Private Witnesses**: `{}`",
            if item.private_witnesses.is_empty() {
                "none".to_string()
            } else {
                item.private_witnesses.join(", ")
            }
        ));
        lines.push(format!("- **Constraints**: `{}`", item.constraint_count));
    } else if let Some(item) = ir.theorem_items.iter().find(|i| i.name == ident) {
        found = true;
        lines.push(format!("### `{}` (*Theorem*)", item.name));
        if let Some(ref claim) = item.claim {
            lines.push(format!("- **Claim**: `{claim}`"));
        }
        if let Some(ref bound) = item.bound {
            lines.push(format!("- **Bound**: `{bound}`"));
        }
        lines.push(format!(
            "- **Hops**: `{}` · **Open Admits**: `{}`",
            item.hop_count, item.admit_count
        ));
        if let Some(ref threat) = item.threat {
            lines.push(format!("- **Threat**: `{threat}`"));
        }
        if !item.assuming.is_empty() {
            lines.push(format!("- **Assumptions**: {}", item.assuming.join(", ")));
        }
        if !item.requires.is_empty() {
            lines.push(format!("- **Requires**: {}", item.requires.join(", ")));
        }
    } else if let Some(est) = bigo {
        found = true;
        lines.push(format!("### `{}` (*Symbol*)", est.target));
    } else if let Some(prim) = lookup_primitive(ident) {
        return Some(format_primitive_hover_markdown(prim));
    }

    if !found {
        return None;
    }

    if let Some(est) = bigo {
        let mut bigo_line = format!(
            "- **Big-O**: Time `{}`, Rounds `{}`, Queries `{}`, Space `{}`",
            est.time, est.rounds, est.queries, est.space
        );
        if let Some(ref decl) = est.declared_cost {
            let status = if est.matches_declared { "match" } else { "mismatch" };
            bigo_line.push_str(&format!(" (declared `{decl}`: {status})"));
        }
        lines.push(bigo_line);
    }

    lines.push(format!("- **Effects**: `{}`", format_effects(ir)));
    lines.push(format!(
        "- **IR Digest**: `{}`",
        short_digest(&ir.blake3_digest)
    ));
    Some(lines.join("\n"))
}

fn format_primitive_hover_markdown(prim: &PrimitiveInfo) -> String {
    let status_badge = match prim.status {
        PrimitiveStatus::Recommended => "✓ **RECOMMENDED**",
        PrimitiveStatus::Legacy => "⚠ **LEGACY / DEPRECATED**",
        PrimitiveStatus::Broken => "🔥 **BROKEN** (Do Not Use)",
    };
    let mut lines = vec![
        format!("### `{}` (*{} · Stdlib Primitive*)", prim.name, prim.category),
        format!("- **Security Status**: {status_badge}"),
        format!("- **Classical Security**: `{}`", prim.classical_bits),
        format!("- **Quantum Security**: `{}`", prim.quantum_bits),
        format!("- **Known Attacks**: {}", prim.known_attacks),
        format!("- **Replacement**: {}", prim.replacement),
    ];
    if !prim.broken_assumption.is_empty() {
        lines.push(format!("- **Broken Assumption**: {}", prim.broken_assumption));
    }
    lines.join("\n")
}

fn collect_inlay_hints(text: &str, start_line: usize, end_line: usize) -> Vec<Value> {
    const SYMBOLS: &[(&str, &str, &str)] = &[
        ("==>", "⇒", "implication (==>)"),
        ("<-$", "←$", "uniform random sample (<-$)"),
        ("->", "→", "send / maps-to (->)"),
        ("<=", "≤", "less than or equal (<=)"),
        (">=", "≥", "greater than or equal (>=)"),
    ];
    const WORDS: &[(&str, &str, &str)] = &[
        ("xor", "⊕", "bitwise XOR (xor)"),
        ("delta", "δ", "delta parameter (δ)"),
        ("lambda", "λ", "security parameter (λ)"),
    ];

    let mut hints = Vec::new();
    for (line_idx, line) in text.lines().enumerate() {
        if line_idx < start_line || line_idx > end_line {
            continue;
        }
        let bytes = line.as_bytes();
        let mut i = 0usize;
        let mut in_str = false;
        while i < bytes.len() {
            let b = bytes[i];
            if in_str {
                if b == b'\\' && i + 1 < bytes.len() {
                    i += 2;
                    continue;
                }
                if b == b'"' {
                    in_str = false;
                }
                i += 1;
                continue;
            }
            if b == b'"' {
                in_str = true;
                i += 1;
                continue;
            }
            if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
                break; // skip rest of line comment
            }

            let rest = &line[i..];
            let mut matched = false;
            for (pat, label, tooltip) in SYMBOLS {
                if rest.starts_with(pat) {
                    let end_col = i + pat.len();
                    hints.push(json!({
                        "position": { "line": line_idx, "character": end_col },
                        "label": label,
                        "kind": 2,
                        "tooltip": tooltip,
                        "paddingLeft": false,
                        "paddingRight": true,
                    }));
                    i = end_col;
                    matched = true;
                    break;
                }
            }
            if matched {
                continue;
            }

            let prev_is_ident = i > 0 && is_ident_byte(bytes[i - 1]);
            if !prev_is_ident {
                for (word, label, tooltip) in WORDS {
                    if rest.starts_with(word) {
                        let end_col = i + word.len();
                        let next_is_ident = end_col < bytes.len() && is_ident_byte(bytes[end_col]);
                        if !next_is_ident {
                            hints.push(json!({
                                "position": { "line": line_idx, "character": end_col },
                                "label": label,
                                "kind": 2,
                                "tooltip": tooltip,
                                "paddingLeft": false,
                                "paddingRight": true,
                            }));
                            i = end_col;
                            matched = true;
                            break;
                        }
                    }
                }
            }
            if !matched {
                i += 1;
            }
        }
    }
    hints
}

fn collect_code_lenses(uri: &str, text: &str) -> Vec<Value> {
    let mut lenses = Vec::new();
    for (line_idx, line) in text.lines().enumerate() {
        let trimmed_start = line.len() - line.trim_start().len();
        let trimmed = &line[trimmed_start..];
        if trimmed.starts_with("//") {
            continue;
        }
        let rest_opt = trimmed
            .strip_prefix("theorem ")
            .or_else(|| trimmed.strip_prefix("lemma "));
        if let Some(rest) = rest_opt {
            let name_offset_in_trimmed = trimmed.len() - rest.len();
            let rest_trimmed = rest.trim_start();
            let leading_ws = rest.len() - rest_trimmed.len();
            let name_len = rest_trimmed
                .bytes()
                .take_while(|b| is_ident_byte(*b))
                .count();
            if name_len > 0 {
                let name = &rest_trimmed[..name_len];
                let start_char = trimmed_start + name_offset_in_trimmed + leading_ws;
                let end_char = start_char + name_len;
                lenses.push(json!({
                    "range": {
                        "start": { "line": line_idx, "character": start_char },
                        "end": { "line": line_idx, "character": end_char },
                    },
                    "command": {
                        "title": format!("▶ Bake Theorem ({name})"),
                        "command": "proofoven.bakeTheorem",
                        "arguments": [uri, name],
                    }
                }));
            }
        }
    }
    lenses
}

impl LspState {
    pub fn update_document(&mut self, uri: &str, text: &str) -> (bool, Vec<Value>) {
        let digest = blake3::hash(text.as_bytes()).to_hex().to_string();
        if let Some(existing) = self.cache.get(uri)
            && existing.blake3_hex == digest
        {
            self.cache_hits += 1;
            return (true, existing.diagnostics.clone());
        }
        let (ir, diagnostics) = analyze_for_lsp(text);
        self.cache.insert(
            uri.to_string(),
            CachedDoc {
                blake3_hex: digest,
                text: text.to_string(),
                ir,
                diagnostics: diagnostics.clone(),
            },
        );
        (false, diagnostics)
    }

    pub fn cached_digest(&self, uri: &str) -> Option<&str> {
        self.cache.get(uri).map(|d| d.blake3_hex.as_str())
    }

    pub fn handle_message(&mut self, msg: &Value) -> (Vec<Value>, Option<i32>) {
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
                            "hoverProvider": true,
                            "inlayHintProvider": true,
                            "codeLensProvider": {
                                "resolveProvider": false,
                            },
                        },
                        "serverInfo": {
                            "name": "oven-lsp",
                            "version": env!("CARGO_PKG_VERSION"),
                        }
                    }
                });
                (vec![resp], None)
            }
            "initialized" => (Vec::new(), None),
            "textDocument/didOpen" => {
                if let Some(doc) = msg.pointer("/params/textDocument") {
                    let uri = doc.get("uri").and_then(Value::as_str).unwrap_or("");
                    let text = doc.get("text").and_then(Value::as_str).unwrap_or("");
                    let (_hit, diagnostics) = self.update_document(uri, text);
                    let notif = json!({
                        "jsonrpc": "2.0",
                        "method": "textDocument/publishDiagnostics",
                        "params": {
                            "uri": uri,
                            "diagnostics": diagnostics,
                        }
                    });
                    (vec![notif], None)
                } else {
                    (Vec::new(), None)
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
                let (_hit, diagnostics) = self.update_document(uri, text);
                let notif = json!({
                    "jsonrpc": "2.0",
                    "method": "textDocument/publishDiagnostics",
                    "params": {
                        "uri": uri,
                        "diagnostics": diagnostics,
                    }
                });
                (vec![notif], None)
            }
            "textDocument/didClose" => {
                let uri = msg
                    .pointer("/params/textDocument/uri")
                    .and_then(Value::as_str)
                    .unwrap_or("");
                self.cache.remove(uri);
                let notif = json!({
                    "jsonrpc": "2.0",
                    "method": "textDocument/publishDiagnostics",
                    "params": {
                        "uri": uri,
                        "diagnostics": [],
                    }
                });
                (vec![notif], None)
            }
            "textDocument/hover" => {
                let uri = msg
                    .pointer("/params/textDocument/uri")
                    .and_then(Value::as_str)
                    .unwrap_or("");
                let line = msg
                    .pointer("/params/position/line")
                    .and_then(Value::as_u64)
                    .unwrap_or(0) as usize;
                let character = msg
                    .pointer("/params/position/character")
                    .and_then(Value::as_u64)
                    .unwrap_or(0) as usize;

                let result = self
                    .cache
                    .get(uri)
                    .and_then(|doc| {
                        let ident = ident_at_position(&doc.text, line, character)?;
                        let md = if let Some(ir) = doc.ir.as_ref() {
                            build_hover_markdown(ir, &ident)
                        } else {
                            lookup_primitive(&ident).map(format_primitive_hover_markdown)
                        }?;
                        Some(json!({
                            "contents": {
                                "kind": "markdown",
                                "value": md,
                            }
                        }))
                    })
                    .unwrap_or(Value::Null);

                let resp = json!({
                    "jsonrpc": "2.0",
                    "id": id.unwrap_or(Value::Null),
                    "result": result,
                });
                (vec![resp], None)
            }
            "textDocument/inlayHint" => {
                let uri = msg
                    .pointer("/params/textDocument/uri")
                    .and_then(Value::as_str)
                    .unwrap_or("");
                let start_line = msg
                    .pointer("/params/range/start/line")
                    .and_then(Value::as_u64)
                    .unwrap_or(0) as usize;
                let end_line = msg
                    .pointer("/params/range/end/line")
                    .and_then(Value::as_u64)
                    .unwrap_or(u64::MAX) as usize;

                let hints = self
                    .cache
                    .get(uri)
                    .map(|doc| collect_inlay_hints(&doc.text, start_line, end_line))
                    .unwrap_or_default();

                let resp = json!({
                    "jsonrpc": "2.0",
                    "id": id.unwrap_or(Value::Null),
                    "result": hints,
                });
                (vec![resp], None)
            }
            "textDocument/codeLens" => {
                let uri = msg
                    .pointer("/params/textDocument/uri")
                    .and_then(Value::as_str)
                    .unwrap_or("");
                let lenses = self
                    .cache
                    .get(uri)
                    .map(|doc| collect_code_lenses(uri, &doc.text))
                    .unwrap_or_default();
                let resp = json!({
                    "jsonrpc": "2.0",
                    "id": id.unwrap_or(Value::Null),
                    "result": lenses,
                });
                (vec![resp], None)
            }
            "shutdown" => {
                self.shutdown_requested = true;
                let resp = json!({
                    "jsonrpc": "2.0",
                    "id": id.unwrap_or(Value::Null),
                    "result": Value::Null,
                });
                (vec![resp], None)
            }
            "exit" => (Vec::new(), Some(if self.shutdown_requested { 0 } else { 1 })),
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
                    (vec![resp], None)
                } else {
                    (Vec::new(), None)
                }
            }
        }
    }
}

pub fn cmd_lsp(_stdio: bool) -> i32 {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut reader = io::BufReader::new(stdin.lock());
    let mut writer = io::BufWriter::new(stdout.lock());
    let mut state = LspState::default();

    loop {
        let msg = match read_lsp_message(&mut reader) {
            Ok(Some(m)) => m,
            Ok(None) => return if state.shutdown_requested { 0 } else { 1 },
            Err(e) => {
                eprintln!("oven-lsp read error: {e}");
                return 1;
            }
        };

        let (outbound, exit_code) = state.handle_message(&msg);
        for payload in outbound {
            if write_lsp_message(&mut writer, &payload).is_err() {
                return 1;
            }
        }
        if let Some(code) = exit_code {
            return code;
        }
    }
}

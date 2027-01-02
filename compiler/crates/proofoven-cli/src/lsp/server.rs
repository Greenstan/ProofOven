use super::code_actions::{
    collect_code_actions, CODE_ACTION_KIND_QUICKFIX, CODE_ACTION_KIND_REFACTOR_REWRITE,
};
use super::hints::{collect_code_lenses, collect_inlay_hints};
use super::hover::{
    build_hover_markdown, build_scheme_member_hover_markdown, build_scheme_summary_hover_markdown,
    enclosing_module_prefix,
    format_primitive_hover_markdown,
};
use super::position::qualified_ident_at_position;
use super::symbols::collect_document_symbols;
use super::transport::{analyze_for_lsp_with_uri, read_lsp_message, write_lsp_message};
use proofoven_ir::{lookup_primitive, TypedIr};
use proofoven_syntax::SourceFile;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::io;

struct CachedDoc {
    blake3_hex: String,
    text: String,
    ast: Option<SourceFile>,
    ir: Option<TypedIr>,
    diagnostics: Vec<Value>,
}

#[derive(Default)]
pub struct LspState {
    cache: BTreeMap<String, CachedDoc>,
    pub cache_hits: usize,
    pub shutdown_requested: bool,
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
        let (ast, ir, diagnostics) = analyze_for_lsp_with_uri(Some(uri), text);
        self.cache.insert(
            uri.to_string(),
            CachedDoc {
                blake3_hex: digest,
                text: text.to_string(),
                ast,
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
                            "documentSymbolProvider": true,
                            "inlayHintProvider": true,
                            "codeLensProvider": {
                                "resolveProvider": false,
                            },
                            "codeActionProvider": {
                                "codeActionKinds": [
                                    CODE_ACTION_KIND_REFACTOR_REWRITE,
                                    CODE_ACTION_KIND_QUICKFIX,
                                ],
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
            "textDocument/documentSymbol" => {
                let uri = msg
                    .pointer("/params/textDocument/uri")
                    .and_then(Value::as_str)
                    .unwrap_or("");
                let symbols = self
                    .cache
                    .get(uri)
                    .and_then(|doc| {
                        let ast = doc.ast.as_ref()?;
                        Some(collect_document_symbols(&doc.text, ast))
                    })
                    .unwrap_or_default();
                let resp = json!({
                    "jsonrpc": "2.0",
                    "id": id.unwrap_or(Value::Null),
                    "result": symbols,
                });
                (vec![resp], None)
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
                        let (qualifier, ident) =
                            qualified_ident_at_position(&doc.text, line, character)?;
                        let scheme_member_md = doc.ast.as_ref().and_then(|ast| {
                            build_scheme_member_hover_markdown(
                                ast,
                                &doc.text,
                                line,
                                character,
                                qualifier.as_deref(),
                                &ident,
                            )
                        });
                        let enclosing_mod = doc.ast.as_ref().and_then(|ast| {
                            enclosing_module_prefix(ast, &doc.text, line, character)
                        });
                        let md = scheme_member_md
                            .or_else(|| {
                                if let Some(ir) = doc.ir.as_ref() {
                                    build_hover_markdown(
                                        ir,
                                        &ident,
                                        qualifier.as_deref(),
                                        enclosing_mod.as_deref(),
                                    )
                                } else {
                                    lookup_primitive(&ident).map(format_primitive_hover_markdown)
                                }
                            })
                            .or_else(|| {
                                if qualifier.is_none() {
                                    doc.ast.as_ref().and_then(|ast| {
                                        build_scheme_summary_hover_markdown(ast, &doc.text, &ident)
                                    })
                                } else {
                                    None
                                }
                            })?;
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
            "textDocument/codeAction" => {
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
                    .map(|v| v as usize)
                    .unwrap_or(start_line);
                let (req_start_line, req_end_line) = if start_line <= end_line {
                    (start_line, end_line)
                } else {
                    (end_line, start_line)
                };
                let only_kinds: Option<Vec<String>> = msg
                    .pointer("/params/context/only")
                    .and_then(Value::as_array)
                    .map(|arr| {
                        arr.iter()
                            .filter_map(Value::as_str)
                            .map(str::to_string)
                            .collect()
                    });

                let actions = self
                    .cache
                    .get(uri)
                    .and_then(|doc| {
                        let ast = doc.ast.as_ref()?;
                        Some(collect_code_actions(
                            uri,
                            &doc.text,
                            ast,
                            &doc.diagnostics,
                            req_start_line,
                            req_end_line,
                            only_kinds.as_deref(),
                        ))
                    })
                    .unwrap_or_default();

                let resp = json!({
                    "jsonrpc": "2.0",
                    "id": id.unwrap_or(Value::Null),
                    "result": actions,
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

pub fn cmd_lsp(stdio: bool) -> i32 {
    if !stdio {
        eprintln!("oven lsp: only stdio transport is supported (`--stdio=false` / `--no-stdio` is unavailable)");
        return 1;
    }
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

use crate::common::{effect_label, short_digest};
use proofoven_ir::{
    check_adequacy, lookup_primitive, lower_and_check, PrimitiveInfo, PrimitiveStatus, Severity,
    TypedIr,
};
use proofoven_syntax::{
    BinOp, Expr, Param, Pattern, SourceFile, Span, Spanned, Stmt, TopDecl, TypeArg, TypeExpr,
    UnaryOp,
};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, BufRead, Write};

const CODE_ACTION_KIND_REFACTOR_REWRITE: &str = "refactor.rewrite";
const CODE_ACTION_KIND_QUICKFIX: &str = "quickfix";

const SCHEME_ROLE_SUFFIXES: &[(&str, &str)] = &[
    ("_encrypt", "encrypt"),
    ("_decrypt", "decrypt"),
    ("_encapsulate", "encapsulate"),
    ("_decapsulate", "decapsulate"),
    ("_keygen", "keygen"),
    ("_verify", "verify"),
    ("_encode", "encode"),
    ("_decode", "decode"),
    ("_encaps", "encapsulate"),
    ("_decaps", "decapsulate"),
    ("_sign", "sign"),
    ("_enc", "encrypt"),
    ("_dec", "decrypt"),
    ("_gen", "keygen"),
    ("_tag", "tag"),
    ("_mac", "tag"),
];

const SYMBOL_MODULE: u32 = 2;
const SYMBOL_CLASS: u32 = 5;
const SYMBOL_METHOD: u32 = 6;
const SYMBOL_ENUM: u32 = 10;
const SYMBOL_INTERFACE: u32 = 11;
const SYMBOL_FUNCTION: u32 = 12;
const SYMBOL_CONSTANT: u32 = 14;
const SYMBOL_STRUCT: u32 = 23;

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

fn offset_to_lsp_pos(source: &str, offset: usize) -> (usize, usize) {
    let (line, col) = crate::render::offset_to_line_col(source, offset);
    (line.saturating_sub(1), col.saturating_sub(1))
}

fn lsp_pos_to_offset(source: &str, target_line: usize, target_char: usize) -> Option<usize> {
    let mut line = 0usize;
    let mut col = 0usize;
    for (byte_idx, ch) in source.char_indices() {
        if line == target_line && col == target_char {
            return Some(byte_idx);
        }
        if ch == '\n' {
            if line == target_line {
                return Some(byte_idx);
            }
            line += 1;
            col = 0;
        } else {
            col += 1;
        }
    }
    if line == target_line {
        Some(source.len())
    } else {
        None
    }
}

fn span_to_lsp_bounds(source: &str, span: Span) -> ((usize, usize), (usize, usize)) {
    if span.end > span.start || (span.start > 0 && span.start <= source.len()) {
        let start_off = span.start.min(source.len());
        let end_off = span.end.max(start_off).min(source.len());
        let start = offset_to_lsp_pos(source, start_off);
        let mut end = offset_to_lsp_pos(source, end_off);
        if end < start {
            end = start;
        }
        return (start, end);
    }
    if span.line > 0 {
        let start_line = span.line.saturating_sub(1);
        let start_col = span.col.saturating_sub(1);
        let width = span.end.saturating_sub(span.start).max(1);
        return ((start_line, start_col), (start_line, start_col + width));
    }
    ((0, 0), (0, 0))
}

fn bounds_to_range_json(start: (usize, usize), end: (usize, usize)) -> Value {
    json!({
        "start": { "line": start.0, "character": start.1 },
        "end":   { "line": end.0, "character": end.1 },
    })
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

fn analyze_for_lsp(text: &str) -> (Option<SourceFile>, Option<TypedIr>, Vec<Value>) {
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

fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn qualified_ident_at_position(
    text: &str,
    line: usize,
    character: usize,
) -> Option<(Option<String>, String)> {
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
    let ident = target_line[start..end].to_string();

    let qualifier = if start >= 2 && bytes[start - 1] == b'.' && is_ident_byte(bytes[start - 2]) {
        let mut q_start = start - 2;
        while q_start > 0 && is_ident_byte(bytes[q_start - 1]) {
            q_start -= 1;
        }
        Some(target_line[q_start..start - 1].to_string())
    } else {
        None
    };

    Some((qualifier, ident))
}

fn format_expr_for_lsp(source: &str, expr: &Spanned<Expr>) -> String {
    if expr.span.end > expr.span.start
        && let Some(raw) = source.get(expr.span.start..expr.span.end)
    {
        let trimmed = raw.trim();
        if !trimmed.is_empty() && !trimmed.contains('\n') {
            return trimmed.to_string();
        }
    }
    match &expr.node {
        Expr::Int(n) => n.to_string(),
        Expr::BigInt(s) => s.clone(),
        Expr::Float(f) => f.to_string(),
        Expr::Bool(b) => b.to_string(),
        Expr::Str(s) => format!("{s:?}"),
        Expr::Bits { raw, width } => match width {
            Some(w) => format!("{raw}:{w}"),
            None => raw.clone(),
        },
        Expr::Ident(s) => s.clone(),
        Expr::Unary { op, expr: inner } => match op {
            UnaryOp::Inv => format!("{}^-1", format_expr_for_lsp(source, inner)),
            UnaryOp::Neg => format!("-{}", format_expr_for_lsp(source, inner)),
            UnaryOp::BitNot => format!("~{}", format_expr_for_lsp(source, inner)),
            UnaryOp::Not => format!("not {}", format_expr_for_lsp(source, inner)),
        },
        Expr::Binary { op, lhs, rhs } => {
            let l = format_expr_for_lsp(source, lhs);
            let r = format_expr_for_lsp(source, rhs);
            if matches!(op, BinOp::Pow) {
                format!("{l}^{r}")
            } else {
                let sym = match op {
                    BinOp::Mul => "*",
                    BinOp::Div => "/",
                    BinOp::Mod => "%",
                    BinOp::Add => "+",
                    BinOp::Sub => "-",
                    BinOp::Xor => "xor",
                    BinOp::Eq => "==",
                    BinOp::Ne => "!=",
                    BinOp::Lt => "<",
                    BinOp::Le => "<=",
                    BinOp::Gt => ">",
                    BinOp::Ge => ">=",
                    BinOp::And => "and",
                    BinOp::Or => "or",
                    BinOp::Indist => "~=",
                    BinOp::IndistComp => "~=_c",
                    BinOp::IndistStat => "~=_s",
                    BinOp::IndistPerf => "===",
                    BinOp::IsNotion => "is",
                    _ => "?",
                };
                format!("{l} {sym} {r}")
            }
        }
        Expr::Field { base, field } => format!("{}.{field}", format_expr_for_lsp(source, base)),
        Expr::Call { callee, args, .. } => {
            let arg_s = args
                .iter()
                .map(|a| {
                    let v = format_expr_for_lsp(source, &a.value);
                    match &a.name {
                        Some(n) => format!("{n} = {v}"),
                        None => v,
                    }
                })
                .collect::<Vec<_>>()
                .join(", ");
            format!("{}({arg_s})", format_expr_for_lsp(source, callee))
        }
        Expr::Tuple(elems) => {
            let inner = elems
                .iter()
                .map(|e| format_expr_for_lsp(source, e))
                .collect::<Vec<_>>()
                .join(", ");
            format!("({inner})")
        }
        Expr::List(elems) => {
            let inner = elems
                .iter()
                .map(|e| format_expr_for_lsp(source, e))
                .collect::<Vec<_>>()
                .join(", ");
            format!("[{inner}]")
        }
        _ => "...".to_string(),
    }
}

fn format_type_arg_for_lsp(source: &str, arg: &TypeArg) -> String {
    match arg {
        TypeArg::Type(t) => format_type_for_lsp(source, t),
        TypeArg::Expr(e) => format_expr_for_lsp(source, e),
        TypeArg::Named { name, value } => {
            format!("{name}: {}", format_type_arg_for_lsp(source, value))
        }
        TypeArg::Star => "*".to_string(),
    }
}

fn format_type_for_lsp(source: &str, ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::Named { path, args } => {
            let head = path.join(".");
            if args.is_empty() {
                head
            } else {
                let a = args
                    .iter()
                    .map(|arg| format_type_arg_for_lsp(source, arg))
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("{head}({a})")
            }
        }
        TypeExpr::Bits(Some(e)) => format!("Bits({})", format_expr_for_lsp(source, e)),
        TypeExpr::Bits(None) => "Bits(*)".to_string(),
        TypeExpr::Word(e) => format!("Word({})", format_expr_for_lsp(source, e)),
        TypeExpr::Array { elem, len } => match len {
            Some(e) => format!(
                "{}[{}]",
                format_type_for_lsp(source, elem),
                format_expr_for_lsp(source, e)
            ),
            None => format!("{}[*]", format_type_for_lsp(source, elem)),
        },
        TypeExpr::Tuple(elems) => {
            let inner = elems
                .iter()
                .map(|t| format_type_for_lsp(source, t))
                .collect::<Vec<_>>()
                .join(", ");
            format!("({inner})")
        }
        TypeExpr::Fn { params, ret } => {
            let ps = params
                .iter()
                .map(|t| format_type_for_lsp(source, t))
                .collect::<Vec<_>>()
                .join(", ");
            format!("fn({ps}) -> {}", format_type_for_lsp(source, ret))
        }
        TypeExpr::Circuit { input, output } => format!(
            "Circuit({} -> {})",
            format_type_for_lsp(source, input),
            format_type_for_lsp(source, output)
        ),
        TypeExpr::Share { inner, threshold } => format!(
            "Share({}, {})",
            format_type_for_lsp(source, inner),
            format_expr_for_lsp(source, threshold)
        ),
    }
}

fn format_param_for_lsp(source: &str, p: &Param) -> String {
    let mut out = String::new();
    if p.is_secparam {
        out.push_str("secparam ");
    } else if p.is_const {
        out.push_str("const ");
    }
    out.push_str(&p.name);
    if let Some(ref ty) = p.ty {
        out.push_str(": ");
        out.push_str(&format_type_for_lsp(source, ty));
    }
    if let Some(ref def) = p.default {
        out.push_str(" = ");
        out.push_str(&format_expr_for_lsp(source, def));
    }
    out
}

fn format_fn_signature(source: &str, params: &[Param], ret: Option<&TypeExpr>) -> String {
    let ps = params
        .iter()
        .map(|p| format_param_for_lsp(source, p))
        .collect::<Vec<_>>()
        .join(", ");
    match ret {
        Some(r) => format!("({ps}) -> {}", format_type_for_lsp(source, r)),
        None => format!("({ps})"),
    }
}

fn find_name_in_slice(slice: &str, name: &str) -> Option<usize> {
    if name.is_empty() {
        return None;
    }
    // Skip leading `@attr` lines so selectionRange lands on the declaration name itself.
    let mut scan_start = 0usize;
    while scan_start < slice.len() {
        let rest = &slice[scan_start..];
        let trimmed = rest.trim_start_matches([' ', '\t']);
        if trimmed.starts_with('@') {
            if let Some(nl) = rest.find('\n') {
                scan_start += nl + 1;
                continue;
            }
        }
        break;
    }

    let search = &slice[scan_start..];
    let bytes = search.as_bytes();
    let is_ident_name = name.bytes().all(is_ident_byte);
    if is_ident_name {
        let mut from = 0usize;
        while let Some(rel) = search[from..].find(name) {
            let pos = from + rel;
            let end = pos + name.len();
            let prev_ok = pos == 0 || !is_ident_byte(bytes[pos - 1]);
            let next_ok = end == bytes.len() || !is_ident_byte(bytes[end]);
            if prev_ok && next_ok {
                return Some(scan_start + pos);
            }
            from = pos + 1;
        }
    }
    search.find(name).map(|pos| scan_start + pos)
}

fn selection_bounds_for_name(
    source: &str,
    span: Span,
    name: &str,
    range_start: (usize, usize),
    range_end: (usize, usize),
) -> ((usize, usize), (usize, usize)) {
    let start_off = span.start.min(source.len());
    let end_off = span.end.max(start_off).min(source.len());
    if let Some(slice) = source.get(start_off..end_off)
        && let Some(rel) = find_name_in_slice(slice, name)
    {
        let abs_start = start_off + rel;
        let abs_end = (abs_start + name.len()).min(end_off);
        let sel_start = offset_to_lsp_pos(source, abs_start);
        let sel_end = offset_to_lsp_pos(source, abs_end);
        if sel_start >= range_start && sel_end <= range_end && sel_start <= sel_end {
            return (sel_start, sel_end);
        }
    }
    let fallback_end = if range_end.0 == range_start.0 {
        range_end
    } else {
        range_start
    };
    (range_start, fallback_end)
}

fn build_document_symbol(
    source: &str,
    span: Span,
    name: String,
    detail: String,
    kind: u32,
    children: Vec<Value>,
) -> Value {
    let (mut range_start, mut range_end) = span_to_lsp_bounds(source, span);
    // Ensure parent range always encloses all children ranges.
    for child in &children {
        if let (Some(cl), Some(cc), Some(el), Some(ec)) = (
            child.pointer("/range/start/line").and_then(Value::as_u64),
            child
                .pointer("/range/start/character")
                .and_then(Value::as_u64),
            child.pointer("/range/end/line").and_then(Value::as_u64),
            child.pointer("/range/end/character").and_then(Value::as_u64),
        ) {
            let cs = (cl as usize, cc as usize);
            let ce = (el as usize, ec as usize);
            if cs < range_start {
                range_start = cs;
            }
            if ce > range_end {
                range_end = ce;
            }
        }
    }
    let (sel_start, sel_end) =
        selection_bounds_for_name(source, span, &name, range_start, range_end);
    json!({
        "name": name,
        "detail": detail,
        "kind": kind,
        "range": bounds_to_range_json(range_start, range_end),
        "selectionRange": bounds_to_range_json(sel_start, sel_end),
        "children": children,
    })
}

fn top_decl_to_document_symbol(
    source: &str,
    decl: &Spanned<TopDecl>,
    in_scheme: bool,
) -> Option<Value> {
    let span = decl.span;
    match &decl.node {
        TopDecl::Level(_) | TopDecl::Import(_) => None,
        TopDecl::Module {
            name, params, body, ..
        } => {
            let detail = if params.is_empty() {
                String::new()
            } else {
                format_fn_signature(source, params, None)
            };
            let children = top_decls_to_document_symbols(source, body, false);
            Some(build_document_symbol(
                source,
                span,
                name.clone(),
                detail,
                SYMBOL_MODULE,
                children,
            ))
        }
        TopDecl::Scheme {
            name,
            kinds,
            bounds,
            body,
            ..
        } => {
            let detail = if !kinds.is_empty() {
                format!("is {}", kinds.join(" + "))
            } else if !bounds.is_empty() {
                format!(": {}", bounds.join(" + "))
            } else {
                String::new()
            };
            let children = top_decls_to_document_symbols(source, body, true);
            Some(build_document_symbol(
                source,
                span,
                name.clone(),
                detail,
                SYMBOL_INTERFACE,
                children,
            ))
        }
        TopDecl::SchemeAlias { name, value, .. } => {
            let detail = format!("= {}", format_expr_for_lsp(source, value));
            Some(build_document_symbol(
                source,
                span,
                name.clone(),
                detail,
                SYMBOL_METHOD,
                Vec::new(),
            ))
        }
        TopDecl::Stmt(Stmt::Assign {
            pattern: Pattern::Ident(name),
            value,
            ..
        }) if in_scheme => {
            let detail = format!("= {}", format_expr_for_lsp(source, value));
            Some(build_document_symbol(
                source,
                span,
                name.clone(),
                detail,
                SYMBOL_METHOD,
                Vec::new(),
            ))
        }
        TopDecl::Stmt(_) => None,
        TopDecl::Fn {
            name, params, ret, ..
        } => {
            let kind = if in_scheme {
                SYMBOL_METHOD
            } else {
                SYMBOL_FUNCTION
            };
            let detail = format_fn_signature(source, params, ret.as_ref());
            Some(build_document_symbol(
                source,
                span,
                name.clone(),
                detail,
                kind,
                Vec::new(),
            ))
        }
        TopDecl::Protocol { name, realizes, .. } => {
            let detail = realizes
                .as_ref()
                .map(|r| format!("realizes {}", format_expr_for_lsp(source, r)))
                .unwrap_or_else(|| "protocol".to_string());
            Some(build_document_symbol(
                source,
                span,
                name.clone(),
                detail,
                SYMBOL_CLASS,
                Vec::new(),
            ))
        }
        TopDecl::Functionality { name, .. } => Some(build_document_symbol(
            source,
            span,
            name.clone(),
            "functionality".to_string(),
            SYMBOL_INTERFACE,
            Vec::new(),
        )),
        TopDecl::Theorem { name, headers, .. } => {
            let detail = headers
                .claim
                .as_ref()
                .map(|c| format_expr_for_lsp(source, c))
                .unwrap_or_else(|| "theorem".to_string());
            Some(build_document_symbol(
                source,
                span,
                name.clone(),
                detail,
                SYMBOL_FUNCTION,
                Vec::new(),
            ))
        }
        TopDecl::Lemma { name, headers, .. } => {
            let detail = headers
                .claim
                .as_ref()
                .map(|c| format_expr_for_lsp(source, c))
                .unwrap_or_else(|| "lemma".to_string());
            Some(build_document_symbol(
                source,
                span,
                name.clone(),
                detail,
                SYMBOL_FUNCTION,
                Vec::new(),
            ))
        }
        TopDecl::Game { name, .. } => Some(build_document_symbol(
            source,
            span,
            name.clone(),
            "game".to_string(),
            SYMBOL_CLASS,
            Vec::new(),
        )),
        TopDecl::Reduction {
            name, assumption, ..
        } => {
            let detail = assumption
                .as_ref()
                .map(|a| format!("for {}", format_expr_for_lsp(source, a)))
                .unwrap_or_else(|| "reduction".to_string());
            Some(build_document_symbol(
                source,
                span,
                name.clone(),
                detail,
                SYMBOL_FUNCTION,
                Vec::new(),
            ))
        }
        TopDecl::Simulator { name, .. } => Some(build_document_symbol(
            source,
            span,
            name.clone(),
            "simulator".to_string(),
            SYMBOL_CLASS,
            Vec::new(),
        )),
        TopDecl::Struct { name, .. } => Some(build_document_symbol(
            source,
            span,
            name.clone(),
            "struct".to_string(),
            SYMBOL_STRUCT,
            Vec::new(),
        )),
        TopDecl::Enum { name, .. } => Some(build_document_symbol(
            source,
            span,
            name.clone(),
            "enum".to_string(),
            SYMBOL_ENUM,
            Vec::new(),
        )),
        TopDecl::Const { name, ty, value } => {
            let detail = ty
                .as_ref()
                .map(|t| format_type_for_lsp(source, t))
                .unwrap_or_else(|| format!("= {}", format_expr_for_lsp(source, value)));
            Some(build_document_symbol(
                source,
                span,
                name.clone(),
                detail,
                SYMBOL_CONSTANT,
                Vec::new(),
            ))
        }
        TopDecl::TypeAlias { name, target, .. } => {
            let detail = target
                .as_ref()
                .map(|t| format!("= {}", format_type_for_lsp(source, t)))
                .unwrap_or_default();
            Some(build_document_symbol(
                source,
                span,
                name.clone(),
                detail,
                SYMBOL_INTERFACE,
                Vec::new(),
            ))
        }
        TopDecl::SBox { name, .. } => Some(build_document_symbol(
            source,
            span,
            name.clone(),
            "sbox".to_string(),
            SYMBOL_FUNCTION,
            Vec::new(),
        )),
        TopDecl::Stub { name, .. } => Some(build_document_symbol(
            source,
            span,
            name.clone(),
            "stub".to_string(),
            SYMBOL_INTERFACE,
            Vec::new(),
        )),
        TopDecl::Oracle { name, .. } => Some(build_document_symbol(
            source,
            span,
            name.clone(),
            "oracle".to_string(),
            SYMBOL_INTERFACE,
            Vec::new(),
        )),
        TopDecl::Assumption { name, games, .. } => {
            let children = top_decls_to_document_symbols(source, games, false);
            Some(build_document_symbol(
                source,
                span,
                name.clone(),
                "assumption".to_string(),
                SYMBOL_INTERFACE,
                children,
            ))
        }
        TopDecl::Algebra { name, body, .. } => {
            let children = top_decls_to_document_symbols(source, body, false);
            Some(build_document_symbol(
                source,
                span,
                name.clone(),
                "algebra".to_string(),
                SYMBOL_CLASS,
                children,
            ))
        }
        TopDecl::Scenario { name, .. } => Some(build_document_symbol(
            source,
            span,
            name.clone(),
            "scenario".to_string(),
            SYMBOL_CLASS,
            Vec::new(),
        )),
        TopDecl::Test { name, .. } => Some(build_document_symbol(
            source,
            span,
            name.clone(),
            "test".to_string(),
            SYMBOL_FUNCTION,
            Vec::new(),
        )),
        TopDecl::Property { name, .. } => Some(build_document_symbol(
            source,
            span,
            name.clone(),
            "property".to_string(),
            SYMBOL_FUNCTION,
            Vec::new(),
        )),
        TopDecl::Bench { name, .. } => Some(build_document_symbol(
            source,
            span,
            name.clone().unwrap_or_else(|| "bench".to_string()),
            "bench".to_string(),
            SYMBOL_FUNCTION,
            Vec::new(),
        )),
        TopDecl::SecParam { name, default } => {
            let detail = default
                .as_ref()
                .map(|d| format!("= {}", format_expr_for_lsp(source, d)))
                .unwrap_or_else(|| "secparam".to_string());
            Some(build_document_symbol(
                source,
                span,
                name.clone(),
                detail,
                SYMBOL_CONSTANT,
                Vec::new(),
            ))
        }
        TopDecl::Impl { path, body, .. } => {
            let children = top_decls_to_document_symbols(source, body, false);
            Some(build_document_symbol(
                source,
                span,
                path.join("."),
                "impl".to_string(),
                SYMBOL_CLASS,
                children,
            ))
        }
        TopDecl::ZkTx { name, .. } => Some(build_document_symbol(
            source,
            span,
            name.clone(),
            "zk_tx".to_string(),
            SYMBOL_CLASS,
            Vec::new(),
        )),
        TopDecl::Detector { name, .. } => Some(build_document_symbol(
            source,
            span,
            name.clone(),
            "detector".to_string(),
            SYMBOL_CLASS,
            Vec::new(),
        )),
        TopDecl::AttackModel { name, .. } => Some(build_document_symbol(
            source,
            span,
            name.clone(),
            "attack_model".to_string(),
            SYMBOL_CLASS,
            Vec::new(),
        )),
        TopDecl::Sketch {
            name, params, ret, ..
        } => {
            let detail = format_fn_signature(source, params, ret.as_ref());
            Some(build_document_symbol(
                source,
                span,
                name.clone(),
                detail,
                SYMBOL_FUNCTION,
                Vec::new(),
            ))
        }
        TopDecl::Refine { target, .. } => Some(build_document_symbol(
            source,
            span,
            format!("refine {target}"),
            "refine".to_string(),
            SYMBOL_FUNCTION,
            Vec::new(),
        )),
    }
}

fn top_decls_to_document_symbols(
    source: &str,
    decls: &[Spanned<TopDecl>],
    in_scheme: bool,
) -> Vec<Value> {
    decls
        .iter()
        .filter_map(|d| top_decl_to_document_symbol(source, d, in_scheme))
        .collect()
}

pub fn collect_document_symbols(source: &str, ast: &SourceFile) -> Vec<Value> {
    top_decls_to_document_symbols(source, &ast.items, false)
}

fn format_scheme_member_hover(
    source: &str,
    scheme_name: &str,
    kinds: &[String],
    body: &[Spanned<TopDecl>],
    member_name: &str,
    ast: &SourceFile,
) -> Option<String> {
    for item in body {
        match &item.node {
            TopDecl::Fn {
                name, params, ret, ..
            } if name == member_name => {
                let sig = format_fn_signature(source, params, ret.as_ref());
                let mut md = format!("```oven\n{scheme_name}.{name}{sig}\n```");
                if !kinds.is_empty() {
                    md.push_str(&format!("\n- **Scheme**: `{scheme_name}` (*{}*)", kinds.join(" + ")));
                }
                if matches!(name.as_str(), "encrypt" | "enc" | "encode") {
                    if let Some(derived) = derive_scheme_alias_source(ast, scheme_name, body, name, &format!("{name}_inv")) {
                        md.push_str(&format!(
                            "\n\n**Derived inverse (Tier C):**\n```oven\n{derived}\n```"
                        ));
                    }
                }
                return Some(md);
            }
            TopDecl::SchemeAlias { name, value, .. } if name == member_name => {
                let rhs = format_expr_for_lsp(source, value);
                let mut md = format!("```oven\n{scheme_name}.{name} = {rhs}\n```");
                if !kinds.is_empty() {
                    md.push_str(&format!("\n- **Scheme**: `{scheme_name}` (*{}*)", kinds.join(" + ")));
                }
                if let Expr::Unary { op: UnaryOp::Inv, expr: inner } = &value.node {
                    if let Expr::Ident(tname) = &inner.node {
                        if let Some(derived) = derive_scheme_alias_source(ast, scheme_name, body, tname, name) {
                            md.push_str(&format!(
                                "\n\n**Derived inverse (Tier C):**\n```oven\n{derived}\n```"
                            ));
                        }
                    }
                }
                return Some(md);
            }
            TopDecl::Stmt(Stmt::Assign {
                pattern: Pattern::Ident(name),
                value,
                ..
            }) if name == member_name => {
                let rhs = format_expr_for_lsp(source, value);
                let mut md = format!("```oven\n{scheme_name}.{name} = {rhs}\n```");
                if !kinds.is_empty() {
                    md.push_str(&format!("\n- **Scheme**: `{scheme_name}` (*{}*)", kinds.join(" + ")));
                }
                return Some(md);
            }
            _ => {}
        }
    }
    None
}

fn derive_scheme_alias_source(
    ast: &SourceFile,
    scheme_name: &str,
    body: &[Spanned<TopDecl>],
    target_name: &str,
    alias_name: &str,
) -> Option<String> {
    use proofoven_ir::invert::{context_from_source_file, derive_inverse, format_fn_decl, FnDecl};
    let target = body.iter().find_map(|item| match &item.node {
        TopDecl::Fn { attrs, name, params, ret, body: fn_body, .. } if name == target_name => {
            Some(FnDecl::from_top_decl(name, attrs, params, ret.as_ref(), fn_body))
        }
        _ => None,
    })?;
    let ctx = context_from_source_file(ast);
    let schemes = proofoven_ir::schemes::analyze_all_schemes(ast);
    let info = schemes
        .iter()
        .find(|s| s.name == scheme_name || s.qualified_name == scheme_name || s.qualified_name.ends_with(&format!(".{scheme_name}")));
    let mut wrt = String::new();
    if let Some(info) = info {
        if let Some(roles) = info.roles.as_ref() {
            if let Some(msg) = roles.msg.as_deref() {
                if target.params.iter().any(|p| p.name == msg) {
                    wrt = msg.to_string();
                }
            }
            if wrt.is_empty() {
                if let Some(ct) = roles.ct.first() {
                    if target.params.iter().any(|p| p.name == *ct) {
                        wrt = ct.clone();
                    }
                }
            }
        }
    }
    if wrt.is_empty() {
        for cand in ["pt", "msg", "m", "plain", "block", "x"] {
            if target.params.iter().any(|p| p.name == cand) {
                wrt = cand.to_string();
                break;
            }
        }
    }
    if wrt.is_empty() {
        wrt = target.params.first()?.name.clone();
    }
    let mut derived = derive_inverse(&target, &wrt, &ctx).ok()?;
    derived.name = alias_name.to_string();
    Some(format_fn_decl(&derived))
}

fn find_scheme_in_decls<'a>(
    decls: &'a [Spanned<TopDecl>],
    scheme_name: &str,
) -> Option<(&'a str, &'a [String], &'a [Spanned<TopDecl>])> {
    for d in decls {
        match &d.node {
            TopDecl::Scheme {
                name, kinds, body, ..
            } if name == scheme_name => {
                return Some((name.as_str(), kinds.as_slice(), body.as_slice()));
            }
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Impl { body, .. } => {
                if let Some(hit) = find_scheme_in_decls(body, scheme_name) {
                    return Some(hit);
                }
            }
            _ => {}
        }
    }
    None
}

fn find_enclosing_scheme<'a>(
    decls: &'a [Spanned<TopDecl>],
    cursor_offset: usize,
) -> Option<(&'a str, &'a [String], &'a [Spanned<TopDecl>])> {
    for d in decls {
        match &d.node {
            TopDecl::Scheme {
                name, kinds, body, ..
            } => {
                if cursor_offset >= d.span.start && cursor_offset <= d.span.end {
                    return Some((name.as_str(), kinds.as_slice(), body.as_slice()));
                }
            }
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Impl { body, .. } => {
                if let Some(hit) = find_enclosing_scheme(body, cursor_offset) {
                    return Some(hit);
                }
            }
            _ => {}
        }
    }
    None
}

fn build_scheme_member_hover_markdown(
    ast: &SourceFile,
    source: &str,
    line: usize,
    character: usize,
    qualifier: Option<&str>,
    ident: &str,
) -> Option<String> {
    if let Some(scheme_name) = qualifier
        && let Some((name, kinds, body)) = find_scheme_in_decls(&ast.items, scheme_name)
    {
        return format_scheme_member_hover(source, name, kinds, body, ident, ast);
    }
    if qualifier.is_none()
        && let Some(cursor_offset) = lsp_pos_to_offset(source, line, character)
        && let Some((name, kinds, body)) = find_enclosing_scheme(&ast.items, cursor_offset)
    {
        return format_scheme_member_hover(source, name, kinds, body, ident, ast);
    }
    None
}

fn build_scheme_summary_hover_markdown(
    ast: &SourceFile,
    source: &str,
    ident: &str,
) -> Option<String> {
    let (name, kinds, body) = find_scheme_in_decls(&ast.items, ident)?;
    let header = if kinds.is_empty() {
        format!("scheme {name}")
    } else {
        format!("scheme {name} is {}", kinds.join(" + "))
    };
    let mut lines = vec![format!("```oven\n{header}\n```")];
    let members: Vec<String> = body
        .iter()
        .filter_map(|item| match &item.node {
            TopDecl::Fn {
                name: m,
                params,
                ret,
                ..
            } => Some(format!(
                "`{name}.{m}{}`",
                format_fn_signature(source, params, ret.as_ref())
            )),
            TopDecl::SchemeAlias { name: m, value, .. } => {
                Some(format!("`{name}.{m} = {}`", format_expr_for_lsp(source, value)))
            }
            TopDecl::Stmt(Stmt::Assign {
                pattern: Pattern::Ident(m),
                value,
                ..
            }) => Some(format!("`{name}.{m} = {}`", format_expr_for_lsp(source, value))),
            _ => None,
        })
        .collect();
    if !members.is_empty() {
        lines.push(format!("- **Members**: {}", members.join(", ")));
    }
    Some(lines.join("\n"))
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
    if let Some(src) = derive_free_fn_source(&ir.ast, ident) {
        lines.push(format!("**Derived inverse (Tier C):**\n```oven\n{src}\n```"));
    }
    Some(lines.join("\n"))
}

fn derive_free_fn_source(ast: &SourceFile, name: &str) -> Option<String> {
    use proofoven_ir::invert::{context_from_source_file, derive_inverse, format_fn_decl};
    let ctx = context_from_source_file(ast);
    let decl = ctx.functions.get(name)?;
    if decl.params.is_empty() {
        return None;
    }
    let wrt = decl.params[0].name.clone();
    let derived = derive_inverse(decl, &wrt, &ctx).ok()?;
    Some(format_fn_decl(&derived))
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

fn split_scheme_partner_name(name: &str) -> Option<(String, String, &'static str, &'static str)> {
    let lower = name.to_ascii_lowercase();
    for &(suffix, canonical) in SCHEME_ROLE_SUFFIXES {
        if lower.ends_with(suffix) && name.len() > suffix.len() {
            let raw_prefix = &name[..name.len() - suffix.len()];
            let trimmed_prefix = raw_prefix.trim_end_matches('_');
            if trimmed_prefix.is_empty()
                || !trimmed_prefix.chars().any(|c| c.is_ascii_alphanumeric())
            {
                return None;
            }
            return Some((
                trimmed_prefix.to_ascii_lowercase(),
                trimmed_prefix.to_string(),
                canonical,
                &suffix[1..],
            ));
        }
    }
    None
}

fn prefix_to_pascal_case(prefix: &str) -> String {
    let mut out = String::new();
    for seg in prefix.split('_').filter(|s| !s.is_empty()) {
        let mut chars = seg.chars();
        if let Some(first) = chars.next() {
            out.push(first.to_ascii_uppercase());
            let rest: String = chars.collect();
            let all_upper = rest.chars().any(|c| c.is_ascii_alphabetic())
                && rest
                    .chars()
                    .all(|c| c.is_ascii_uppercase() || !c.is_ascii_alphabetic());
            if all_upper {
                out.push_str(&rest.to_ascii_lowercase());
            } else {
                out.push_str(&rest);
            }
        }
    }
    if out.is_empty() || out.as_bytes()[0].is_ascii_digit() {
        format!("Scheme{out}")
    } else {
        out
    }
}

fn line_start_of(source: &str, offset: usize) -> usize {
    source[..offset.min(source.len())]
        .rfind('\n')
        .map(|i| i + 1)
        .unwrap_or(0)
}

/// Computes the exact byte range `[effective_start, effective_end)` and leading indentation
/// of a top-level declaration, trimming trailing blank lines, partial dedent indentation,
/// and outer-indented comments that the lexer's `Dedent` span may have absorbed.
fn decl_effective_byte_range(source: &str, span: Span) -> (usize, usize, String) {
    let start_off = span.start.min(source.len());
    let raw_end = span.end.max(start_off).min(source.len());
    let line_start = line_start_of(source, start_off);
    let prefix = &source[line_start..start_off];
    let (effective_start, base_indent) = if prefix.bytes().all(|b| b == b' ' || b == b'\t') {
        (line_start, prefix.to_string())
    } else {
        (start_off, String::new())
    };

    let mut end = raw_end;
    while end > start_off {
        if source.as_bytes()[end - 1] == b'\n' {
            end -= 1;
            if end > start_off && source.as_bytes()[end - 1] == b'\r' {
                end -= 1;
            }
            continue;
        }
        let last_line_start = source[effective_start..end]
            .rfind('\n')
            .map(|i| effective_start + i + 1)
            .unwrap_or(effective_start);
        if last_line_start <= line_start {
            break;
        }
        let line_text = &source[last_line_start..end];
        let trimmed = line_text.trim();
        let indent_len = line_text.len() - line_text.trim_start_matches([' ', '\t']).len();
        let is_outer_comment = indent_len <= base_indent.len()
            && (trimmed.starts_with("//")
                || (trimmed.starts_with("/*") && trimmed.ends_with("*/")));
        if trimmed.is_empty() || is_outer_comment {
            end = last_line_start;
        } else {
            break;
        }
    }
    while end > start_off && source.as_bytes()[end - 1] == b'\r' {
        end -= 1;
    }

    (effective_start, end, base_indent)
}

fn trim_blank_edge_lines(slice: &str) -> Option<&str> {
    let mut start = 0usize;
    let mut found_start = false;
    let mut pos = 0usize;
    for raw_line in slice.split_inclusive('\n') {
        if !raw_line.trim().is_empty() {
            start = pos;
            found_start = true;
            break;
        }
        pos += raw_line.len();
    }
    if !found_start {
        return None;
    }

    let mut end = slice.len();
    while end > start {
        if slice.as_bytes()[end - 1] == b'\n' {
            end -= 1;
            if end > start && slice.as_bytes()[end - 1] == b'\r' {
                end -= 1;
            }
            continue;
        }
        let line_start = slice[start..end]
            .rfind('\n')
            .map(|i| start + i + 1)
            .unwrap_or(start);
        if slice[line_start..end].trim().is_empty() {
            end = line_start;
        } else {
            break;
        }
    }
    if end > start {
        Some(&slice[start..end])
    } else {
        None
    }
}

fn replace_body_sibling_refs(body: &str, renames: &[(&str, &str)]) -> String {
    if renames.is_empty() {
        return body.to_string();
    }
    let bytes = body.as_bytes();
    let mut out = String::with_capacity(body.len());
    let mut i = 0usize;
    let mut in_str = false;
    let mut in_line_comment = false;

    while i < bytes.len() {
        let b = bytes[i];
        if in_line_comment {
            out.push(b as char);
            if b == b'\n' {
                in_line_comment = false;
            }
            i += 1;
            continue;
        }
        if in_str {
            if b == b'\\' && i + 1 < bytes.len() {
                out.push_str(&body[i..i + 2]);
                i += 2;
                continue;
            }
            let ch = body[i..].chars().next().unwrap();
            out.push(ch);
            if b == b'"' {
                in_str = false;
            }
            i += ch.len_utf8();
            continue;
        }
        if b == b'"' {
            in_str = true;
            out.push('"');
            i += 1;
            continue;
        }
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            in_line_comment = true;
            out.push_str("//");
            i += 2;
            continue;
        }
        if b.is_ascii_alphabetic() || b == b'_' {
            let ident_start = i;
            let mut ident_end = i + 1;
            while ident_end < bytes.len() && is_ident_byte(bytes[ident_end]) {
                ident_end += 1;
            }
            let ident = &body[ident_start..ident_end];
            let preceded_by_dot = ident_start > 0 && bytes[ident_start - 1] == b'.';
            if !preceded_by_dot
                && let Some(&(_, replacement)) = renames.iter().find(|&&(from, _)| from == ident)
            {
                out.push_str(replacement);
            } else {
                out.push_str(ident);
            }
            i = ident_end;
            continue;
        }
        let ch = body[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

fn rewrite_fn_as_scheme_method(
    fn_slice: &str,
    old_name: &str,
    new_name: &str,
    renames: &[(&str, &str)],
) -> String {
    // Skip leading blank lines, `@attr` lines, and `//` comment lines to find the `fn` header.
    let mut scan = 0usize;
    while scan < fn_slice.len() {
        let rest = &fn_slice[scan..];
        let trimmed = rest.trim_start_matches([' ', '\t']);
        if trimmed.starts_with('@') || trimmed.starts_with("//") || trimmed.starts_with('\n') || trimmed.starts_with('\r') {
            if let Some(nl) = rest.find('\n') {
                scan += nl + 1;
                continue;
            }
        }
        break;
    }

    let mut renamed = fn_slice.to_string();
    let header_rest = &fn_slice[scan..];
    let ws_len = header_rest.len() - header_rest.trim_start_matches([' ', '\t']).len();
    let after_ws = &header_rest[ws_len..];
    if let Some(after_fn) = after_ws.strip_prefix("fn") {
        let sep_len = after_fn.len() - after_fn.trim_start_matches([' ', '\t']).len();
        if sep_len > 0 {
            let name_offset = scan + ws_len + 2 + sep_len;
            if fn_slice[name_offset..].starts_with(old_name) {
                let name_end = name_offset + old_name.len();
                let boundary_ok =
                    name_end == fn_slice.len() || !is_ident_byte(fn_slice.as_bytes()[name_end]);
                if boundary_ok {
                    let body_rewritten = replace_body_sibling_refs(&fn_slice[name_end..], renames);
                    renamed = format!("{}{new_name}{body_rewritten}", &fn_slice[..name_offset]);
                }
            }
        }
    }

    renamed
        .split('\n')
        .map(|line| {
            let line_no_cr = line.strip_suffix('\r').unwrap_or(line);
            if line_no_cr.trim().is_empty() {
                String::new()
            } else {
                format!("  {line_no_cr}")
            }
        })
        .collect::<Vec<_>>()
        .join("\n")
}

fn code_action_kind_matches_filter(kind: &str, only: Option<&[String]>) -> bool {
    match only {
        None | Some([]) => true,
        Some(filters) => filters
            .iter()
            .any(|req| kind == req || kind.starts_with(&format!("{req}."))),
    }
}

struct PartnerFnInfo<'a> {
    name: &'a str,
    original_prefix: String,
    canonical_role: &'static str,
    raw_suffix: &'static str,
    eff_start: usize,
    eff_end: usize,
    start_line: usize,
    end_line: usize,
    base_indent: String,
}

fn collect_partner_group_actions(
    uri: &str,
    source: &str,
    decls: &[Spanned<TopDecl>],
    req_start_line: usize,
    req_end_line: usize,
    out: &mut Vec<Value>,
) {
    let mut group_order: Vec<String> = Vec::new();
    let mut groups: BTreeMap<String, Vec<PartnerFnInfo<'_>>> = BTreeMap::new();

    for decl in decls {
        match &decl.node {
            TopDecl::Fn { name, .. } => {
                if let Some((prefix_key, original_prefix, canonical_role, raw_suffix)) =
                    split_scheme_partner_name(name)
                {
                    let (eff_start, eff_end, base_indent) =
                        decl_effective_byte_range(source, decl.span);
                    let (start_line, _) = offset_to_lsp_pos(source, eff_start);
                    let (end_line, _) = offset_to_lsp_pos(source, eff_end);
                    if !groups.contains_key(&prefix_key) {
                        group_order.push(prefix_key.clone());
                    }
                    groups.entry(prefix_key).or_default().push(PartnerFnInfo {
                        name: name.as_str(),
                        original_prefix,
                        canonical_role,
                        raw_suffix,
                        eff_start,
                        eff_end,
                        start_line,
                        end_line,
                        base_indent,
                    });
                }
            }
            TopDecl::Module { body, .. } => {
                collect_partner_group_actions(uri, source, body, req_start_line, req_end_line, out);
            }
            _ => {}
        }
    }

    for prefix_key in group_order {
        let Some(mut members) = groups.remove(&prefix_key) else {
            continue;
        };
        if members.len() < 2 {
            continue;
        }
        let distinct_roles: BTreeSet<&str> = members.iter().map(|m| m.canonical_role).collect();
        if distinct_roles.len() < 2 {
            continue;
        }
        members.sort_by_key(|m| m.eff_start);

        let overlaps_request = members
            .iter()
            .any(|m| req_start_line <= m.end_line && req_end_line >= m.start_line);
        if !overlaps_request {
            continue;
        }

        let pascal_name = prefix_to_pascal_case(&members[0].original_prefix);
        let mut used_names: BTreeSet<&str> = BTreeSet::new();
        let mut method_names: Vec<&str> = Vec::with_capacity(members.len());
        for m in &members {
            let preferred =
                if proofoven_syntax::keywords::lookup_hard_keyword(m.canonical_role).is_some() {
                    if m.canonical_role == "verify" {
                        if distinct_roles.contains("sign") {
                            "verify_sig"
                        } else if distinct_roles.contains("tag") {
                            "verify_tag"
                        } else {
                            "vrfy"
                        }
                    } else if proofoven_syntax::keywords::lookup_hard_keyword(m.raw_suffix)
                        .is_none()
                    {
                        m.raw_suffix
                    } else {
                        m.name
                    }
                } else {
                    m.canonical_role
                };
            let chosen = if used_names.insert(preferred) {
                preferred
            } else if proofoven_syntax::keywords::lookup_hard_keyword(m.raw_suffix).is_none()
                && used_names.insert(m.raw_suffix)
            {
                m.raw_suffix
            } else {
                m.name
            };
            method_names.push(chosen);
        }

        let renames: Vec<(&str, &str)> = members
            .iter()
            .zip(method_names.iter())
            .map(|(m, &new_name)| (m.name, new_name))
            .collect();

        let first_start = members.first().unwrap().eff_start;
        let last_end = members.last().unwrap().eff_end;
        let base_indent = &members[0].base_indent;

        let mut new_text = format!("{base_indent}scheme {pascal_name}:");
        for (m, &method_name) in members.iter().zip(method_names.iter()) {
            let fn_slice = &source[m.eff_start..m.eff_end];
            let rewritten = rewrite_fn_as_scheme_method(fn_slice, m.name, method_name, &renames);
            new_text.push('\n');
            new_text.push_str(&rewritten);
        }

        // Preserve any non-whitespace interleaved declarations or comments between non-contiguous partners.
        for pair in members.windows(2) {
            if pair[0].eff_end < pair[1].eff_start
                && let Some(gap) = source.get(pair[0].eff_end..pair[1].eff_start)
                && let Some(preserved) = trim_blank_edge_lines(gap)
            {
                new_text.push_str("\n\n");
                new_text.push_str(preserved);
            }
        }

        let edit_start = offset_to_lsp_pos(source, first_start);
        let edit_end = offset_to_lsp_pos(source, last_end);
        out.push(json!({
            "title": format!("Group into `scheme {pascal_name}`"),
            "kind": CODE_ACTION_KIND_REFACTOR_REWRITE,
            "edit": {
                "changes": {
                    uri: [{
                        "range": bounds_to_range_json(edit_start, edit_end),
                        "newText": new_text,
                    }]
                }
            }
        }));
    }
}

fn find_impl_header_edit_range(source: &str, span: Span, eff_end: usize) -> Option<(usize, usize, char)> {
    let mut scan = span.start.min(eff_end);
    while scan < eff_end {
        let rest = &source[scan..eff_end];
        let trimmed = rest.trim_start_matches([' ', '\t']);
        if trimmed.starts_with('@') || trimmed.starts_with("//") || trimmed.starts_with('\n') || trimmed.starts_with('\r') {
            if let Some(nl) = rest.find('\n') {
                scan += nl + 1;
                continue;
            }
        }
        break;
    }

    let rest = &source[scan..eff_end];
    let ws_len = rest.len() - rest.trim_start_matches([' ', '\t']).len();
    let impl_start = scan + ws_len;
    let after_ws = &source[impl_start..eff_end];
    if !after_ws.starts_with("impl") {
        return None;
    }
    let after_kw = impl_start + 4;
    if after_kw < eff_end && is_ident_byte(source.as_bytes()[after_kw]) {
        return None;
    }

    let bytes = source.as_bytes();
    let mut i = after_kw;
    let mut paren_depth = 0usize;
    let mut bracket_depth = 0usize;
    let mut in_str = false;
    while i < eff_end {
        let b = bytes[i];
        if in_str {
            if b == b'\\' && i + 1 < eff_end {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        match b {
            b'"' => in_str = true,
            b'(' => paren_depth += 1,
            b')' => paren_depth = paren_depth.saturating_sub(1),
            b'[' => bracket_depth += 1,
            b']' => bracket_depth = bracket_depth.saturating_sub(1),
            b':' | b'{' if paren_depth == 0 && bracket_depth == 0 => {
                return Some((impl_start, i, b as char));
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn format_impl_to_scheme_header(path: &[String], for_ty: Option<&TypeExpr>, opener: char) -> String {
    let mut header = if let Some(TypeExpr::Named { path: for_path, .. }) = for_ty
        && let Some(target_name) = for_path.last()
    {
        if path.len() == 1 && proofoven_syntax::keywords::is_scheme_kind(&path[0]) {
            format!("scheme {target_name} is {}", path[0])
        } else {
            format!("scheme {target_name}")
        }
    } else if let Some(target_name) = path.last() {
        format!("scheme {target_name}")
    } else {
        "scheme Unnamed".to_string()
    };

    if opener == '{' {
        header.push(' ');
    }
    header
}

fn collect_impl_quickfix_actions(
    uri: &str,
    source: &str,
    decls: &[Spanned<TopDecl>],
    doc_diagnostics: &[Value],
    req_start_line: usize,
    req_end_line: usize,
    out: &mut Vec<Value>,
) {
    for decl in decls {
        match &decl.node {
            TopDecl::Impl {
                path, for_ty, body, ..
            } => {
                let (eff_start, eff_end, _) = decl_effective_byte_range(source, decl.span);
                let (start_line, _) = offset_to_lsp_pos(source, eff_start);
                let (end_line, _) = offset_to_lsp_pos(source, eff_end);
                if req_start_line <= end_line && req_end_line >= start_line {
                    if let Some((header_start, header_end, opener)) =
                        find_impl_header_edit_range(source, decl.span, eff_end)
                    {
                        let replacement =
                            format_impl_to_scheme_header(path, for_ty.as_ref(), opener);
                        let edit_start = offset_to_lsp_pos(source, header_start);
                        let edit_end = offset_to_lsp_pos(source, header_end);
                        let matching_diags: Vec<Value> = doc_diagnostics
                            .iter()
                            .filter(|d| {
                                d.get("code").and_then(Value::as_str) == Some("W_IMPL_IGNORED")
                                    && d.pointer("/range/start/line")
                                        .and_then(Value::as_u64)
                                        .is_some_and(|l| {
                                            let line = l as usize;
                                            line >= start_line && line <= end_line
                                        })
                            })
                            .cloned()
                            .collect();

                        let mut action = json!({
                            "title": "Convert `impl` block to `scheme`",
                            "kind": CODE_ACTION_KIND_QUICKFIX,
                            "isPreferred": true,
                            "edit": {
                                "changes": {
                                    uri: [{
                                        "range": bounds_to_range_json(edit_start, edit_end),
                                        "newText": replacement,
                                    }]
                                }
                            }
                        });
                        if !matching_diags.is_empty() {
                            action["diagnostics"] = Value::Array(matching_diags);
                        }
                        out.push(action);
                    }
                }
                collect_impl_quickfix_actions(
                    uri,
                    source,
                    body,
                    doc_diagnostics,
                    req_start_line,
                    req_end_line,
                    out,
                );
            }
            TopDecl::Module { body, .. } | TopDecl::Algebra { body, .. } => {
                collect_impl_quickfix_actions(
                    uri,
                    source,
                    body,
                    doc_diagnostics,
                    req_start_line,
                    req_end_line,
                    out,
                );
            }
            _ => {}
        }
    }
}

pub fn collect_code_actions(
    uri: &str,
    source: &str,
    ast: &SourceFile,
    doc_diagnostics: &[Value],
    req_start_line: usize,
    req_end_line: usize,
    only_kinds: Option<&[String]>,
) -> Vec<Value> {
    let mut actions = Vec::new();
    if code_action_kind_matches_filter(CODE_ACTION_KIND_REFACTOR_REWRITE, only_kinds) {
        collect_partner_group_actions(
            uri,
            source,
            &ast.items,
            req_start_line,
            req_end_line,
            &mut actions,
        );
    }
    if code_action_kind_matches_filter(CODE_ACTION_KIND_QUICKFIX, only_kinds) {
        collect_impl_quickfix_actions(
            uri,
            source,
            &ast.items,
            doc_diagnostics,
            req_start_line,
            req_end_line,
            &mut actions,
        );
    }
    actions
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
        let (ast, ir, diagnostics) = analyze_for_lsp(text);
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
                        let md = scheme_member_md
                            .or_else(|| {
                                if let Some(ir) = doc.ir.as_ref() {
                                    build_hover_markdown(ir, &ident)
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

#[cfg(test)]
mod tests {
    use super::*;

    fn assert_valid_symbol_ranges(sym: &Value) {
        let rs = (
            sym["range"]["start"]["line"].as_u64().unwrap(),
            sym["range"]["start"]["character"].as_u64().unwrap(),
        );
        let re = (
            sym["range"]["end"]["line"].as_u64().unwrap(),
            sym["range"]["end"]["character"].as_u64().unwrap(),
        );
        let ss = (
            sym["selectionRange"]["start"]["line"].as_u64().unwrap(),
            sym["selectionRange"]["start"]["character"]
                .as_u64()
                .unwrap(),
        );
        let se = (
            sym["selectionRange"]["end"]["line"].as_u64().unwrap(),
            sym["selectionRange"]["end"]["character"].as_u64().unwrap(),
        );
        assert!(rs <= re, "inverted range on {}: {rs:?} > {re:?}", sym["name"]);
        assert!(
            ss <= se,
            "inverted selectionRange on {}: {ss:?} > {se:?}",
            sym["name"]
        );
        assert!(
            rs <= ss && se <= re,
            "selectionRange {ss:?}..{se:?} not contained in range {rs:?}..{re:?} for {}",
            sym["name"]
        );
        if let Some(children) = sym["children"].as_array() {
            for child in children {
                assert_valid_symbol_ranges(child);
            }
        }
    }

    #[test]
    fn document_symbol_handles_scheme_kinds_and_scheme_alias_ast() {
        let src = "\
scheme MyShift is SymEnc + MAC:
  encrypt(pt: Z_26[*], k: Z_26) -> Z_26[*]:
    return pt
  decrypt = encrypt^-1
";
        let scheme_span = Span::new(0, src.len(), 1, 1);
        let enc_start = src.find("encrypt(").unwrap();
        let enc_end = src.find("  decrypt").unwrap();
        let dec_start = src.find("decrypt").unwrap();
        let rhs_start = src.find("encrypt^-1").unwrap();
        let rhs_end = rhs_start + "encrypt^-1".len();

        let ast = SourceFile {
            source: src.to_string(),
            items: vec![Spanned::new(
                TopDecl::Scheme {
                    attrs: Vec::new(),
                    name: "MyShift".to_string(),
                    params: Vec::new(),
                    kinds: vec!["SymEnc".to_string(), "MAC".to_string()],
                    bounds: Vec::new(),
                    body: vec![
                        Spanned::new(
                            TopDecl::Fn {
                                attrs: Vec::new(),
                                name: "encrypt".to_string(),
                                params: vec![
                                    Param {
                                        name: "pt".to_string(),
                                        ty: Some(TypeExpr::Array {
                                            elem: Box::new(TypeExpr::Named {
                                                path: vec!["Z_26".to_string()],
                                                args: Vec::new(),
                                            }),
                                            len: None,
                                        }),
                                        default: None,
                                        is_secparam: false,
                                        is_const: false,
                                    },
                                    Param {
                                        name: "k".to_string(),
                                        ty: Some(TypeExpr::Named {
                                            path: vec!["Z_26".to_string()],
                                            args: Vec::new(),
                                        }),
                                        default: None,
                                        is_secparam: false,
                                        is_const: false,
                                    },
                                ],
                                ret: Some(TypeExpr::Array {
                                    elem: Box::new(TypeExpr::Named {
                                        path: vec!["Z_26".to_string()],
                                        args: Vec::new(),
                                    }),
                                    len: None,
                                }),
                                cost: None,
                                decreases: None,
                                body: Vec::new(),
                            },
                            Span::new(enc_start, enc_end, 2, 3),
                        ),
                        Spanned::new(
                            TopDecl::SchemeAlias {
                                attrs: Vec::new(),
                                name: "decrypt".to_string(),
                                value: Spanned::new(
                                    Expr::Unary {
                                        op: UnaryOp::Inv,
                                        expr: Box::new(Spanned::new(
                                            Expr::Ident("encrypt".to_string()),
                                            Span::new(rhs_start, rhs_start + "encrypt".len(), 4, 13),
                                        )),
                                    },
                                    Span::new(rhs_start, rhs_end, 4, 13),
                                ),
                            },
                            Span::new(dec_start, rhs_end, 4, 3),
                        ),
                    ],
                },
                scheme_span,
            )],
        };

        let syms = collect_document_symbols(src, &ast);
        assert_eq!(syms.len(), 1);
        let scheme = &syms[0];
        assert_eq!(scheme["name"], "MyShift");
        assert_eq!(scheme["kind"], SYMBOL_INTERFACE);
        assert_eq!(scheme["detail"], "is SymEnc + MAC");
        assert_valid_symbol_ranges(scheme);

        let children = scheme["children"].as_array().unwrap();
        assert_eq!(children.len(), 2);
        assert_eq!(children[0]["name"], "encrypt");
        assert_eq!(children[0]["kind"], SYMBOL_METHOD);
        assert_eq!(children[0]["detail"], "(pt: Z_26[*], k: Z_26) -> Z_26[*]");
        assert_eq!(children[1]["name"], "decrypt");
        assert_eq!(children[1]["kind"], SYMBOL_METHOD);
        assert_eq!(children[1]["detail"], "= encrypt^-1");

        // Qualified hover on MyShift.encrypt and MyShift.decrypt
        let enc_md = build_scheme_member_hover_markdown(
            &ast,
            src,
            0,
            0,
            Some("MyShift"),
            "encrypt",
        )
        .expect("encrypt hover");
        assert!(
            enc_md.contains("```oven\nMyShift.encrypt(pt: Z_26[*], k: Z_26) -> Z_26[*]\n```"),
            "unexpected hover: {enc_md}"
        );

        let dec_md = build_scheme_member_hover_markdown(
            &ast,
            src,
            0,
            0,
            Some("MyShift"),
            "decrypt",
        )
        .expect("decrypt hover");
        assert!(
            dec_md.contains("```oven\nMyShift.decrypt = encrypt^-1\n```"),
            "unexpected hover: {dec_md}"
        );

        // Hover inside scheme block over `encrypt` on line 1
        let inside_md =
            build_scheme_member_hover_markdown(&ast, src, 1, 4, None, "encrypt").expect("inside hover");
        assert!(inside_md.contains("MyShift.encrypt(pt: Z_26[*], k: Z_26) -> Z_26[*]"));
    }

    #[test]
    fn qualified_ident_extracts_scheme_and_member() {
        let src = "ct = MyShift.encrypt(pt, k)\npt = MyShift.decrypt(ct, k)\n";
        assert_eq!(
            qualified_ident_at_position(src, 0, 15),
            Some((Some("MyShift".to_string()), "encrypt".to_string()))
        );
        assert_eq!(
            qualified_ident_at_position(src, 1, 16),
            Some((Some("MyShift".to_string()), "decrypt".to_string()))
        );
        assert_eq!(
            qualified_ident_at_position(src, 0, 7),
            Some((None, "MyShift".to_string()))
        );
    }
}

#[cfg(test)]
mod wave6_lsp_derived_tests {
    use super::*;

    #[test]
    fn scheme_alias_hover_includes_tier_c_derived_source() {
        let src = "scheme Caesar is SymEnc:\n  encrypt(pt: Z_26[*], k: Z_26) -> Z_26[*]:\n    [ c + k | c in pt ]\n  decrypt = encrypt^-1\n";
        let ast = proofoven_syntax::parse(src).expect("parse");
        let md = build_scheme_member_hover_markdown(&ast, src, 0, 0, Some("Caesar"), "decrypt")
            .expect("decrypt hover");
        assert!(md.contains("Caesar.decrypt = encrypt^-1"), "{md}");
        assert!(md.contains("Derived inverse (Tier C)"), "{md}");
        assert!(md.contains("fn decrypt("), "{md}");
        assert!(md.contains("c - k"), "{md}");
    }
}

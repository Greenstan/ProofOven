use super::format::{format_expr_for_lsp, format_fn_signature, format_type_for_lsp};
use super::position::{bounds_to_range_json, selection_bounds_for_name, span_to_lsp_bounds};
use proofoven_syntax::{Pattern, SourceFile, Span, Spanned, Stmt, TopDecl};
use serde_json::{json, Value};

const SYMBOL_MODULE: u32 = 2;
const SYMBOL_CLASS: u32 = 5;
pub(super) const SYMBOL_METHOD: u32 = 6;
const SYMBOL_ENUM: u32 = 10;
pub(super) const SYMBOL_INTERFACE: u32 = 11;
const SYMBOL_FUNCTION: u32 = 12;
const SYMBOL_CONSTANT: u32 = 14;
const SYMBOL_STRUCT: u32 = 23;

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

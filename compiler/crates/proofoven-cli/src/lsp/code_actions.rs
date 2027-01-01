use super::code_actions_refactor::collect_partner_group_actions;
use super::position::{
    bounds_to_range_json, decl_effective_byte_range, is_ident_byte, offset_to_lsp_pos,
};
use proofoven_syntax::{SourceFile, Span, Spanned, TopDecl, TypeExpr};
use serde_json::{json, Value};

pub(super) const CODE_ACTION_KIND_REFACTOR_REWRITE: &str = "refactor.rewrite";
pub(super) const CODE_ACTION_KIND_QUICKFIX: &str = "quickfix";

fn code_action_kind_matches_filter(kind: &str, only: Option<&[String]>) -> bool {
    match only {
        None | Some([]) => true,
        Some(filters) => filters
            .iter()
            .any(|req| kind == req || kind.starts_with(&format!("{req}."))),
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

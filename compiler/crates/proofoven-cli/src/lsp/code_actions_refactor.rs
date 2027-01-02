use super::code_actions::CODE_ACTION_KIND_REFACTOR_REWRITE;
use super::position::{
    bounds_to_range_json, decl_effective_byte_range, is_ident_byte, offset_to_lsp_pos,
    trim_blank_edge_lines,
};
use proofoven_syntax::{Spanned, TopDecl};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};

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
            // R2-CMP-10: decode full UTF-8 chars instead of casting raw bytes to Latin-1.
            let Some(ch) = body[i..].chars().next() else {
                break;
            };
            out.push(ch);
            if ch == '\n' {
                in_line_comment = false;
            }
            i += ch.len_utf8();
            continue;
        }
        if in_str {
            if b == b'\\' && i + 1 < bytes.len() {
                let next_len = body[i + 1..].chars().next().map(char::len_utf8).unwrap_or(1);
                let end = (i + 1 + next_len).min(body.len());
                out.push_str(&body[i..end]);
                i = end;
                continue;
            }
            let Some(ch) = body[i..].chars().next() else {
                break;
            };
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
        let Some(ch) = body[i..].chars().next() else {
            break;
        };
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

pub(super) fn collect_partner_group_actions(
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

        let (Some(first_member), Some(last_member)) = (members.first(), members.last()) else {
            continue;
        };
        let first_start = first_member.eff_start;
        let last_end = last_member.eff_end;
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

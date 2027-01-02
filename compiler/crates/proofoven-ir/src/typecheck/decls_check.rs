use proofoven_syntax::*;
use std::collections::BTreeMap;

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};

pub(super) fn check_single_level_directive(
    items: &[Spanned<TopDecl>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut first_level: Option<(Level, Span)> = None;
    for item in items {
        match &item.node {
            TopDecl::Level(lv) => {
                if let Some((prev_lv, prev_span)) = first_level {
                    let mut d = DiagnosticEnvelope::error(
                        "E_LEVEL_DUPLICATE",
                        OvenVerdict::Raw,
                        item.span,
                        format!(
                            "duplicate `level {:?}` directive (file already declared `level {:?}`)",
                            lv, prev_lv
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair("Keep a single top-level `level L0|L1|L2|L3` directive at the top of the file.");
                    d.secondary_spans
                        .push((prev_span, format!("first `level {:?}` declared here", prev_lv)));
                    diags.push(d);
                } else {
                    first_level = Some((*lv, item.span));
                }
            }
            TopDecl::Module { name, body, .. } => {
                check_nested_level_directives("module", name, body, diags);
            }
            TopDecl::Scheme { name, body, .. } => {
                check_nested_level_directives("scheme", name, body, diags);
            }
            TopDecl::Algebra { name, body, .. } => {
                check_nested_level_directives("algebra", name, body, diags);
            }
            TopDecl::Impl { .. } => {
                // D1: `impl` bodies are ignored.
            }
            TopDecl::Assumption { name, games, .. } => {
                check_nested_level_directives("assumption", name, games, diags);
            }
            _ => {}
        }
    }
}

fn check_nested_level_directives(
    container_kind: &str,
    container_name: &str,
    items: &[Spanned<TopDecl>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for item in items {
        match &item.node {
            TopDecl::Level(lv) => {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_LEVEL_DUPLICATE",
                        OvenVerdict::Raw,
                        item.span,
                        format!(
                            "`level {lv:?}` directive is not allowed inside {container_kind} '{container_name}'"
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair("Move the single `level` directive to the top level of the file."),
                );
            }
            TopDecl::Module { name, body, .. } => {
                check_nested_level_directives("module", name, body, diags);
            }
            TopDecl::Scheme { name, body, .. } => {
                check_nested_level_directives("scheme", name, body, diags);
            }
            TopDecl::Algebra { name, body, .. } => {
                check_nested_level_directives("algebra", name, body, diags);
            }
            TopDecl::Impl { .. } => {
                // D1: `impl` bodies are ignored.
            }
            TopDecl::Assumption { name, games, .. } => {
                check_nested_level_directives("assumption", name, games, diags);
            }
            _ => {}
        }
    }
}

// ---------------------------------------------------------------------------
// 17. Duplicate declarations in the same scope (DCL-04, E_DUPLICATE_DECL)
// ---------------------------------------------------------------------------

pub(super) fn check_duplicate_declarations(
    items: &[Spanned<TopDecl>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut seen: BTreeMap<&str, (&'static str, Span)> = BTreeMap::new();

    for item in items {
        let entry: Option<(&'static str, &str)> = match &item.node {
            TopDecl::Const { name, .. } => Some(("const", name.as_str())),
            TopDecl::Fn { name, .. } => Some(("fn", name.as_str())),
            TopDecl::Struct { name, fields, .. } => {
                let mut seen_fields: BTreeMap<&str, Span> = BTreeMap::new();
                for (fname, _) in fields {
                    if let Some(&prev_span) = seen_fields.get(fname.as_str()) {
                        let mut d = DiagnosticEnvelope::error(
                            "E_DUPLICATE_DECL",
                            OvenVerdict::Raw,
                            item.span,
                            format!("duplicate field '{fname}' in struct '{name}'"),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair(format!(
                            "Rename or remove the duplicate field '{fname}' in struct '{name}'."
                        ));
                        d.secondary_spans
                            .push((prev_span, format!("first declaration of field '{fname}'")));
                        diags.push(d);
                    } else {
                        seen_fields.insert(fname.as_str(), item.span);
                    }
                }
                Some(("struct", name.as_str()))
            }
            TopDecl::Enum { name, variants, .. } => {
                let mut seen_variants: BTreeMap<&str, Span> = BTreeMap::new();
                for (vname, _) in variants {
                    if let Some(&prev_span) = seen_variants.get(vname.as_str()) {
                        let mut d = DiagnosticEnvelope::error(
                            "E_DUPLICATE_DECL",
                            OvenVerdict::Raw,
                            item.span,
                            format!("duplicate variant '{vname}' in enum '{name}'"),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair(format!(
                            "Rename or remove the duplicate variant '{vname}' in enum '{name}'."
                        ));
                        d.secondary_spans
                            .push((prev_span, format!("first declaration of variant '{vname}'")));
                        diags.push(d);
                    } else {
                        seen_variants.insert(vname.as_str(), item.span);
                    }
                }
                Some(("enum", name.as_str()))
            }
            TopDecl::SBox { name, .. } => Some(("sbox", name.as_str())),
            TopDecl::Protocol { name, .. } => Some(("protocol", name.as_str())),
            TopDecl::SecParam { name, .. } => Some(("secparam", name.as_str())),
            TopDecl::Functionality { name, .. } => Some(("functionality", name.as_str())),
            TopDecl::Scheme { name, .. } => Some(("scheme", name.as_str())),
            TopDecl::SchemeAlias { name, .. } => Some(("scheme alias", name.as_str())),
            TopDecl::Theorem { name, .. } => Some(("theorem", name.as_str())),
            TopDecl::Lemma { name, .. } => Some(("lemma", name.as_str())),
            TopDecl::Game { name, .. } => Some(("game", name.as_str())),
            TopDecl::Reduction { name, .. } => Some(("reduction", name.as_str())),
            TopDecl::Simulator { name, .. } => Some(("simulator", name.as_str())),
            TopDecl::Oracle { name, .. } => Some(("oracle", name.as_str())),
            TopDecl::Stub { name, .. } => Some(("stub", name.as_str())),
            TopDecl::TypeAlias { name, .. } => Some(("type", name.as_str())),
            TopDecl::Module { name, .. } => Some(("module", name.as_str())),
            TopDecl::Algebra { name, .. } => Some(("algebra", name.as_str())),
            TopDecl::Assumption { name, games, .. } => {
                // Opus R2-2: Reject duplicate (case-insensitive) game names inside an `assumption`.
                let mut seen_games: BTreeMap<String, (String, Span)> = BTreeMap::new();
                for g in games {
                    if let TopDecl::Game { name: gname, .. } = &g.node {
                        let key = gname.trim().to_ascii_lowercase();
                        if let Some((prev_name, prev_span)) = seen_games.get(&key) {
                            let mut d = DiagnosticEnvelope::error(
                                "E_DUPLICATE_DECL",
                                OvenVerdict::Raw,
                                g.span,
                                format!(
                                    "duplicate game '{gname}' in assumption '{name}' (collides with '{prev_name}')"
                                ),
                            )
                            .with_cause(BurnCause::SyntaxOrTypeError)
                            .with_repair(format!(
                                "Remove or rename the duplicate game '{gname}' in assumption '{name}' so each assumption game (e.g. Real/Ideal) is unique."
                            ));
                            d.secondary_spans
                                .push((*prev_span, format!("first declaration of game '{prev_name}'")));
                            diags.push(d);
                        } else {
                            seen_games.insert(key, (gname.clone(), g.span));
                        }
                    }
                }
                None
            }
            _ => None,
        };

        // Duplicate parameter names within a declaration (e.g. repeated `secparam lambda`).
        let params_opt: Option<&[Param]> = match &item.node {
            TopDecl::Module { params, .. }
            | TopDecl::Scheme { params, .. }
            | TopDecl::Algebra { params, .. }
            | TopDecl::Functionality { params, .. }
            | TopDecl::Protocol { params, .. }
            | TopDecl::Reduction { params, .. }
            | TopDecl::Stub { params, .. }
            | TopDecl::Oracle { params, .. }
            | TopDecl::Assumption { params, .. }
            | TopDecl::Fn { params, .. }
            | TopDecl::Sketch { params, .. }
            | TopDecl::Game { params, .. }
            | TopDecl::Lemma { params, .. }
            | TopDecl::Theorem { params, .. } => Some(params.as_slice()),
            _ => None,
        };
        if let Some(params) = params_opt {
            let mut seen_params: BTreeMap<&str, Span> = BTreeMap::new();
            for p in params {
                if let Some(&prev_span) = seen_params.get(p.name.as_str()) {
                    let mut d = DiagnosticEnvelope::error(
                        "E_DUPLICATE_DECL",
                        OvenVerdict::Raw,
                        item.span,
                        format!("duplicate parameter '{}' in declaration", p.name),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!(
                        "Rename or remove the duplicate parameter '{}'.",
                        p.name
                    ));
                    d.secondary_spans
                        .push((prev_span, format!("first declaration of parameter '{}'", p.name)));
                    diags.push(d);
                } else {
                    seen_params.insert(p.name.as_str(), item.span);
                }
            }
        }

        if let Some((kind, name)) = entry {
            if let Some(&(prev_kind, prev_span)) = seen.get(name) {
                let mut d = DiagnosticEnvelope::error(
                    "E_DUPLICATE_DECL",
                    OvenVerdict::Raw,
                    item.span,
                    format!(
                        "duplicate {kind} declaration '{name}' (already declared as {prev_kind} in this scope)"
                    ),
                )
                .with_cause(BurnCause::SyntaxOrTypeError)
                .with_repair(format!(
                    "Rename or remove the duplicate declaration '{name}' so every symbol in scope is unique."
                ));
                d.secondary_spans
                    .push((prev_span, format!("previous {prev_kind} '{name}' declared here")));
                diags.push(d);
            } else {
                seen.insert(name, (kind, item.span));
            }
        }

        // Recurse into child declaration scopes (each module/scheme/algebra has its own scope;
        // `impl` bodies are ignored per D1).
        match &item.node {
            TopDecl::Module { body, .. } | TopDecl::Algebra { body, .. } => {
                check_duplicate_declarations(body, diags);
            }
            TopDecl::Scheme { name, body, .. } => {
                check_scheme_duplicate_members(name, body, diags);
            }
            TopDecl::Impl { .. } => {}
            _ => {}
        }
    }
}

fn canonical_scheme_role_synonym(name: &str) -> Option<&'static str> {
    match name {
        "enc" | "encrypt" => Some("encrypt"),
        "dec" | "decrypt" => Some("decrypt"),
        "gen" | "keygen" => Some("keygen"),
        "encaps" | "encapsulate" => Some("encapsulate"),
        "decaps" | "decapsulate" => Some("decapsulate"),
        "mac" | "tag" => Some("tag"),
        _ => None,
    }
}

fn check_scheme_duplicate_members(
    scheme_name: &str,
    body: &[Spanned<TopDecl>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut seen_names: BTreeMap<&str, (&'static str, Span)> = BTreeMap::new();
    let mut seen_roles: BTreeMap<&'static str, (&str, Span)> = BTreeMap::new();

    for item in body {
        let member: Option<(&'static str, &str, bool)> = match &item.node {
            TopDecl::Fn { name, .. } => Some(("method", name.as_str(), true)),
            TopDecl::SchemeAlias { name, .. } => Some(("alias", name.as_str(), true)),
            TopDecl::Const { name, .. } => Some(("const", name.as_str(), false)),
            TopDecl::TypeAlias { name, .. } => Some(("type", name.as_str(), false)),
            TopDecl::SBox { name, .. } => Some(("sbox", name.as_str(), false)),
            TopDecl::Struct { name, .. } => Some(("struct", name.as_str(), false)),
            TopDecl::Enum { name, .. } => Some(("enum", name.as_str(), false)),
            _ => None,
        };

        let Some((kind, name, is_method_like)) = member else {
            continue;
        };

        if let Some(&(prev_kind, prev_span)) = seen_names.get(name) {
            let mut d = DiagnosticEnvelope::error(
                "E_SCHEME_DUPLICATE_METHOD",
                OvenVerdict::Raw,
                item.span,
                format!(
                    "duplicate {kind} '{name}' in scheme '{scheme_name}' (already declared as {prev_kind})"
                ),
            )
            .with_cause(BurnCause::SyntaxOrTypeError)
            .with_repair(format!(
                "Remove or rename the duplicate member '{name}' in scheme '{scheme_name}'."
            ));
            d.secondary_spans.push((
                prev_span,
                format!("previous {prev_kind} '{name}' declared here"),
            ));
            diags.push(d);
            continue;
        }
        seen_names.insert(name, (kind, item.span));

        if is_method_like {
            if let Some(canon_role) = canonical_scheme_role_synonym(name) {
                if let Some(&(prev_name, prev_span)) = seen_roles.get(canon_role) {
                    let mut d = DiagnosticEnvelope::error(
                        "E_SCHEME_DUPLICATE_METHOD",
                        OvenVerdict::Raw,
                        item.span,
                        format!(
                            "conflicting role synonym '{name}' in scheme '{scheme_name}' (conflicts with '{prev_name}' for role '{canon_role}')"
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!(
                        "Keep only one method for role '{canon_role}' in scheme '{scheme_name}' (remove either '{prev_name}' or '{name}')."
                    ));
                    d.secondary_spans.push((
                        prev_span,
                        format!("previous '{canon_role}' method '{prev_name}' declared here"),
                    ));
                    diags.push(d);
                } else {
                    seen_roles.insert(canon_role, (name, item.span));
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// 18. Static Import Validation (E_IMPORT_NOT_FOUND) & Name Resolution (E_NAME_UNDEFINED)
// ---------------------------------------------------------------------------


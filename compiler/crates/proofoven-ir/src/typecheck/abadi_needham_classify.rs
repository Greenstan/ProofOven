use proofoven_syntax::*;
use std::collections::BTreeMap;

use crate::diag::DiagnosticEnvelope;
use crate::primitives::{PrimitiveKind, lookup_primitive_or_alias};
use crate::schemes::{SchemeKind, canonical_method_role};
use crate::types::TypedIr;

use super::abadi_needham_lint::lint_protocol_abadi_needham;
use super::cbcmac::{check_cbcmac_in_fn, check_cbcmac_in_proto, collect_cbcmac_calls_stmt, emit_cbcmac_varlen, stmt_has_fixed_len_check};

pub(super) fn check_abadi_needham_and_cbcmac(ir: &TypedIr, diags: &mut Vec<DiagnosticEnvelope>) {
    let file_allowed = file_allows_abadi_needham(&ir.ast.source);
    let schemes = build_scheme_kind_table(ir);
    walk_an_top_decls(&ir.ast.items, file_allowed, &schemes, diags);
}

/// Metadata for a user-declared `scheme`, keyed by its qualified name.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct SchemeKindMeta {
    pub(super) kind: SchemeKind,
    pub(super) is_aead: bool,
}

pub(super) type SchemeKindTable = BTreeMap<String, SchemeKindMeta>;

fn build_scheme_kind_table(ir: &TypedIr) -> SchemeKindTable {
    let mut table = BTreeMap::new();
    for scheme in &ir.schemes {
        if let Some(kind) = scheme.effective_kind {
            table.insert(
                scheme.qualified_name.clone(),
                SchemeKindMeta {
                    kind,
                    is_aead: scheme.is_aead,
                },
            );
        }
    }
    table
}

/// Extract `(owner_path, method)` from a callee expression like `AES_CTR.encrypt`,
/// `std.sym.AES_CTR.encrypt`, `M.S.encrypt`, or `Enc`.
fn split_callee_owner_path(callee: &Expr) -> Option<(Option<String>, String)> {
    match callee {
        Expr::Ident(name) => Some((None, name.clone())),
        Expr::Field { base, field } => {
            let mut segs = Vec::new();
            let mut cur = &base.node;
            loop {
                match cur {
                    Expr::Ident(name) => {
                        segs.push(name.clone());
                        break;
                    }
                    Expr::Field { base: b, field: f } => {
                        segs.push(f.clone());
                        cur = &b.node;
                    }
                    _ => return None,
                }
            }
            segs.reverse();
            Some((Some(segs.join(".")), field.clone()))
        }
        _ => None,
    }
}

fn lookup_scheme_meta<'a>(
    table: &'a SchemeKindTable,
    owner: &str,
) -> Option<SchemeKindMeta> {
    if let Some(meta) = table.get(owner) {
        return Some(*meta);
    }
    // Support calls from inside a module that omit the module prefix, e.g.
    // `W.encrypt` resolving to `Crypto.W.encrypt`, but only when unambiguous.
    let suffix = format!(".{owner}");
    let mut matches = table
        .iter()
        .filter(|(qualified, _)| qualified.ends_with(&suffix));
    let (_, first) = matches.next()?;
    if matches.next().is_some() {
        return None;
    }
    Some(*first)
}

fn scheme_call_meta(
    callee: &Expr,
    table: &SchemeKindTable,
) -> Option<(SchemeKindMeta, String)> {
    let (owner, method) = split_callee_owner_path(callee)?;
    let owner = owner?;
    let meta = lookup_scheme_meta(table, &owner)?;
    Some((meta, method))
}

fn has_allow_abadi_needham_attr(attrs: &[Attr]) -> bool {
    attrs.iter().any(attr_allows_abadi_needham)
}

fn attr_allows_abadi_needham(attr: &Attr) -> bool {
    attr.name == "allow" && attr.args.iter().any(|a| is_an_allow_arg(&a.value.node))
}

fn is_an_allow_arg(expr: &Expr) -> bool {
    match expr {
        Expr::Ident(s) | Expr::Str(s) => matches!(
            s.as_str(),
            "abadi_needham"
                | "W_AN_ENC_WITHOUT_MAC"
                | "W_AN_MISSING_IDENTITY"
                | "W_AN_MISSING_FRESHNESS"
                | "W_CBCMAC_VARLEN"
                | "cbcmac_varlen"
        ),
        _ => false,
    }
}

fn file_allows_abadi_needham(source: &str) -> bool {
    let lines: Vec<&str> = source.lines().collect();
    for (idx, raw) in lines.iter().enumerate() {
        let trimmed = raw.trim();
        if trimmed.is_empty() || trimmed.starts_with("//") {
            continue;
        }
        if trimmed.contains("#![allow(abadi_needham") {
            return true;
        }
        let is_allow_line = trimmed == "@allow(abadi_needham)"
            || trimmed == "[allow(abadi_needham)]";
        if is_allow_line {
            for next_raw in &lines[idx + 1..] {
                let next = next_raw.trim();
                if next.is_empty() || next.starts_with("//") {
                    continue;
                }
                if next.starts_with("level ")
                    || next.starts_with("import ")
                    || next.starts_with("@allow(")
                    || next.starts_with("[allow(")
                {
                    return true;
                }
                break;
            }
        }
    }
    false
}

fn walk_an_top_decls(
    decls: &[Spanned<TopDecl>],
    inherited_allow: bool,
    schemes: &SchemeKindTable,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for item in decls {
        match &item.node {
            TopDecl::Module { attrs, body, .. }
            | TopDecl::Algebra { attrs, body, .. }
            | TopDecl::Scheme { attrs, body, .. } => {
                let allow = inherited_allow || has_allow_abadi_needham_attr(attrs);
                walk_an_top_decls(body, allow, schemes, diags);
            }
            TopDecl::Impl { .. } => {}
            TopDecl::Protocol { attrs, name, params, body, .. } => {
                let allow = inherited_allow || has_allow_abadi_needham_attr(attrs);
                if !allow {
                    lint_protocol_abadi_needham(name, body, schemes, diags);
                    check_cbcmac_in_proto(name, params, body, diags);
                }
            }
            TopDecl::Functionality { attrs, name, params, body, .. } => {
                let allow = inherited_allow || has_allow_abadi_needham_attr(attrs);
                if !allow {
                    check_cbcmac_in_proto(name, params, body, diags);
                }
            }
            TopDecl::Fn { attrs, name, params, body, .. } => {
                let allow = inherited_allow || has_allow_abadi_needham_attr(attrs);
                if !allow {
                    check_cbcmac_in_fn(name, params, body, diags);
                }
            }
            TopDecl::Game { attrs, name, body, .. } => {
                let allow = inherited_allow || has_allow_abadi_needham_attr(attrs);
                if !allow {
                    check_cbcmac_in_fn(name, &[], body, diags);
                }
            }
            TopDecl::Assumption { attrs, games, .. } => {
                let allow = inherited_allow || has_allow_abadi_needham_attr(attrs);
                walk_an_top_decls(games, allow, schemes, diags);
            }
            TopDecl::Reduction { attrs, name, params, body, .. } => {
                let allow = inherited_allow || has_allow_abadi_needham_attr(attrs);
                if !allow {
                    check_cbcmac_in_fn(name, params, body, diags);
                }
            }
            TopDecl::Stmt(s) => {
                if !inherited_allow {
                    let mut calls = Vec::new();
                    collect_cbcmac_calls_stmt(s, item.span, &mut calls);
                    if !calls.is_empty() && !stmt_has_fixed_len_check(s) {
                        for span in calls {
                            emit_cbcmac_varlen("top-level script", span, diags);
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

/// Extract `(owner, method)` from a callee expression like `AES_CTR.encrypt`,
/// `std.sym.AES_CTR.encrypt`, or `Enc`.
pub(super) fn split_callee_owner_method(callee: &Expr) -> (Option<&str>, &str) {
    match callee {
        Expr::Ident(name) => (None, name.as_str()),
        Expr::Field { base, field } => {
            let owner = match &base.node {
                Expr::Ident(o) => Some(o.as_str()),
                Expr::Field { field: o, .. } => Some(o.as_str()),
                _ => None,
            };
            (owner, field.as_str())
        }
        _ => (None, ""),
    }
}

pub(super) fn is_unauthenticated_sym_enc(callee: &Expr, schemes: &SchemeKindTable) -> bool {
    if let Some((meta, method)) = scheme_call_meta(callee, schemes) {
        let role = canonical_method_role(&method);
        return matches!(
            (meta.kind, meta.is_aead, role),
            (SchemeKind::SymEnc | SchemeKind::BlockCipher, false, Some("encrypt"))
        );
    }
    let (owner, method) = split_callee_owner_method(callee);
    if matches!(method, "encrypt" | "enc" | "encrypt_block" | "seal") {
        if let Some(owner) = owner {
            if let Some(info) = lookup_primitive_or_alias(owner) {
                return matches!(
                    info.kind,
                    PrimitiveKind::SymEncMode
                        | PrimitiveKind::BlockCipher
                        | PrimitiveKind::StreamCipher
                        | PrimitiveKind::ClassicalCipher
                );
            }
            // Bare `Enc` / `SymEnc` language-level encryption constructor.
            if matches!(owner, "Enc" | "Encrypt" | "SymEnc") {
                return true;
            }
        }
    }
    matches!(method, "AES_CBC" | "AES_CBC_NoMAC" | "AES_CTR" | "AES_CFB" | "AES_OFB")
        || matches!(owner, Some("Enc" | "Encrypt" | "SymEnc"))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum AuthCallKind {
    Encrypt,
    Sign,
}

pub(super) fn classify_auth_enc_or_sign_call(
    callee: &Expr,
    schemes: &SchemeKindTable,
) -> Option<AuthCallKind> {
    if let Some((meta, method)) = scheme_call_meta(callee, schemes) {
        match (meta.kind, canonical_method_role(&method)) {
            (SchemeKind::SymEnc | SchemeKind::PKE, Some("encrypt")) => {
                return Some(AuthCallKind::Encrypt);
            }
            (SchemeKind::Sig, Some("sign")) => return Some(AuthCallKind::Sign),
            _ => {}
        }
    }
    let (owner, method) = split_callee_owner_method(callee);
    if matches!(method, "encrypt" | "enc" | "seal") {
        if let Some(owner) = owner {
            if let Some(info) = lookup_primitive_or_alias(owner) {
                if matches!(
                    info.kind,
                    PrimitiveKind::Aead
                        | PrimitiveKind::SymEncMode
                        | PrimitiveKind::BlockCipher
                        | PrimitiveKind::StreamCipher
                        | PrimitiveKind::Pke
                ) {
                    return Some(AuthCallKind::Encrypt);
                }
            } else if matches!(owner, "AEAD" | "PKE" | "SymEnc" | "Enc") {
                return Some(AuthCallKind::Encrypt);
            }
        }
    }
    if method == "sign" {
        if let Some(owner) = owner {
            if let Some(info) = lookup_primitive_or_alias(owner) {
                if matches!(
                    info.kind,
                    PrimitiveKind::Signature
                        | PrimitiveKind::ThresholdSig
                        | PrimitiveKind::AdaptorSig
                ) {
                    return Some(AuthCallKind::Sign);
                }
            } else if matches!(owner, "Sig" | "DS" | "Sign") {
                return Some(AuthCallKind::Sign);
            }
        }
    }
    match (owner, method) {
        (None, "Enc" | "Encrypt" | "SymEnc" | "AEAD_Enc") => Some(AuthCallKind::Encrypt),
        (None, "Sign" | "Sig") => Some(AuthCallKind::Sign),
        _ => None,
    }
}

pub(super) fn is_integrity_call(callee: &Expr, schemes: &SchemeKindTable) -> bool {
    if is_integrity_scheme_call(callee, schemes) {
        return true;
    }
    let (owner, method) = split_callee_owner_method(callee);
    if let Some(owner) = owner {
        if let Some(info) = lookup_primitive_or_alias(owner) {
            return matches!(
                info.kind,
                PrimitiveKind::Aead
                    | PrimitiveKind::Mac
                    | PrimitiveKind::Signature
                    | PrimitiveKind::ThresholdSig
                    | PrimitiveKind::AdaptorSig
                    | PrimitiveKind::Kdf
                    | PrimitiveKind::Zkp
            ) || matches!(
                method,
                "verify" | "verify_block" | "mac" | "tag" | "sign" | "keyed_hash"
            );
        }
    }
    // Bare primitive function calls such as `HMAC_SHA256(k, m)` or `AES_CMAC(k, m)`.
    if let Expr::Ident(name) = callee {
        if let Some(info) = lookup_primitive_or_alias(name) {
            return matches!(
                info.kind,
                PrimitiveKind::Mac
                    | PrimitiveKind::Signature
                    | PrimitiveKind::Kdf
                    | PrimitiveKind::Aead
            );
        }
    }
    false
}

fn is_integrity_scheme_call(callee: &Expr, schemes: &SchemeKindTable) -> bool {
    let Some((meta, _method)) = scheme_call_meta(callee, schemes) else {
        return false;
    };
    meta.is_aead
        || matches!(
            meta.kind,
            SchemeKind::MAC | SchemeKind::Sig
        )
}

pub(super) fn expr_contains_integrity_call(expr: &Expr, schemes: &SchemeKindTable) -> bool {
    match expr {
        Expr::Call { callee, using, args } => {
            is_integrity_call(&callee.node, schemes)
                || expr_contains_integrity_call(&callee.node, schemes)
                || using
                    .iter()
                    .any(|(_, e)| expr_contains_integrity_call(&e.node, schemes))
                || args
                    .iter()
                    .any(|a| expr_contains_integrity_call(&a.value.node, schemes))
        }
        Expr::Ident(_) | Expr::Int(_) | Expr::BigInt(_) | Expr::Float(_)
        | Expr::Bool(_) | Expr::Str(_) | Expr::Bits { .. } | Expr::HexBytes(_) => false,
        Expr::Field { base, .. } => expr_contains_integrity_call(&base.node, schemes),
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => expr_contains_integrity_call(&expr.node, schemes),
        Expr::Binary { lhs, rhs, .. } => {
            expr_contains_integrity_call(&lhs.node, schemes)
                || expr_contains_integrity_call(&rhs.node, schemes)
        }
        Expr::Index { base, index } => {
            expr_contains_integrity_call(&base.node, schemes)
                || expr_contains_integrity_call(&index.node, schemes)
        }
        Expr::Slice { base, start, end, .. } => {
            expr_contains_integrity_call(&base.node, schemes)
                || start
                    .as_ref()
                    .is_some_and(|s| expr_contains_integrity_call(&s.node, schemes))
                || end
                    .as_ref()
                    .is_some_and(|e| expr_contains_integrity_call(&e.node, schemes))
        }
        Expr::Range { start, end, .. } => {
            expr_contains_integrity_call(&start.node, schemes)
                || expr_contains_integrity_call(&end.node, schemes)
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            xs.iter().any(|e| expr_contains_integrity_call(&e.node, schemes))
        }
        Expr::Map(xs) => xs
            .iter()
            .any(|(k, v)| {
                expr_contains_integrity_call(&k.node, schemes)
                    || expr_contains_integrity_call(&v.node, schemes)
            }),
        Expr::ListComp { elem, iter, filter, .. }
        | Expr::SetComp { elem, iter, filter, .. } => {
            expr_contains_integrity_call(&elem.node, schemes)
                || expr_contains_integrity_call(&iter.node, schemes)
                || filter
                    .as_ref()
                    .is_some_and(|f| expr_contains_integrity_call(&f.node, schemes))
        }
        Expr::Lambda { body: LambdaBody::Expr(e), .. } => {
            expr_contains_integrity_call(&e.node, schemes)
        }
        Expr::Lambda { body: LambdaBody::Block(stmts), .. } => stmts.iter().any(|s| match &s.node {
            Stmt::Assign { value, .. } => expr_contains_integrity_call(&value.node, schemes),
            Stmt::Expr(e) | Stmt::Output(e) | Stmt::Yield(e) => {
                expr_contains_integrity_call(&e.node, schemes)
            }
            Stmt::Return(Some(e)) => expr_contains_integrity_call(&e.node, schemes),
            _ => false,
        }),
        Expr::IfExpr { cond, then_expr, else_expr } => {
            expr_contains_integrity_call(&cond.node, schemes)
                || expr_contains_integrity_call(&then_expr.node, schemes)
                || expr_contains_integrity_call(&else_expr.node, schemes)
        }
        _ => false,
    }
}


use proofoven_syntax::{Expr, Span, Spanned, Stmt, TopDecl};
use std::collections::{BTreeMap, BTreeSet};

use crate::type_canon::CanonType;

use super::contract_helpers::{is_pk_param_name, is_sk_param_name};
use super::kinds::{MethodRoleSpec, SchemeKind};
use super::single::MethodRecord;
use super::types::SchemeDiag;

// ---------------------------------------------------------------------------
// Kind inference & declared/inferred compatibility
// ---------------------------------------------------------------------------

pub(super) fn infer_scheme_kind(
    records: &[MethodRecord<'_>],
    by_role: &BTreeMap<&'static str, usize>,
) -> Option<SchemeKind> {
    let has = |role: &str| by_role.contains_key(role);

    if has("encapsulate") || has("decapsulate") {
        return Some(SchemeKind::KEM);
    }
    if has("sign") {
        return Some(SchemeKind::Sig);
    }
    if has("tag") {
        return Some(SchemeKind::MAC);
    }
    if has("encrypt") || has("decrypt") {
        // Distinguish PKE vs SymEnc (§4.2):
        // PKE if `keygen` returns a 2-tuple AND `encrypt`/`decrypt` use split keys (`pk` vs `sk`).
        if let (Some(&kg_i), Some(&enc_i), Some(&dec_i)) = (
            by_role.get("keygen"),
            by_role.get("encrypt"),
            by_role.get("decrypt"),
        ) {
            let kg = &records[kg_i];
            let enc = &records[enc_i];
            let dec = &records[dec_i];
            if !enc.info.is_alias
                && !dec.info.is_alias
                && keygen_returns_two_tuple(kg)
                && has_pke_key_split(enc, dec)
            {
                return Some(SchemeKind::PKE);
            }
        }
        return Some(SchemeKind::SymEnc);
    }
    if has("commit") {
        return Some(SchemeKind::Commitment);
    }
    if has("hash") {
        return Some(SchemeKind::Hash);
    }
    if has("encode") || has("decode") {
        return Some(SchemeKind::Codec);
    }
    None
}

fn keygen_returns_two_tuple(kg: &MethodRecord<'_>) -> bool {
    if let CanonType::Tuple(elems) = &kg.info.canon_ret {
        return elems.len() == 2;
    }
    if kg.info.ret.is_none() {
        if let Some(body) = kg.body {
            return body_returns_two_tuple(body);
        }
    }
    false
}

fn body_returns_two_tuple(stmts: &[Spanned<Stmt>]) -> bool {
    for stmt in stmts.iter().rev() {
        match &stmt.node {
            Stmt::Return(Some(e)) | Stmt::Expr(e) => {
                return matches!(&e.node, Expr::Tuple(xs) if xs.len() == 2);
            }
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                if body_returns_two_tuple(then_branch)
                    || else_branch
                        .as_ref()
                        .is_some_and(|b| body_returns_two_tuple(b))
                {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn has_pke_key_split(enc: &MethodRecord<'_>, dec: &MethodRecord<'_>) -> bool {
    let enc_names: BTreeSet<&str> = enc.info.params.iter().map(|p| p.name.as_str()).collect();
    let dec_names: BTreeSet<&str> = dec.info.params.iter().map(|p| p.name.as_str()).collect();

    let enc_has_pk = enc.role_overrides.contains_key("pk")
        || enc
            .info
            .params
            .iter()
            .any(|p| is_pk_param_name(&p.name) && !dec_names.contains(p.name.as_str()));
    let dec_has_sk = dec.role_overrides.contains_key("sk")
        || dec
            .info
            .params
            .iter()
            .any(|p| is_sk_param_name(&p.name) && !enc_names.contains(p.name.as_str()));

    if enc_has_pk && dec_has_sk {
        return true;
    }
    // Also detect split when `keygen` returns a 2-tuple, encrypt & decrypt share no param names,
    // and both take >= 2 params.
    let shared_count = enc_names.intersection(&dec_names).count();
    shared_count == 0 && enc.info.params.len() >= 2 && dec.info.params.len() >= 2
}

fn kinds_compatible(
    declared: SchemeKind,
    inferred: SchemeKind,
    by_role: &BTreeMap<&'static str, usize>,
) -> bool {
    if declared == inferred {
        return true;
    }
    match (declared, inferred) {
        (SchemeKind::BlockCipher, SchemeKind::SymEnc)
        | (SchemeKind::SymEnc, SchemeKind::BlockCipher) => true,
        // Allow `is PKE` when keygen+encrypt+decrypt are all present (let PKE contract checks
        // pinpoint any tuple/pk/sk issue rather than emitting a generic kind mismatch).
        (SchemeKind::PKE, SchemeKind::SymEnc) => {
            by_role.contains_key("keygen")
                && by_role.contains_key("encrypt")
                && by_role.contains_key("decrypt")
        }
        _ => false,
    }
}

pub(super) fn check_declared_kind_presence(
    scheme_name: &str,
    scheme_span: Span,
    declared_kinds: &[SchemeKind],
    inferred_kind: Option<SchemeKind>,
    _records: &[MethodRecord<'_>],
    by_role: &BTreeMap<&'static str, usize>,
    diags: &mut Vec<SchemeDiag>,
) {
    for &kind in declared_kinds {
        let contract = kind.contract();
        let missing: Vec<&MethodRoleSpec> = contract
            .required
            .iter()
            .filter(|req| {
                !by_role.contains_key(req.role)
                    && !req.synonyms.iter().any(|syn| by_role.contains_key(syn))
            })
            .collect();

        let incompatible_inferred = inferred_kind.filter(|&inf| {
            !kinds_compatible(kind, inf, by_role)
                && !declared_kinds.iter().any(|&dk| kinds_compatible(dk, inf, by_role))
        });

        if !missing.is_empty() {
            let missing_desc: Vec<String> = missing
                .iter()
                .map(|m| {
                    if m.synonyms.len() > 1 {
                        format!("`{}` (or `{}`)", m.synonyms[0], m.synonyms[1..].join("`/`"))
                    } else {
                        format!("`{}`", m.role)
                    }
                })
                .collect();
            let extra = match incompatible_inferred {
                Some(inf) => format!(" (methods infer kind `{inf}` instead)"),
                None => String::new(),
            };
            diags.push(SchemeDiag {
                code: "E_SCHEME_KIND_MISMATCH".to_string(),
                is_error: true,
                message: format!(
                    "scheme '{scheme_name}' declares `is {kind}` but is missing required method(s): {}{extra}",
                    missing_desc.join(", ")
                ),
                repair: format!(
                    "Implement {} on scheme '{scheme_name}', or change `is {kind}` to match the declared methods.",
                    missing_desc.join(" and ")
                ),
                span: scheme_span,
            });
        } else if let Some(inf) = incompatible_inferred {
            diags.push(SchemeDiag {
                code: "E_SCHEME_KIND_MISMATCH".to_string(),
                is_error: true,
                message: format!(
                    "scheme '{scheme_name}' declares `is {kind}` but its methods infer incompatible kind `{inf}`"
                ),
                repair: format!(
                    "Update the scheme header to `is {inf}` or adjust the method signatures to satisfy `{kind}`."
                ),
                span: scheme_span,
            });
        }
    }
}

/// Validate `claim: <Scheme> is <Notion>` applicability against declared or inferred scheme kinds.
pub fn check_theorem_claim_notions(
    decls: &[&Spanned<TopDecl>],
    diags: &mut Vec<crate::diag::DiagnosticEnvelope>,
) {
    use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
    use proofoven_syntax::{BinOp, TopDecl};

    const KNOWN_SCHEME_NOTIONS: &[&str] = &[
        "IND_CPA", "IND_CCA", "IND_CCA2", "OW_CPA", "INT_CTXT",
        "EUF_CMA", "sUF_CMA", "SUF_CMA", "PRP", "SPRP",
        "CR", "CRHF", "KEM_IND_CPA", "KEM_IND_CCA", "Hiding", "Binding",
    ];

    fn scheme_kinds_from_decl(kinds: &[String], bounds: &[String], body: &[Spanned<TopDecl>]) -> Vec<SchemeKind> {
        let mut out = Vec::new();
        for s in kinds.iter().chain(bounds.iter()) {
            if let Some(k) = SchemeKind::parse(s) {
                if !out.contains(&k) {
                    out.push(k);
                }
            }
        }
        if !out.is_empty() {
            return out;
        }
        let mut by_role: BTreeMap<&'static str, usize> = BTreeMap::new();
        for (idx, m) in body.iter().enumerate() {
            let mname = match &m.node {
                TopDecl::Fn { name, .. } | TopDecl::SchemeAlias { name, .. } => name.as_str(),
                _ => continue,
            };
            if let Some(rk) = super::kinds::canonical_method_role(mname) {
                by_role.entry(rk).or_insert(idx);
            }
        }
        let has = |r: &str| by_role.contains_key(r);
        if has("encapsulate") || has("decapsulate") {
            out.push(SchemeKind::KEM);
        } else if has("sign") {
            out.push(SchemeKind::Sig);
        } else if has("tag") {
            out.push(SchemeKind::MAC);
        } else if has("encrypt") || has("decrypt") {
            out.push(SchemeKind::SymEnc);
        } else if has("commit") {
            out.push(SchemeKind::Commitment);
        } else if has("hash") {
            out.push(SchemeKind::Hash);
        } else if has("encode") || has("decode") {
            out.push(SchemeKind::Codec);
        }
        out
    }

    fn collect_mod_schemes(items: &[Spanned<TopDecl>], prefix: &[String], out: &mut BTreeMap<String, Vec<SchemeKind>>) {
        for item in items {
            match &item.node {
                TopDecl::Module { name, body, .. } => {
                    let mut next = prefix.to_vec();
                    next.push(name.clone());
                    collect_mod_schemes(body, &next, out);
                }
                TopDecl::Scheme { name, kinds, bounds, body, .. } => {
                    let ks = scheme_kinds_from_decl(kinds, bounds, body);
                    if !ks.is_empty() {
                        let q = if prefix.is_empty() { name.clone() } else { format!("{}.{name}", prefix.join(".")) };
                        out.entry(name.clone()).or_insert_with(|| ks.clone());
                        out.insert(q, ks);
                    }
                }
                _ => {}
            }
        }
    }

    fn collect_notion_atoms<'a>(expr: &'a Expr, span: Span, out: &mut Vec<(String, String, Span)>) {
        match expr {
            Expr::Binary { op: BinOp::And | BinOp::Or | BinOp::Implies | BinOp::Iff, lhs, rhs } => {
                collect_notion_atoms(&lhs.node, lhs.span, out);
                collect_notion_atoms(&rhs.node, rhs.span, out);
            }
            Expr::Binary { op: BinOp::IsNotion, lhs, rhs } => {
                if let (Some(scheme_path), Some(notion_path)) =
                    (super::analyze::expr_fn_path(&lhs.node), super::analyze::expr_fn_path(&rhs.node))
                {
                    let notion = notion_path.rsplit('.').next().unwrap_or(&notion_path).to_string();
                    out.push((scheme_path, notion, span));
                }
            }
            _ => {}
        }
    }

    let mut scheme_kinds: BTreeMap<String, Vec<SchemeKind>> = BTreeMap::new();
    for decl in decls {
        match &decl.node {
            TopDecl::Module { name, body, .. } => {
                collect_mod_schemes(body, std::slice::from_ref(name), &mut scheme_kinds);
            }
            TopDecl::Scheme { name, kinds, bounds, body, .. } => {
                let ks = scheme_kinds_from_decl(kinds, bounds, body);
                if !ks.is_empty() {
                    scheme_kinds.entry(name.clone()).or_insert(ks);
                }
            }
            _ => {}
        }
    }

    for decl in decls {
        let (decl_kind, tname, claim) = match &decl.node {
            TopDecl::Theorem { name, headers, .. } => ("theorem", name.as_str(), headers.claim.as_ref()),
            TopDecl::Lemma { name, headers, .. } => ("lemma", name.as_str(), headers.claim.as_ref()),
            _ => continue,
        };
        let Some(claim_spanned) = claim else { continue };
        let mut atoms = Vec::new();
        collect_notion_atoms(&claim_spanned.node, claim_spanned.span, &mut atoms);
        for (scheme_path, notion, span) in atoms {
            if !KNOWN_SCHEME_NOTIONS.contains(&notion.as_str()) {
                continue;
            }
            let Some(kinds) = scheme_kinds
                .get(&scheme_path)
                .or_else(|| scheme_path.rsplit('.').next().and_then(|s| scheme_kinds.get(s)))
            else {
                continue;
            };
            if !kinds.iter().any(|k| k.accepts_notion(&notion)) {
                let kind_list = kinds.iter().map(|k| k.name()).collect::<Vec<_>>().join(" + ");
                let valid_list: Vec<&str> = kinds
                    .iter()
                    .flat_map(|k| k.applicable_notions().iter().copied())
                    .collect();
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_SCHEME_KIND_MISMATCH",
                        OvenVerdict::Raw,
                        span,
                        format!(
                            "{decl_kind} '{tname}' claims security notion '{notion}' on scheme '{scheme_path}' of kind `{kind_list}`, which does not apply (applicable: [{}])",
                            valid_list.join(", ")
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(if valid_list.is_empty() {
                        format!("Scheme kind `{kind_list}` has no standard security notions.")
                    } else {
                        format!("Use an applicable notion for `{kind_list}` (e.g. `{}`).", valid_list[0])
                    }),
                );
            }
        }
    }
}

pub(super) fn check_inferred_missing_partners(
    scheme_name: &str,
    one_way: bool,
    allow_missing_inverse: bool,
    records: &[MethodRecord<'_>],
    by_role: &BTreeMap<&'static str, usize>,
    diags: &mut Vec<SchemeDiag>,
) {
    let has = |role: &str| by_role.contains_key(role);

    if let Some(&enc_i) = by_role.get("encrypt") {
        if !has("decrypt") && !one_way && !allow_missing_inverse {
            diags.push(SchemeDiag {
                code: "W_SCHEME_MISSING_DECRYPT".to_string(),
                is_error: false,
                message: format!(
                    "scheme '{scheme_name}' defines `{}` without a companion `decrypt` (or `dec`) method",
                    records[enc_i].info.name
                ),
                repair: "Add a matching `decrypt` method, derive `decrypt = encrypt^-1`, or mark the scheme `@one_way` / `@allow(scheme_missing_inverse)`.".to_string(),
                span: records[enc_i].info.span,
            });
        }
    }
    if let Some(&dec_i) = by_role.get("decrypt") {
        if !has("encrypt") {
            diags.push(SchemeDiag {
                code: "W_SCHEME_MISSING_ENCRYPT".to_string(),
                is_error: false,
                message: format!(
                    "scheme '{scheme_name}' defines `{}` without a companion `encrypt` (or `enc`) method",
                    records[dec_i].info.name
                ),
                repair: "Add a matching `encrypt` method or remove the standalone `decrypt` method.".to_string(),
                span: records[dec_i].info.span,
            });
        }
    }
    if let Some(&sign_i) = by_role.get("sign") {
        if !has("verify") {
            diags.push(SchemeDiag {
                code: "W_SCHEME_MISSING_VERIFY".to_string(),
                is_error: false,
                message: format!(
                    "scheme '{scheme_name}' defines `{}` without a companion `verify` method",
                    records[sign_i].info.name
                ),
                repair: "Add a matching `verify` method returning `Bool`.".to_string(),
                span: records[sign_i].info.span,
            });
        }
    }
    if let Some(&tag_i) = by_role.get("tag") {
        if !has("verify") {
            diags.push(SchemeDiag {
                code: "W_SCHEME_MISSING_VERIFY".to_string(),
                is_error: false,
                message: format!(
                    "scheme '{scheme_name}' defines `{}` without a companion `verify` method",
                    records[tag_i].info.name
                ),
                repair: "Add a matching `verify` method returning `Bool`.".to_string(),
                span: records[tag_i].info.span,
            });
        }
    }
    if let Some(&encaps_i) = by_role.get("encapsulate") {
        if !has("decapsulate") {
            diags.push(SchemeDiag {
                code: "W_SCHEME_MISSING_DECAPS".to_string(),
                is_error: false,
                message: format!(
                    "scheme '{scheme_name}' defines `{}` without a companion `decapsulate` (or `decaps`) method",
                    records[encaps_i].info.name
                ),
                repair: "Add a matching `decapsulate` method to recover the shared secret.".to_string(),
                span: records[encaps_i].info.span,
            });
        }
    }
    if let Some(&commit_i) = by_role.get("commit") {
        if !has("open") && !has("verify") {
            diags.push(SchemeDiag {
                code: "W_SCHEME_MISSING_VERIFY".to_string(),
                is_error: false,
                message: format!(
                    "scheme '{scheme_name}' defines `{}` without a companion `open` or `verify` method",
                    records[commit_i].info.name
                ),
                repair: "Add a matching `open` or `verify` method returning `Bool`.".to_string(),
                span: records[commit_i].info.span,
            });
        }
    }
}

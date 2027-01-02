use proofoven_syntax::{Attr, BinOp, Expr, Span, Spanned, Stmt, TopDecl, UnaryOp};
use std::collections::{BTreeMap, BTreeSet};

use crate::attrs::has_attr;
use crate::flow::ProgramFlowAnalysis;
use crate::invert::{derive_inverse, DeriveContext};
use crate::type_canon::{canonicalize_type, CanonType, TypeAliasTable};

use super::analyze::{expr_fn_path, VisibleFn};
use super::attrs::{
    attrs_have_allow_tag, extract_auto_test_trials, extract_correctness_delta, extract_roles_attr,
};
use super::body_warnings::check_body_warnings;
use super::contracts_hash_commit::{check_commitment_contract, check_hash_contract};
use super::contracts_kem::check_kem_contract;
use super::contracts_mac_codec::{check_codec_contract, check_mac_contract};
use super::contracts_pke::check_pke_contract;
use super::contracts_sig::check_sig_contract;
use super::contracts_symenc::check_symenc_contract;
use super::kind_infer::{
    check_declared_kind_presence, check_inferred_missing_partners, infer_scheme_kind,
};
use super::kinds::{canonical_method_role, SchemeKind};
use super::probabilistic::{build_visible_prob_set, is_expr_probabilistic, is_stmts_probabilistic};
use super::types::{MethodParamInfo, SchemeInfo, SchemeMethodInfo};

// ===========================================================================
// 5. Per-Scheme Analysis, Role Inference, Contract & Body Checks
// ===========================================================================

pub(super) struct MethodRecord<'a> {
    pub(super) info: SchemeMethodInfo,
    pub(super) attrs: &'a [Attr],
    pub(super) body: Option<&'a [Spanned<Stmt>]>,
    pub(super) role_overrides: BTreeMap<String, Vec<String>>,
}

#[allow(clippy::too_many_arguments)]
pub(super) fn analyze_single_scheme<'a>(
    name: &str,
    qualified_name: &str,
    span: Span,
    attrs: &[Attr],
    kinds: &[String],
    bounds: &[String],
    body: &'a [Spanned<TopDecl>],
    aliases: &TypeAliasTable,
    visible_fns: &BTreeMap<String, VisibleFn<'a>>,
    prob_closure: &BTreeSet<String>,
    flow_analysis: &ProgramFlowAnalysis,
    derive_ctx: &DeriveContext,
    inherited_allow_missing_inverse: bool,
) -> SchemeInfo {
    let visible_prob = build_visible_prob_set(prob_closure, qualified_name);

    // 1. Collect methods (`TopDecl::Fn` and `TopDecl::SchemeAlias`)
    let mut records: Vec<MethodRecord<'a>> = Vec::new();
    let mut by_role: BTreeMap<&'static str, usize> = BTreeMap::new();
    let mut alias_inv_targets: Vec<(String, String, Span)> = Vec::new();
    let mut unresolved_role_aliases: Vec<(String, String, Span)> = Vec::new();

    for member in body {
        match &member.node {
            TopDecl::Fn {
                attrs: m_attrs,
                name: m_name,
                params,
                ret,
                body: m_body,
                ..
            } => {
                let role_key = canonical_method_role(m_name);
                let param_infos: Vec<MethodParamInfo> = params
                    .iter()
                    .map(|p| MethodParamInfo {
                        name: p.name.clone(),
                        ty: p.ty.clone(),
                        canon_ty: p
                            .ty
                            .as_ref()
                            .map(|t| canonicalize_type(t, aliases))
                            .unwrap_or(CanonType::Any),
                        has_default: p.default.is_some(),
                    })
                    .collect();
                let canon_ret = ret
                    .as_ref()
                    .map(|t| canonicalize_type(t, aliases))
                    .unwrap_or(CanonType::Any);
                let q_key = format!("{qualified_name}.{m_name}");
                let probabilistic =
                    prob_closure.contains(&q_key) || is_stmts_probabilistic(m_body, &visible_prob);
                let idx = records.len();
                if let Some(rk) = role_key {
                    by_role.entry(rk).or_insert(idx);
                }
                records.push(MethodRecord {
                    info: SchemeMethodInfo {
                        name: m_name.clone(),
                        role_key: role_key.map(str::to_string),
                        params: param_infos,
                        ret: ret.clone(),
                        canon_ret,
                        probabilistic,
                        is_alias: false,
                        alias_target: None,
                        span: member.span,
                    },
                    attrs: m_attrs,
                    body: Some(m_body),
                    role_overrides: extract_roles_attr(m_attrs),
                });
            }
            TopDecl::SchemeAlias {
                attrs: a_attrs,
                name: a_name,
                value,
            } => {
                let role_key = canonical_method_role(a_name);
                let resolved_fn = expr_fn_path(&value.node).and_then(|path| visible_fns.get(&path));
                let idx = records.len();
                if let Some(rk) = role_key {
                    by_role.entry(rk).or_insert(idx);
                }
                if let Some(target_fn) = resolved_fn {
                    let param_infos: Vec<MethodParamInfo> = target_fn
                        .params
                        .iter()
                        .map(|p| MethodParamInfo {
                            name: p.name.clone(),
                            ty: p.ty.clone(),
                            canon_ty: p
                                .ty
                                .as_ref()
                                .map(|t| canonicalize_type(t, aliases))
                                .unwrap_or(CanonType::Any),
                            has_default: p.default.is_some(),
                        })
                        .collect();
                    let ret = target_fn.ret.cloned();
                    let canon_ret = ret
                        .as_ref()
                        .map(|t| canonicalize_type(t, aliases))
                        .unwrap_or(CanonType::Any);
                    let q_key = format!("{qualified_name}.{a_name}");
                    let probabilistic = prob_closure.contains(&q_key)
                        || prob_closure.contains(&target_fn.qualified_name)
                        || is_stmts_probabilistic(target_fn.body, &visible_prob)
                        || is_expr_probabilistic(&value.node, &visible_prob);
                    records.push(MethodRecord {
                        info: SchemeMethodInfo {
                            name: a_name.clone(),
                            role_key: role_key.map(str::to_string),
                            params: param_infos,
                            ret,
                            canon_ret,
                            probabilistic,
                            is_alias: false,
                            alias_target: Some(target_fn.qualified_name.clone()),
                            span: member.span,
                        },
                        attrs: a_attrs,
                        body: Some(target_fn.body),
                        role_overrides: extract_roles_attr(a_attrs),
                    });
                } else {
                    let probabilistic = is_expr_probabilistic(&value.node, &visible_prob);
                    if let Expr::Unary { op: UnaryOp::Inv, expr: inner } = &value.node {
                        if let Some(target_path) = expr_fn_path(&inner.node) {
                            alias_inv_targets.push((a_name.clone(), target_path, member.span));
                        }
                    } else if let Some(target_path) = expr_fn_path(&value.node) {
                        if role_key.is_some() {
                            unresolved_role_aliases.push((a_name.clone(), target_path, member.span));
                        }
                    }
                    records.push(MethodRecord {
                        info: SchemeMethodInfo {
                            name: a_name.clone(),
                            role_key: role_key.map(str::to_string),
                            params: Vec::new(),
                            ret: None,
                            canon_ret: CanonType::Any,
                            probabilistic,
                            is_alias: true,
                            alias_target: None,
                            span: member.span,
                        },
                        attrs: a_attrs,
                        body: None,
                        role_overrides: extract_roles_attr(a_attrs),
                    });
                }
            }
            _ => {}
        }
    }

    // 2. Parse scheme-level attributes
    let mut is_aead = false;
    let mut declared_kinds = Vec::new();
    for k_str in kinds {
        if let Some((kind, aead)) = SchemeKind::parse_with_aead(k_str) {
            if aead {
                is_aead = true;
            }
            if !declared_kinds.contains(&kind) {
                declared_kinds.push(kind);
            }
        }
    }
    let mut legacy_bounds = Vec::new();
    for b_str in bounds {
        if let Some((kind, aead)) = SchemeKind::parse_with_aead(b_str) {
            if aead {
                is_aead = true;
            }
            if !legacy_bounds.contains(&kind) {
                legacy_bounds.push(kind);
            }
        }
    }

    // Strict contract enforcement ONLY when `is Kind` (`decl.kinds`) is present.
    // Legacy `: Bound` stays non-strict (warnings only) to preserve pre-Phase-11 fixtures.
    let strict_contract = !declared_kinds.is_empty();

    let one_way = has_attr(attrs, "one_way")
        || by_role
            .get("encrypt")
            .is_some_and(|&idx| has_attr(records[idx].attrs, "one_way"));
    let allow_missing_inverse =
        inherited_allow_missing_inverse || attrs_have_allow_tag(attrs, "scheme_missing_inverse");
    let no_auto_test = has_attr(attrs, "no_auto_test");
    let auto_test_trials = extract_auto_test_trials(attrs);
    let correctness_delta = extract_correctness_delta(attrs);

    // 3. Kind inference from method names (§4.2)
    let inferred_kind = infer_scheme_kind(&records, &by_role);

    let effective_kind = declared_kinds
        .first()
        .copied()
        .or_else(|| legacy_bounds.first().copied())
        .or(inferred_kind);

    let applicable_notions: Vec<String> = if !declared_kinds.is_empty() {
        let mut notions: Vec<String> = Vec::new();
        for &k in &declared_kinds {
            for &n in k.applicable_notions() {
                if !notions.iter().any(|existing| existing == n) {
                    notions.push(n.to_string());
                }
            }
        }
        notions
    } else {
        effective_kind
            .map(|k| k.applicable_notions().iter().map(|s| (*s).to_string()).collect())
            .unwrap_or_default()
    };

    let probabilistic_encrypt = by_role
        .get("encrypt")
        .or_else(|| by_role.get("encapsulate"))
        .is_some_and(|&idx| records[idx].info.probabilistic);

    // 4. Contract checks & role inference
    let mut contract_diags = Vec::new();
    let mut body_warnings = Vec::new();

    if strict_contract {
        check_declared_kind_presence(
            name,
            span,
            &declared_kinds,
            inferred_kind,
            &records,
            &by_role,
            &mut contract_diags,
        );
        for (a_name, target_path, a_span) in &unresolved_role_aliases {
            contract_diags.push(super::types::SchemeDiag {
                code: "E_SCHEME_INVALID_MEMBER".to_string(),
                is_error: true,
                message: format!(
                    "scheme '{name}': method alias `{a_name} = {target_path}` references an unresolved or non-function target"
                ),
                repair: format!("Point `{a_name}` to an in-scope function with the required `{a_name}` signature."),
                span: *a_span,
            });
        }
    } else {
        check_inferred_missing_partners(
            name,
            one_way,
            allow_missing_inverse,
            &records,
            &by_role,
            &mut contract_diags,
        );
    }

    // Run role inference & partner contract checks for EVERY declared kind (or effective kind).
    let kinds_to_check: Vec<SchemeKind> = if !declared_kinds.is_empty() {
        declared_kinds.clone()
    } else if let Some(ek) = effective_kind {
        vec![ek]
    } else {
        Vec::new()
    };
    let mut roles: Option<super::types::InferredRoles> = None;
    for kind in &kinds_to_check {
        let next = match kind {
            SchemeKind::SymEnc | SchemeKind::BlockCipher => check_symenc_contract(name, strict_contract, &records, &by_role, &mut contract_diags),
            SchemeKind::PKE => check_pke_contract(name, strict_contract, &records, &by_role, &mut contract_diags),
            SchemeKind::KEM => check_kem_contract(name, strict_contract, &records, &by_role, &mut contract_diags),
            SchemeKind::Sig => check_sig_contract(name, strict_contract, &records, &by_role, &mut contract_diags),
            SchemeKind::MAC => check_mac_contract(name, strict_contract, &records, &by_role, &mut contract_diags),
            SchemeKind::Codec => check_codec_contract(name, strict_contract, &records, &by_role, &mut contract_diags),
            SchemeKind::Hash => check_hash_contract(name, strict_contract, &records, &by_role, &mut contract_diags),
            SchemeKind::Commitment => check_commitment_contract(name, strict_contract, &records, &by_role, &mut contract_diags),
        };
        if let Some(nr) = next {
            match &mut roles {
                None => roles = Some(nr),
                Some(acc) => {
                    if acc.msg.is_none() { acc.msg = nr.msg; }
                    if acc.key.is_none() { acc.key = nr.key; }
                    if acc.pk.is_none() { acc.pk = nr.pk; }
                    if acc.sk.is_none() { acc.sk = nr.sk; }
                    if acc.sig.is_none() { acc.sig = nr.sig; }
                    if acc.tag.is_none() { acc.tag = nr.tag; }
                    if acc.ss.is_none() { acc.ss = nr.ss; }
                    if acc.nonce.is_none() { acc.nonce = nr.nonce; }
                    if acc.iv.is_none() { acc.iv = nr.iv; }
                    if acc.aad.is_none() { acc.aad = nr.aad; }
                    for c in nr.ct { if !acc.ct.contains(&c) { acc.ct.push(c); } }
                    for s in nr.shared { if !acc.shared.contains(&s) { acc.shared.push(s); } }
                }
            }
        }
    }

    // DEEP-SYN-12: validate `is AEAD` contracts (nonce/IV, AAD, and auth tag capacity).
    if is_aead && strict_contract {
        if let (Some(&ei), Some(&di)) = (by_role.get("encrypt"), by_role.get("decrypt")) {
            let (enc, dec) = (&records[ei], &records[di]);
            if !enc.info.is_alias && !dec.info.is_alias {
                if roles.as_ref().is_none_or(|r| r.nonce.is_none() && r.iv.is_none()) {
                    contract_diags.push(super::types::SchemeDiag {
                        code: "E_SCHEME_CONTRACT_MISSING_PARAM".to_string(),
                        is_error: true,
                        message: format!("scheme '{name}' declares `is AEAD` but lacks a nonce/IV parameter"),
                        repair: "Add a shared `nonce` or `iv` parameter to both `encrypt` and `decrypt`.".to_string(),
                        span: enc.info.span,
                    });
                }
                if roles.as_ref().is_none_or(|r| r.aad.is_none()) {
                    contract_diags.push(super::types::SchemeDiag {
                        code: "E_SCHEME_CONTRACT_MISSING_PARAM".to_string(),
                        is_error: true,
                        message: format!("scheme '{name}' declares `is AEAD` but lacks an associated-data (`aad`/`ad`) parameter"),
                        repair: "Add a shared `aad` (or `ad`) parameter to both `encrypt` and `decrypt`.".to_string(),
                        span: enc.info.span,
                    });
                }
                let msg_ty = roles
                    .as_ref()
                    .and_then(|r| r.msg.as_deref())
                    .and_then(|mn| enc.info.params.iter().find(|p| p.name == mn))
                    .map(|p| &p.canon_ty);
                let has_tag_room = matches!(enc.info.canon_ret, CanonType::Any | CanonType::Bytes | CanonType::Tuple(_))
                    || matches!(&enc.info.canon_ret, CanonType::Array(e, None) if e.is_byte_like());
                if !has_tag_room && msg_ty == Some(&enc.info.canon_ret) {
                    contract_diags.push(super::types::SchemeDiag {
                        code: "E_SCHEME_CONTRACT_TYPE_MISMATCH".to_string(),
                        is_error: true,
                        message: format!(
                            "scheme '{name}' declares `is AEAD` but `{}` returns `{}` matching plaintext width with no room for an authentication tag",
                            enc.info.name, enc.info.canon_ret
                        ),
                        repair: "Return `(ct, tag)` or variable-length `Bytes` including an authentication tag.".to_string(),
                        span: enc.info.span,
                    });
                }
            }
        }
    }

    // R3-INV-09: run static `derive_inverse` validation on scheme-member `decrypt = encrypt^-1` aliases.
    for (alias_name, target_path, a_span) in &alias_inv_targets {
        let fq_target = format!("{qualified_name}.{target_path}");
        let Some(fd) = derive_ctx
            .functions
            .get(&fq_target)
            .or_else(|| derive_ctx.functions.get(target_path))
        else {
            continue;
        };
        let target_rec = records.iter().find(|r| r.info.name == *target_path);
        let wrt_cands: Vec<String> = if let Some(msg) = roles.as_ref().and_then(|r| r.msg.as_ref()) {
            if fd.params.iter().any(|p| &p.name == msg) {
                vec![msg.clone()]
            } else {
                fd.params.iter().map(|p| p.name.clone()).collect()
            }
        } else {
            fd.params.iter().map(|p| p.name.clone()).collect()
        };
        let mut last_err = None;
        let mut any_ok_or_deferred = wrt_cands.is_empty();
        for wrt in &wrt_cands {
            let pty = target_rec
                .and_then(|r| r.info.params.iter().find(|p| &p.name == wrt))
                .map(|p| &p.canon_ty);
            let is_finite = pty.is_some_and(|t| match t {
                CanonType::Byte | CanonType::Bool => true,
                CanonType::Bits(Some(w)) | CanonType::Word(Some(w)) => *w <= 16,
                CanonType::ZMod(crate::type_canon::ModSpec::Const(q)) => *q <= 65_536,
                _ => false,
            });
            let is_legacy_int_mod = pty == Some(&CanonType::Int)
                && fd.body.last().is_some_and(|s| matches!(
                    &s.node,
                    Stmt::Return(Some(e)) | Stmt::Expr(e)
                        if matches!(&e.node, Expr::Binary { op: BinOp::Mod, lhs, .. }
                            if matches!(lhs.node, Expr::Binary { op: BinOp::Add | BinOp::Sub | BinOp::Xor, .. }))
                ));
            if is_finite || is_legacy_int_mod {
                any_ok_or_deferred = true;
                break;
            }
            match derive_inverse(fd, wrt, derive_ctx) {
                Ok(_) => {
                    any_ok_or_deferred = true;
                    break;
                }
                Err(err) => last_err = Some(err),
            }
        }
        if !any_ok_or_deferred {
            if let Some(err) = last_err {
                contract_diags.push(super::types::SchemeDiag {
                    code: "E_NOT_INVERTIBLE".to_string(),
                    is_error: true,
                    message: format!(
                        "scheme '{name}': alias `{alias_name} = {target_path}^-1` cannot be inverted by Tier C derivation: {}",
                        err.reason
                    ),
                    repair: err.hint.unwrap_or_else(|| {
                        format!("Rewrite `{target_path}` inside the reversible Tier C subset or implement `{alias_name}` explicitly.")
                    }),
                    span: *a_span,
                });
            }
        }
    }

    // 5. Body-level warnings (§4.3 — ALWAYS warnings, never errors)
    check_body_warnings(
        name,
        qualified_name,
        span,
        effective_kind,
        is_aead,
        &records,
        &by_role,
        roles.as_ref(),
        flow_analysis,
        &mut body_warnings,
    );

    let methods = records.into_iter().map(|r| r.info).collect();

    SchemeInfo {
        name: name.to_string(),
        qualified_name: qualified_name.to_string(),
        span,
        inferred_kind,
        declared_kinds,
        legacy_bounds,
        is_aead,
        strict_contract,
        effective_kind,
        applicable_notions,
        methods,
        roles,
        probabilistic_encrypt,
        one_way,
        allow_missing_inverse,
        no_auto_test,
        auto_test_trials,
        correctness_delta,
        contract_diags,
        body_warnings,
    }
}

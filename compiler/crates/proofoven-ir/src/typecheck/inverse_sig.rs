use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::type_canon::{CanonType, FnSig, ModSpec, TypeAliasTable};
use crate::types::TypedIr;

use super::inverse_resolve::StaticInverseAnalyzer;
use super::types_scope::check_types_in_scope;

pub(super) fn check_static_types(
    ir: &TypedIr,
    _all_decls: &[&Spanned<TopDecl>],
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    // R5-SYN-02: start with only top-level aliases; `check_types_in_scope` extends
    // a cloned child `TypeAliasTable` per nested `module`/`scheme`/`algebra`.
    let aliases = TypeAliasTable::new();
    let all_aliases = TypeAliasTable::from_items(&ir.ast.items);
    let base_sigs = analyze_static_inverses(ir, &all_aliases, diags);
    let base_env: BTreeMap<String, CanonType> = BTreeMap::new();
    check_types_in_scope(&ir.ast.items, &aliases, &base_sigs, &base_env, diags);
}

pub(super) fn inverse_sig_span_key(span: Span) -> String {
    format!("__invsig_span__{}:{}", span.start, span.end)
}

#[derive(Debug, Clone)]
pub(super) struct StaticFnInfo {
    pub(super) sig: FnSig,
    pub(super) one_way: bool,
    pub(super) inverse_attr: Option<(String, Span)>,
}

pub(super) fn canon_type_is_finite_tab_domain(ty: &CanonType) -> bool {
    match ty {
        CanonType::Byte | CanonType::Bool => true,
        CanonType::Bits(Some(w)) => *w >= 1 && *w <= 16,
        CanonType::ZMod(ModSpec::Const(n)) | CanonType::Field(ModSpec::Const(n)) => {
            *n > 0 && *n <= 65_536
        }
        _ => false,
    }
}

pub(super) fn derive_inverse_fn_sig(
    source: &FnSig,
    wrt_idx: usize,
    new_wrt_name: Option<String>,
) -> FnSig {
    let mut params = source.params.clone();
    if let Some((name, ty, _)) = params.get_mut(wrt_idx) {
        if let Some(new_name) = new_wrt_name {
            *name = new_name;
        }
        let old_ty = ty.clone();
        *ty = source.ret.clone();
        return FnSig {
            params,
            ret: old_ty,
        };
    }
    source.clone()
}

fn static_scheme_method_non_invertible_reason(
    info: &crate::schemes::SchemeInfo,
    kind: crate::schemes::SchemeKind,
    method: &crate::schemes::SchemeMethodInfo,
) -> Option<String> {
    use crate::schemes::SchemeKind;
    if info.one_way {
        return Some(format!(
            "scheme `{}` is marked @one_way and cannot be inverted",
            info.name
        ));
    }
    let role = method.role_key.as_deref();
    match kind {
        SchemeKind::PKE => {
            return Some(match role {
                Some("encrypt") => format!(
                    "public-key encryption: inverting `{}.encrypt` needs `sk`; call `{}.decrypt(sk, ct)`",
                    info.name, info.name
                ),
                Some("decrypt") => format!(
                    "public-key decryption: inverting `{}.decrypt` needs `sk`; use `{}.encrypt(pk, m)` with the public key",
                    info.name, info.name
                ),
                _ => format!(
                    "public-key scheme `{}` is not invertible without its secret key",
                    info.name
                ),
            });
        }
        SchemeKind::KEM => {
            return Some(format!(
                "key encapsulation: `{}.{}` is randomized / needs the decapsulation key; call `{}.decapsulate(sk, ct)`",
                info.name, method.name, info.name
            ));
        }
        SchemeKind::Sig => {
            return Some(format!(
                "signature scheme: `{}.{}` is one-way; verify with `{}.verify(pk, m, sig)`",
                info.name, method.name, info.name
            ));
        }
        SchemeKind::MAC => {
            return Some(format!(
                "message authentication code: `{}.{}` is one-way; verify with `{}.verify(k, m, tag)`",
                info.name, method.name, info.name
            ));
        }
        SchemeKind::Hash => {
            return Some(format!(
                "hash function: `{}.{}` is one-way and cannot be inverted",
                info.name, method.name
            ));
        }
        SchemeKind::SymEnc | SchemeKind::BlockCipher
            if info.probabilistic_encrypt
                && matches!(role, Some("encrypt") | Some("decrypt")) =>
        {
            return Some(format!(
                "probabilistic encryption: `{}.encrypt` is randomized and not a deterministic function; decrypt with `{}.decrypt(k, ct)`",
                info.name, info.name
            ));
        }
        _ => {}
    }
    match role {
        Some("encrypt") | Some("decrypt") | Some("encode") | Some("decode") => None,
        _ => Some(format!(
            "scheme `{}` method `{}` is not an invertible cipher/codec transformation",
            info.name, method.name
        )),
    }
}

pub(super) fn static_scheme_method_inverse_sig(
    info: &crate::schemes::SchemeInfo,
    method: &crate::schemes::SchemeMethodInfo,
    wrt_override: Option<&str>,
) -> Result<FnSig, (&'static str, String)> {
    use crate::schemes::SchemeKind;
    let Some(kind) = info.effective_kind else {
        return Err((
            "E_INVERSE_NOT_FOUND",
            format!(
                "scheme `{}` has no known kind; cannot resolve inverse of `{}`",
                info.name, method.name
            ),
        ));
    };
    if let Some(reason) = static_scheme_method_non_invertible_reason(info, kind, method) {
        return Err(("E_NOT_INVERTIBLE", reason));
    }
    if !matches!(
        kind,
        SchemeKind::SymEnc | SchemeKind::BlockCipher | SchemeKind::Codec
    ) {
        return Err((
            "E_NOT_INVERTIBLE",
            format!("scheme `{}` ({}) is not invertible", info.name, kind),
        ));
    }
    let role = method.role_key.as_deref();
    let partner_role = match role {
        Some("encrypt") => Some("decrypt"),
        Some("decrypt") => Some("encrypt"),
        Some("encode") => Some("decode"),
        Some("decode") => Some("encode"),
        _ => None,
    };
    let partner = partner_role.and_then(|pr| {
        info.methods
            .iter()
            .find(|m| m.role_key.as_deref() == Some(pr))
    });
    let sig_from_method = |m: &crate::schemes::SchemeMethodInfo| FnSig {
        params: m
            .params
            .iter()
            .map(|p| (p.name.clone(), p.canon_ty.clone(), p.has_default))
            .collect(),
        ret: m.canon_ret.clone(),
    };
    if method.is_alias {
        if let Some(p) = partner.filter(|p| !p.is_alias) {
            return Ok(sig_from_method(p));
        }
        return Err((
            "E_NOT_INVERTIBLE",
            format!(
                "scheme `{}` alias `{}` has no concrete inverse method to resolve",
                info.name, method.name
            ),
        ));
    }
    let source = sig_from_method(method);
    let roles = info.roles.as_ref();
    let role_wrt_name: Option<String> = match role {
        Some("encrypt") | Some("encode") => roles.and_then(|r| r.msg.clone()),
        Some("decrypt") | Some("decode") => roles.and_then(|r| r.ct.first().cloned()),
        _ => None,
    };
    let wrt_idx = wrt_override
        .and_then(|n| source.params.iter().position(|(p, _, _)| p == n))
        .or_else(|| {
            role_wrt_name
                .as_deref()
                .and_then(|n| source.params.iter().position(|(p, _, _)| p == n))
        })
        .or_else(|| {
            if source.params.is_empty() {
                None
            } else {
                Some(source.params.len() - 1)
            }
        });
    let Some(wrt_idx) = wrt_idx else {
        return Err((
            "E_NOT_INVERTIBLE",
            format!(
                "scheme `{}` method `{}` has no parameter to invert",
                info.name, method.name
            ),
        ));
    };
    let wrt_name = source.params[wrt_idx].0.clone();
    let new_wrt_name = match role {
        Some("encrypt") | Some("encode") => roles.and_then(|r| r.ct.first().cloned()),
        Some("decrypt") | Some("decode") => roles.and_then(|r| r.msg.clone()),
        _ => None,
    };
    if partner.is_none() {
        let wrt_ty = &source.params[wrt_idx].1;
        if !canon_type_is_finite_tab_domain(wrt_ty) {
            return Err((
                "E_NOT_INVERTIBLE",
                format!(
                    "scheme `{}` has no inverse method for `{}`, and parameter `{}` has type `{}` which is not a small finite domain for tabulation",
                    info.name, method.name, wrt_name, wrt_ty
                ),
            ));
        }
    }
    Ok(derive_inverse_fn_sig(&source, wrt_idx, new_wrt_name))
}


pub(super) fn static_field_base_path(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Ident(name) => Some(name.clone()),
        Expr::Field { base, field } => {
            let prefix = static_field_base_path(&base.node)?;
            Some(format!("{prefix}.{field}"))
        }
        _ => None,
    }
}

fn collect_static_fn_infos(
    items: &[Spanned<TopDecl>],
    prefix: &mut Vec<String>,
    aliases: &TypeAliasTable,
    out: &mut BTreeMap<String, StaticFnInfo>,
) {
    for item in items {
        match &item.node {
            TopDecl::Module { name, body, .. } | TopDecl::Scheme { name, body, .. } => {
                prefix.push(name.clone());
                collect_static_fn_infos(body, prefix, aliases, out);
                prefix.pop();
            }
            TopDecl::Fn {
                attrs,
                name,
                params,
                ret,
                ..
            } => {
                let display = if prefix.is_empty() {
                    name.clone()
                } else {
                    format!("{}.{name}", prefix.join("."))
                };
                let sig = FnSig::from_ast(params, ret.as_ref(), aliases);
                let one_way = attrs.iter().any(|a| a.name == "one_way");
                let inverse_attr = attrs.iter().find(|a| a.name == "inverse").and_then(|a| {
                    a.args.first().and_then(|arg| match &arg.value.node {
                        Expr::Ident(t) => Some((t.clone(), a.span)),
                        _ => None,
                    })
                });
                out.insert(
                    display,
                    StaticFnInfo {
                        sig,
                        one_way,
                        inverse_attr,
                    },
                );
            }
            _ => {}
        }
    }
}

fn collect_static_sbox_sigs(
    items: &[Spanned<TopDecl>],
    prefix: &mut Vec<String>,
    aliases: &TypeAliasTable,
    out: &mut BTreeMap<String, FnSig>,
) {
    for item in items {
        match &item.node {
            TopDecl::Module { name, body, .. } | TopDecl::Scheme { name, body, .. } => {
                prefix.push(name.clone());
                collect_static_sbox_sigs(body, prefix, aliases, out);
                prefix.pop();
            }
            TopDecl::SBox { name, param, ret, .. } => {
                let display = if prefix.is_empty() {
                    name.clone()
                } else {
                    format!("{}.{name}", prefix.join("."))
                };
                let sig = FnSig::from_ast(
                    std::slice::from_ref(param),
                    ret.as_ref(),
                    aliases,
                );
                out.insert(display, sig);
            }
            _ => {}
        }
    }
}

pub(super) fn static_resolve_sbox_sig(
    sbox_sigs: &BTreeMap<String, FnSig>,
    display: &str,
) -> Result<FnSig, (&'static str, String)> {
    let Some(sig) = sbox_sigs.get(display) else {
        return Err((
            "E_INVERSE_NOT_FOUND",
            format!("unknown inverse target `{display}`"),
        ));
    };
    if sig.params.is_empty() {
        return Err((
            "E_NOT_INVERTIBLE",
            format!("sbox `{display}` has no parameter to invert"),
        ));
    }
    let (wrt_name, wrt_ty, _) = &sig.params[0];
    if !canon_type_is_finite_tab_domain(wrt_ty) {
        return Err((
            "E_NOT_INVERTIBLE",
            format!(
                "cannot invert sbox `{display}` by tabulation: parameter `{wrt_name}` has type `{wrt_ty}` which is not a small finite domain"
            ),
        ));
    }
    Ok(derive_inverse_fn_sig(sig, 0, None))
}

fn analyze_static_inverses(
    ir: &TypedIr,
    aliases: &TypeAliasTable,
    diags: &mut Vec<DiagnosticEnvelope>,
) -> BTreeMap<String, FnSig> {
    let mut fn_infos = BTreeMap::new();
    let mut prefix = Vec::new();
    collect_static_fn_infos(&ir.ast.items, &mut prefix, aliases, &mut fn_infos);
    let mut inverse_pairs = BTreeMap::new();
    for (display, info) in &fn_infos {
        if let Some((target, attr_span)) = &info.inverse_attr {
            let parent = display.rsplit_once('.').map(|(p, _)| p);
            let candidate = parent
                .map(|p| format!("{p}.{target}"))
                .filter(|c| fn_infos.contains_key(c));
            let resolved = candidate
                .or_else(|| fn_infos.contains_key(target).then(|| target.clone()));
            match resolved {
                Some(partner) => {
                    inverse_pairs.insert(display.clone(), partner.clone());
                    inverse_pairs.insert(partner, display.clone());
                }
                None => {
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_INVERSE_NOT_FOUND",
                            OvenVerdict::Raw,
                            *attr_span,
                            format!(
                                "@inverse({target}) on `{display}` references an unknown function `{target}`"
                            ),
                        )
                        .with_cause(BurnCause::SyntaxOrTypeError)
                        .with_repair(
                            "Ensure the `@inverse(...)` argument names a function declared in scope.",
                        ),
                    );
                }
            }
        }
    }
    let mut sbox_sigs = BTreeMap::new();
    collect_static_sbox_sigs(&ir.ast.items, &mut prefix, aliases, &mut sbox_sigs);
    let derive_ctx = crate::invert::context_from_source_file(&ir.ast);
    let mut analyzer = StaticInverseAnalyzer {
        ir,
        derive_ctx,
        fn_infos,
        sbox_sigs,
        inverse_pairs,
        diags,
        span_sigs: BTreeMap::new(),
        prefix: Vec::new(),
        current_scheme: None,
        locals: BTreeSet::new(),
        last_offending_span: None,
    };
    analyzer.walk_top_decls(&ir.ast.items);
    analyzer.span_sigs
}


//! AST collection of top-level declarations, algebra metadata, and scheme
//! method signatures into `UserIndex`.

use std::collections::{BTreeMap, BTreeSet};

use proofoven_ir::assumptions::{is_multiplicative_zp_star_name, is_symmetric_pairing_name};
use proofoven_syntax::{Attr, Expr, Spanned, TopDecl, TypeExpr};

use crate::estimator::{normalize_ident_key, parse_assumption_parts};
use crate::keyspace::{is_key_param_name, type_arg_numeric, NumericEnv};

use super::callgraph::collect_refs_stmts;
use super::index::{add_declared_name, add_entity_full, SchemeEntity, UserIndex};
use super::numeric_env::{eval_finite_numeric, join_qual, split_top_level_eq};

pub(super) fn extract_zp_star_bits(args: &[String], env: &NumericEnv) -> Option<f64> {
    for (i, raw) in args.iter().enumerate() {
        if let Some((k, v)) = split_top_level_eq(raw) {
            let kn = normalize_ident_key(k);
            if matches!(kn.as_str(), "p" | "bits" | "pbits" | "modulusbits" | "orderbits")
                && let Some(bits) = eval_finite_numeric(v, env)
            {
                return Some(bits);
            }
        } else if i == 0
            && let Some(bits) = eval_finite_numeric(raw, env)
        {
            return Some(bits);
        }
    }
    None
}

fn record_algebra_metadata(
    idx: &mut UserIndex,
    prefix: &str,
    name: &str,
    bounds: &[String],
    alias: Option<&TypeExpr>,
    env: &NumericEnv,
) {
    let qual = join_qual(prefix, name);
    for bound in bounds {
        let (base, args) = parse_assumption_parts(bound);
        if is_multiplicative_zp_star_name(&base) {
            idx.algebra_is_mult_group.insert(name.to_string());
            if !prefix.is_empty() {
                idx.algebra_is_mult_group.insert(qual.clone());
            }
            if let Some(bits) = extract_zp_star_bits(&args, env) {
                idx.algebra_zp_star_bits.insert(name.to_string(), bits);
                if !prefix.is_empty() {
                    idx.algebra_zp_star_bits.insert(qual.clone(), bits);
                }
            }
        }
        if is_symmetric_pairing_name(&base) {
            idx.algebra_is_sym_pairing.insert(name.to_string());
            if !prefix.is_empty() {
                idx.algebra_is_sym_pairing.insert(qual.clone());
            }
        }
    }
    if let Some(TypeExpr::Named { path, args }) = alias {
        let joined = path.join(".");
        if is_multiplicative_zp_star_name(&joined) {
            idx.algebra_is_mult_group.insert(name.to_string());
            if !prefix.is_empty() {
                idx.algebra_is_mult_group.insert(qual.clone());
            }
            for (i, arg) in args.iter().enumerate() {
                let matched = match arg {
                    proofoven_syntax::TypeArg::Named { name: k, value } => {
                        let kn = normalize_ident_key(k);
                        if matches!(
                            kn.as_str(),
                            "p" | "bits" | "pbits" | "modulusbits" | "orderbits"
                        ) {
                            type_arg_numeric(value, env)
                        } else {
                            None
                        }
                    }
                    other if i == 0 => type_arg_numeric(other, env),
                    _ => None,
                };
                if let Some(bits) = matched
                    && bits.is_finite()
                {
                    idx.algebra_zp_star_bits.insert(name.to_string(), bits);
                    if !prefix.is_empty() {
                        idx.algebra_zp_star_bits.insert(qual.clone(), bits);
                    }
                    break;
                }
            }
        }
        if is_symmetric_pairing_name(&joined) {
            idx.algebra_is_sym_pairing.insert(name.to_string());
            if !prefix.is_empty() {
                idx.algebra_is_sym_pairing.insert(qual);
            }
        }
    }
}

pub(super) fn collect_top(
    items: &[Spanned<TopDecl>],
    prefix: &str,
    env: &NumericEnv,
    idx: &mut UserIndex,
    scoped_aliases: &mut BTreeMap<String, Vec<(String, TypeExpr)>>,
) {
    for item in items {
        match &item.node {
            TopDecl::Module { name, params, body, .. } => {
                add_declared_name(idx, prefix, name);
                for p in params {
                    idx.declared.insert(p.name.clone());
                }
                let qual = join_qual(prefix, name);
                collect_top(body, &qual, env, idx, scoped_aliases);
            }
            TopDecl::Scheme {
                name,
                params,
                kinds,
                body,
                ..
            } => {
                add_declared_name(idx, prefix, name);
                for p in params {
                    idx.declared.insert(p.name.clone());
                }
                let qual = join_qual(prefix, name);
                let mut scheme = SchemeEntity {
                    scheme_kinds: kinds.clone(),
                    ..SchemeEntity::default()
                };
                collect_scheme_methods(body, &mut scheme);
                idx.schemes.insert(name.clone(), scheme.clone());
                if !prefix.is_empty() {
                    idx.schemes.insert(format!("{prefix}.{name}"), scheme.clone());
                }
                if qual != *name {
                    idx.schemes.insert(qual.clone(), scheme);
                }
                collect_top(body, &qual, env, idx, scoped_aliases);
            }
            TopDecl::Impl { body, .. } => collect_top(body, prefix, env, idx, scoped_aliases),
            TopDecl::Algebra {
                name,
                params,
                bounds,
                alias,
                body,
                ..
            } => {
                add_declared_name(idx, prefix, name);
                idx.algebras.insert(name.clone());
                if !prefix.is_empty() {
                    idx.algebras.insert(format!("{prefix}.{name}"));
                }
                record_algebra_metadata(idx, prefix, name, bounds, alias.as_ref(), env);
                for p in params {
                    idx.declared.insert(p.name.clone());
                }
                collect_top(body, prefix, env, idx, scoped_aliases);
            }
            TopDecl::Stub { name, params, .. }
            | TopDecl::Oracle { name, params, .. } => {
                add_declared_name(idx, prefix, name);
                for p in params {
                    idx.declared.insert(p.name.clone());
                }
            }
            TopDecl::Fn {
                name,
                params,
                ret,
                body,
                ..
            } => {
                add_declared_name(idx, prefix, name);
                let mut refs = BTreeSet::new();
                collect_refs_stmts(body, &mut refs);
                let key_param_types: Vec<TypeExpr> = params
                    .iter()
                    .filter(|p| is_key_param_name(&p.name))
                    .filter_map(|p| p.ty.clone())
                    .collect();
                add_entity_full(
                    idx,
                    prefix,
                    name,
                    refs,
                    ret.clone(),
                    key_param_types,
                    Some((params.clone(), body.clone())),
                );
            }
            TopDecl::Assumption { name, params, .. } => {
                let base = name.split('(').next().unwrap_or(name).trim();
                add_declared_name(idx, prefix, base);
                idx.assumption_decls.insert(base.to_string());
                idx.assumption_decls.insert(normalize_ident_key(base));
                if !prefix.is_empty() {
                    idx.assumption_decls.insert(format!("{prefix}.{base}"));
                }
                for p in params {
                    idx.declared.insert(p.name.clone());
                }
            }
            TopDecl::Game { name, body, .. } => {
                add_declared_name(idx, prefix, name);
                idx.games.insert(name.clone(), body.clone());
                if !prefix.is_empty() {
                    idx.games.insert(format!("{prefix}.{name}"), body.clone());
                    if let Some((_, tail)) = prefix.rsplit_once('.') {
                        idx.games.insert(format!("{tail}.{name}"), body.clone());
                    }
                }
            }
            TopDecl::Theorem { params, .. } | TopDecl::Lemma { params, .. } => {
                for p in params {
                    idx.declared.insert(p.name.clone());
                }
            }
            TopDecl::Import(imports) => {
                for imp in imports {
                    if let Some(alias) = &imp.alias {
                        idx.declared.insert(alias.clone());
                    }
                    if let Some(last) = imp.path.last()
                        && last != "*"
                    {
                        idx.declared.insert(last.clone());
                    }
                    for g in &imp.group {
                        if g != "*" {
                            idx.declared.insert(g.clone());
                        }
                    }
                }
            }
            TopDecl::Const { name, .. } => {
                add_declared_name(idx, prefix, name);
            }
            TopDecl::TypeAlias { name, target, .. } => {
                add_declared_name(idx, prefix, name);
                if let Some(t) = target {
                    scoped_aliases
                        .entry(prefix.to_string())
                        .or_default()
                        .push((name.clone(), t.clone()));
                    if !prefix.is_empty() {
                        scoped_aliases
                            .entry(prefix.to_string())
                            .or_default()
                            .push((format!("{prefix}.{name}"), t.clone()));
                    }
                }
            }
            TopDecl::SecParam { name, .. }
            | TopDecl::Struct { name, .. }
            | TopDecl::Enum { name, .. }
            | TopDecl::SBox { name, .. }
            | TopDecl::ZkTx { name, .. }
            | TopDecl::Functionality { name, .. }
            | TopDecl::Protocol { name, .. }
            | TopDecl::Reduction { name, .. }
            | TopDecl::Simulator { name, .. } => {
                add_declared_name(idx, prefix, name);
            }
            _ => {}
        }
    }
}

fn is_symmetric_keyed_scheme_kind(kinds: &[String]) -> bool {
    kinds.iter().any(|k| {
        matches!(
            normalize_ident_key(k).as_str(),
            "symenc" | "blockcipher" | "streamcipher" | "aead" | "mac" | "prf" | "prp" | "kdf"
        )
    })
}

fn is_keyed_scheme_kind(kinds: &[String]) -> bool {
    is_symmetric_keyed_scheme_kind(kinds)
        || kinds
            .iter()
            .any(|k| matches!(normalize_ident_key(k).as_str(), "sig" | "signature" | "pke" | "kem"))
}

fn is_hash_scheme_kind(kinds: &[String]) -> bool {
    kinds
        .iter()
        .any(|k| matches!(normalize_ident_key(k).as_str(), "hash" | "crhf" | "xof"))
}

pub(super) fn is_mac_or_aead_scheme_kind(kinds: &[String]) -> bool {
    kinds
        .iter()
        .any(|k| matches!(normalize_ident_key(k).as_str(), "mac" | "aead"))
}

fn is_sig_scheme_kind(kinds: &[String]) -> bool {
    kinds
        .iter()
        .any(|k| matches!(normalize_ident_key(k).as_str(), "sig" | "signature"))
}

fn is_tag_param_name(name: &str) -> bool {
    matches!(
        normalize_ident_key(name).as_str(),
        "tag" | "mac" | "authtag" | "mactag" | "t"
    )
}

fn roles_key_param_names(attrs: &[Attr]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for attr in attrs {
        if !attr.name.eq_ignore_ascii_case("roles") {
            continue;
        }
        for arg in &attr.args {
            if arg.name.as_deref().is_some_and(is_key_param_name)
                && let Expr::Ident(id) = &arg.value.node
            {
                out.insert(id.clone());
            }
        }
    }
    out
}

fn collect_scheme_methods(body: &[Spanned<TopDecl>], scheme: &mut SchemeEntity) {
    let sym_keyed = is_symmetric_keyed_scheme_kind(&scheme.scheme_kinds);
    let any_keyed = is_keyed_scheme_kind(&scheme.scheme_kinds);
    let is_hash = is_hash_scheme_kind(&scheme.scheme_kinds);
    let is_mac_aead = is_mac_or_aead_scheme_kind(&scheme.scheme_kinds);
    let is_sig = is_sig_scheme_kind(&scheme.scheme_kinds);
    for item in body {
        match &item.node {
            TopDecl::Fn {
                attrs,
                name,
                params,
                ret,
                body: mb,
                ..
            } => {
                let mut refs = BTreeSet::new();
                collect_refs_stmts(mb, &mut refs);
                scheme.direct_refs.extend(refs);
                scheme.methods.push((params.clone(), mb.clone()));

                let role_keys = roles_key_param_names(attrs);
                let mut found_key_param = false;
                for p in params {
                    if (is_key_param_name(&p.name) || role_keys.contains(&p.name))
                        && let Some(ty) = &p.ty
                    {
                        scheme.key_param_types.push(ty.clone());
                        found_key_param = true;
                    }
                }
                let mnorm = normalize_ident_key(name);
                if !found_key_param
                    && let Some(p0) = params.first()
                    && let Some(ty) = &p0.ty
                {
                    let sym_method = matches!(
                        mnorm.as_str(),
                        "encrypt" | "decrypt" | "seal" | "open" | "tag" | "mac"
                    );
                    let asym_sk_method = matches!(mnorm.as_str(), "decrypt" | "sign" | "decaps" | "open");
                    if (sym_keyed && sym_method) || (any_keyed && asym_sk_method) {
                        scheme.key_param_types.push(ty.clone());
                    }
                }
                if matches!(mnorm.as_str(), "keygen" | "gen") {
                    scheme.keygen_methods.push((params.clone(), mb.clone()));
                    if let Some(rt) = ret {
                        scheme.key_ret_types.push(rt.clone());
                    }
                }
                if (is_hash || matches!(mnorm.as_str(), "hash" | "digest" | "h"))
                    && let Some(rt) = ret
                {
                    scheme.hash_out_types.push(rt.clone());
                }
                // Opus:RT-7-1 / DS:EXT-GW5-107: MAC/AEAD tag width extraction.
                if matches!(mnorm.as_str(), "mac" | "tag") {
                    scheme.tag_methods.push((params.clone(), mb.clone()));
                    if let Some(rt) = ret {
                        scheme.tag_out_types.push(rt.clone());
                    }
                } else if is_mac_aead
                    && matches!(mnorm.as_str(), "seal" | "encrypt")
                    && let Some(TypeExpr::Tuple(ts)) = ret
                    && ts.len() == 2
                {
                    scheme.tag_out_types.push(ts[1].clone());
                }
                if !is_sig && matches!(mnorm.as_str(), "verify" | "vrfy" | "open") {
                    let mut found_named_tag = false;
                    for p in params {
                        if is_tag_param_name(&p.name)
                            && let Some(ty) = &p.ty
                        {
                            scheme.verify_tag_param_types.push(ty.clone());
                            found_named_tag = true;
                        }
                    }
                    if !found_named_tag
                        && is_mac_aead
                        && params.len() >= 3
                        && let Some(ty) = &params[2].ty
                    {
                        scheme.verify_tag_param_types.push(ty.clone());
                    }
                }
            }
            TopDecl::Impl { body, .. } => collect_scheme_methods(body, scheme),
            _ => {}
        }
    }
}

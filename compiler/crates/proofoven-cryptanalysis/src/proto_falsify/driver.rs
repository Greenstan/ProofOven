use crate::witness::AttackWitness;
use proofoven_ir::{DiagnosticEnvelope, ProtoItem, TypedIr};
use proofoven_ir::schemes::{SchemeInfo, SchemeKind, canonical_method_role};
use proofoven_ir::type_canon::{CanonType, TypeAliasTable, canonicalize_type};
use proofoven_syntax::{Param, Span, Spanned, TopDecl, TypeExpr};
use std::collections::{BTreeMap, BTreeSet};

use super::ast_helpers::{collect_local_unverified_verify_fns, collect_threshold_receivers};
use super::eval_dispatch::analyze_cipher_functions_via_eval;
use super::frozen_heart::{detect_frozen_heart_in_proto, detect_frozen_heart_in_stmts};
use super::key_reuse_match::probe_key_reuse_eval;
use super::nonce_algebra::{build_scheme_info_map, detect_nonce_reuse_in_fn};
use super::nonce_proto::{detect_nonce_reuse_in_proto, detect_nonce_reuse_in_scenario};
use super::nonce_slots::build_key_param_slots;
use super::replay::detect_replay;
use super::scheme_games::probe_scheme_security_games_eval;
use super::zkp_vfy::detect_missing_zkp_vfy;

/// Output of protocol, ZKP, nonce, and weak-primitive falsification over `TypedIr`.
#[derive(Debug, Default)]
pub struct ProtoFalsifyResult {
    pub witnesses: Vec<AttackWitness>,
    pub extra_diagnostics: Vec<DiagnosticEnvelope>,
}

/// Candidate `.oven` function to probe through `proofoven-eval`.
pub(super) struct CandidateFn<'a> {
    /// Bare method name used in diagnostics / claim-scope matching.
    pub(super) name: &'a str,
    /// Canonical qualified display name (`<Mod>.<Scheme>.<member>`) used for eval dispatch.
    pub(super) dispatch_name: String,
    pub(super) params: &'a [Param],
    pub(super) ret: Option<&'a TypeExpr>,
    pub(super) span: Span,
    pub(super) param_canons: Vec<CanonType>,
    pub(super) ret_canon: Option<CanonType>,
    pub(super) scheme: Option<SchemeCandidate>,
}

#[derive(Clone, Debug)]
pub(super) struct SchemeCandidate {
    pub(super) qualified_name: String,
    pub(super) kind: Option<SchemeKind>,
    pub(super) method_roles: BTreeMap<String, String>,
    pub(super) keygen_dispatch: Option<String>,
    pub(super) keygen_ret: Option<CanonType>,
    pub(super) roles_key: Option<String>,
    pub(super) roles_msg: Option<String>,
}

impl CandidateFn<'_> {
    pub(super) fn method_role(&self) -> Option<&str> {
        let sc = self.scheme.as_ref()?;
        sc.method_roles.get(self.name).map(String::as_str)
    }

    pub(super) fn scheme_note(&self) -> String {
        match &self.scheme {
            Some(sc) => {
                let kind = sc
                    .kind
                    .map(|k| format!(", kind {k:?}"))
                    .unwrap_or_default();
                format!(" (scheme `{}`{kind})", sc.qualified_name)
            }
            None => String::new(),
        }
    }
}

fn scheme_kind_from_ast(kinds: &[String], bounds: &[String]) -> Option<SchemeKind> {
    for raw in kinds.iter().chain(bounds.iter()) {
        let head = raw
            .split(['(', '[', '<'])
            .next()
            .unwrap_or(raw)
            .trim();
        let leaf = head.rsplit('.').next().unwrap_or(head).trim();
        let kind = match leaf.to_ascii_lowercase().as_str() {
            "symenc" | "ske" => Some(SchemeKind::SymEnc),
            "pke" => Some(SchemeKind::PKE),
            "kem" => Some(SchemeKind::KEM),
            "sig" | "signature" => Some(SchemeKind::Sig),
            "mac" => Some(SchemeKind::MAC),
            "hash" => Some(SchemeKind::Hash),
            "codec" => Some(SchemeKind::Codec),
            "blockcipher" | "prp" => Some(SchemeKind::BlockCipher),
            _ => None,
        };
        if kind.is_some() {
            return kind;
        }
    }
    None
}

fn collect_all_type_aliases(items: &[Spanned<TopDecl>], aliases: &mut TypeAliasTable) {
    for item in items {
        match &item.node {
            TopDecl::TypeAlias { name, target: Some(ty), .. } => {
                aliases.insert(name.clone(), ty.clone());
            }
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => collect_all_type_aliases(body, aliases),
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_candidate_fns<'a>(
    items: &'a [Spanned<TopDecl>],
    module_path: &[String],
    scheme: Option<&SchemeCandidate>,
    scheme_infos: &BTreeMap<String, &SchemeInfo>,
    aliases: &TypeAliasTable,
    out: &mut Vec<CandidateFn<'a>>,
    seen: &mut BTreeSet<String>,
) {
    for item in items {
        match &item.node {
            TopDecl::Module { name, body, .. } => {
                let mut mp = module_path.to_vec();
                mp.push(name.clone());
                collect_candidate_fns(body, &mp, scheme, scheme_infos, aliases, out, seen);
            }
            TopDecl::Scheme {
                name, kinds, bounds, body, ..
            } => {
                let qualified_name = if module_path.is_empty() {
                    name.clone()
                } else {
                    format!("{}.{name}", module_path.join("."))
                };
                let info = scheme_infos.get(&qualified_name).copied();
                let kind = info
                    .and_then(|i| i.effective_kind.or_else(|| i.declared_kinds.first().copied()))
                    .or_else(|| scheme_kind_from_ast(kinds, bounds));
                let mut method_roles = BTreeMap::new();
                if let Some(info) = info {
                    for m in &info.methods {
                        if let Some(role) = &m.role_key {
                            method_roles.insert(m.name.clone(), role.clone());
                        }
                    }
                }
                for member in body {
                    if let TopDecl::Fn { name: mname, .. } = &member.node {
                        if let Some(role) = canonical_method_role(mname) {
                            method_roles
                                .entry(mname.clone())
                                .or_insert_with(|| role.to_string());
                        }
                    }
                }
                let keygen_method = info.and_then(|i| {
                    i.methods
                        .iter()
                        .find(|m| {
                            m.role_key.as_deref() == Some("keygen")
                                || matches!(m.name.as_str(), "keygen" | "gen")
                        })
                        .map(|m| (m.name.clone(), m.canon_ret.clone()))
                });
                let keygen_dispatch = keygen_method
                    .as_ref()
                    .map(|(name, _)| format!("{qualified_name}.{name}"));
                let keygen_ret = keygen_method.map(|(_, ret)| ret);
                let sc = SchemeCandidate {
                    qualified_name: qualified_name.clone(),
                    kind,
                    method_roles,
                    keygen_dispatch,
                    keygen_ret,
                    roles_key: info.and_then(|i| i.roles.as_ref()).and_then(|r| r.key.clone()),
                    roles_msg: info.and_then(|i| i.roles.as_ref()).and_then(|r| r.msg.clone()),
                };
                collect_candidate_fns(
                    body,
                    module_path,
                    Some(&sc),
                    scheme_infos,
                    aliases,
                    out,
                    seen,
                );
            }
            TopDecl::Fn {
                name, params, ret, ..
            } => {
                let dispatch_name = if let Some(sc) = scheme {
                    format!("{}.{}", sc.qualified_name, name)
                } else if module_path.is_empty() {
                    name.clone()
                } else {
                    format!("{}.{}", module_path.join("."), name)
                };
                if !seen.insert(dispatch_name.clone()) {
                    continue;
                }
                let param_canons: Vec<CanonType> = params
                    .iter()
                    .map(|p| {
                        p.ty.as_ref()
                            .map(|t| canonicalize_type(t, aliases))
                            .unwrap_or(CanonType::Any)
                    })
                    .collect();
                let ret_canon = ret.as_ref().map(|t| canonicalize_type(t, aliases));
                out.push(CandidateFn {
                    name: name.as_str(),
                    dispatch_name,
                    params: params.as_slice(),
                    ret: ret.as_ref(),
                    span: item.span,
                    param_canons,
                    ret_canon,
                    scheme: scheme.cloned(),
                });
            }
            _ => {}
        }
    }
}

/// Run all L1 protocol, ZKP, Fiat-Shamir, nonce-reuse, and evaluator-backed cipher detectors.
pub fn falsify_protocols(ir: &TypedIr) -> ProtoFalsifyResult {
    falsify_protocols_with_options(ir, crate::AttackOptions::default())
}

/// Run all L1 detectors with an explicit attack-probe seed policy.
pub fn falsify_protocols_with_options(
    ir: &TypedIr,
    attack_opts: crate::AttackOptions,
) -> ProtoFalsifyResult {
    let mut out = ProtoFalsifyResult::default();
    let attack_seed = attack_opts.seed;
    let proto_map: BTreeMap<&str, &ProtoItem> = ir
        .proto_items
        .iter()
        .map(|p| (p.name.as_str(), p))
        .collect();

    let root_decls: Vec<&Spanned<TopDecl>> = ir.ast.items.iter().collect();
    let local_unverified_verify_fns = collect_local_unverified_verify_fns(&root_decls);
    let mut decls: Vec<(Vec<String>, &Spanned<TopDecl>)> = Vec::new();
    collect_top_decls_with_prefix(&ir.ast.items, &[], &mut decls);
    let mut fn_candidates: Vec<CandidateFn<'_>> = Vec::new();
    let mut seen_fns: BTreeSet<String> = BTreeSet::new();
    let scheme_infos: BTreeMap<String, &SchemeInfo> = ir
        .schemes
        .iter()
        .map(|s| (s.qualified_name.clone(), s))
        .collect();
    let mut aliases = TypeAliasTable::new();
    collect_all_type_aliases(&ir.ast.items, &mut aliases);
    collect_candidate_fns(
        &ir.ast.items,
        &[],
        None,
        &scheme_infos,
        &aliases,
        &mut fn_candidates,
        &mut seen_fns,
    );

    let scheme_role_map = build_scheme_info_map(ir);
    let key_param_slots = build_key_param_slots(&fn_candidates);

    for (prefix, decl) in decls {
        match &decl.node {
            TopDecl::Protocol { name, params, requires, body, .. } => {
                let proto_item = proto_map.get(name.as_str()).copied();
                let threshold_receivers = collect_threshold_receivers(params, body);
                let mut scoped_local_fns =
                    scope_local_fns(&local_unverified_verify_fns, &prefix).into_owned();
                for p in params {
                    if matches!(
                        p.ty.as_ref(),
                        Some(TypeExpr::Named { path, .. }) if path.len() == 1 && path[0] == "Any"
                    ) {
                        for m in ["verify", "zkp_vfy", "zkpVfy", "verify_partial_dec"] {
                            scoped_local_fns.insert(format!("{}.{m}", p.name));
                        }
                    }
                }
                detect_replay(name, requires, body, proto_item, decl.span, &mut out.witnesses);
                detect_missing_zkp_vfy(
                    name,
                    body,
                    decl.span,
                    &scoped_local_fns,
                    &threshold_receivers,
                    &mut out.witnesses,
                );
                detect_frozen_heart_in_proto(
                    name,
                    params,
                    body,
                    decl.span,
                    &mut out.witnesses,
                    Some(ir),
                    attack_seed,
                );
                detect_nonce_reuse_in_proto(
                    name,
                    body,
                    decl.span,
                    &key_param_slots,
                    &scheme_role_map,
                    &mut out,
                );
            }
            TopDecl::Scenario { name, inputs, .. } => {
                detect_nonce_reuse_in_scenario(name, inputs, decl.span, &mut out);
            }
            TopDecl::Fn { name, params, ret, body, .. } => {
                let _ = (ret,);
                detect_frozen_heart_in_stmts(
                    name,
                    params,
                    body,
                    decl.span,
                    &mut out.witnesses,
                    Some(ir),
                    attack_seed,
                );
                detect_nonce_reuse_in_fn(
                    name,
                    params,
                    body,
                    decl.span,
                    Some(ir),
                    attack_seed,
                    &key_param_slots,
                    &scheme_role_map,
                    &mut out,
                );
            }
            _ => {}
        }
    }

    if !fn_candidates.is_empty() {
        analyze_cipher_functions_via_eval(
            ir,
            &fn_candidates,
            attack_opts,
            &mut out.witnesses,
            &mut out.extra_diagnostics,
        );
        probe_scheme_security_games_eval(
            ir,
            &fn_candidates,
            attack_opts,
            &mut out.witnesses,
        );
    }

    // Spec 18 Phase 6: executed two-time pad / additive-mask witnesses (`BRK-25`).
    probe_key_reuse_eval(ir, &fn_candidates, attack_opts, &mut out.witnesses);

    out
}

fn collect_top_decls_with_prefix<'a>(
    decls: &'a [Spanned<TopDecl>],
    prefix: &[String],
    out: &mut Vec<(Vec<String>, &'a Spanned<TopDecl>)>,
) {
    for d in decls {
        out.push((prefix.to_vec(), d));
        match &d.node {
            TopDecl::Module { name, body, .. } | TopDecl::Scheme { name, body, .. } => {
                let mut next = prefix.to_vec();
                next.push(name.clone());
                collect_top_decls_with_prefix(body, &next, out);
            }
            TopDecl::Algebra { body, .. } => {
                collect_top_decls_with_prefix(body, prefix, out);
            }
            TopDecl::Impl { path, body, .. } => {
                let mut next = prefix.to_vec();
                next.extend(path.iter().cloned());
                collect_top_decls_with_prefix(body, &next, out);
            }
            TopDecl::Assumption { games, .. } => {
                collect_top_decls_with_prefix(games, prefix, out);
            }
            _ => {}
        }
    }
}

fn scope_local_fns<'a>(
    local_fns: &'a BTreeSet<String>,
    prefix: &[String],
) -> std::borrow::Cow<'a, BTreeSet<String>> {
    if prefix.is_empty() || local_fns.is_empty() {
        return std::borrow::Cow::Borrowed(local_fns);
    }
    let mut scoped = local_fns.clone();
    for len in 1..=prefix.len() {
        let ns = format!("{}.", prefix[..len].join("."));
        for entry in local_fns {
            if let Some(rest) = entry.strip_prefix(&ns) {
                scoped.insert(rest.to_string());
            }
        }
    }
    std::borrow::Cow::Owned(scoped)
}


//! Theorem module-scope lookup and derived scheme key-space, hash-output,
//! and MAC/AEAD tag-width metrics.

use std::collections::{BTreeMap, BTreeSet};

use proofoven_syntax::{BinOp, Expr, Spanned, TheoremHeaders, TopDecl};

use crate::bound_algebra::format_expr_compact;
use crate::estimator::{lookup_stdlib_primitive, normalize_ident_key, ResolvedAssumptionArg};
use crate::keyspace::{game_keyspace_bits_with_aliases, NumericEnv};

use super::collect::is_mac_or_aead_scheme_kind;
use super::index::UserIndex;
use super::numeric_env::join_qual;

fn collect_theorem_scopes<'a>(
    items: &'a [Spanned<TopDecl>],
    scope: &str,
    out: &mut Vec<(String, &'a TheoremHeaders)>,
) {
    for item in items {
        match &item.node {
            TopDecl::Module { name, body, .. } => {
                let qual = join_qual(scope, name);
                collect_theorem_scopes(body, &qual, out);
            }
            TopDecl::Theorem { headers, .. } | TopDecl::Lemma { headers, .. } => {
                out.push((scope.to_string(), headers));
            }
            _ => {}
        }
    }
}

pub(super) fn find_theorem_module_path(items: &[Spanned<TopDecl>], headers: &TheoremHeaders) -> String {
    let mut all = Vec::new();
    collect_theorem_scopes(items, "", &mut all);
    if let Some((scope, _)) = all.iter().find(|(_, h)| *h == headers) {
        return scope.clone();
    }
    if let Some((scope, _)) = all.iter().find(|(_, h)| {
        h.claim == headers.claim && h.bound == headers.bound && h.requires == headers.requires
    }) {
        return scope.clone();
    }
    if headers.claim.is_some()
        && let Some((scope, _)) = all
            .iter()
            .find(|(_, h)| h.claim == headers.claim && h.bound == headers.bound)
    {
        return scope.clone();
    }
    if headers.claim.is_some()
        && let Some((scope, _)) = all.iter().find(|(_, h)| h.claim == headers.claim)
    {
        return scope.clone();
    }
    String::new()
}

pub(super) fn compute_scheme_keyspace(
    headers: &TheoremHeaders,
    idx: &UserIndex,
    resolved: &BTreeMap<String, ResolvedAssumptionArg>,
    env: &NumericEnv,
) -> Option<f64> {
    let mut candidates: Vec<f64> = Vec::new();

    if let Some(claim) = &headers.claim
        && let Expr::Binary {
            op: BinOp::IsNotion,
            lhs,
            ..
        } = &claim.node
    {
        let txt = format_expr_compact(&lhs.node);
        let scheme_name = txt.split('(').next().unwrap_or(&txt).trim();
        if let Some(scheme) = idx.lookup_scheme(scheme_name)
            && let Some(bits) = scheme.key_bits(env, &idx.type_aliases, &idx.fn_defs)
        {
            candidates.push(bits);
        }
    }

    for desc in resolved.values() {
        if let Some(uname) = &desc.user_defined_name
            && let Some(scheme) = idx.lookup_scheme(uname)
            && let Some(bits) = scheme.key_bits(env, &idx.type_aliases, &idx.fn_defs)
        {
            candidates.push(bits);
        } else if desc.user_defined
            && let Some(bits) = desc.key_bits
        {
            candidates.push(bits);
        }
    }

    // Theorem-game key samples: trace `key` arguments on catalogued keyed
    // primitives back to sampled/assigned variables in the claimed games.
    if let Some(claim) = &headers.claim {
        let mut endpoint_names = Vec::new();
        if let Expr::Binary { lhs, rhs, .. } = &claim.node {
            for side in [lhs, rhs] {
                let txt = format_expr_compact(&side.node);
                let base = txt.split('(').next().unwrap_or(&txt).trim().to_string();
                endpoint_names.push(base);
            }
        }
        for name in endpoint_names {
            let body = idx.games.get(&name).or_else(|| {
                let key = normalize_ident_key(&name);
                idx.games
                    .iter()
                    .find(|(k, _)| normalize_ident_key(k) == key)
                    .map(|(_, v)| v)
            });
            if let Some(body) = body
                && let Some(bits) =
                    game_keyspace_bits_with_aliases(body, env, &idx.type_aliases, &idx.fn_defs)
            {
                candidates.push(bits);
            }
        }
    }

    if !candidates.is_empty() {
        return candidates.into_iter().reduce(f64::min);
    }

    // Only fall back to unrelated in-scope schemes referencing the resolved
    // primitive/argument when direct claim, assumption-arg, and game candidates
    // are all empty (R4-IR-01b).
    let mut ref_targets: BTreeSet<String> = BTreeSet::new();
    for desc in resolved.values() {
        if let Some(pid) = desc.primitive_id {
            ref_targets.insert(pid.to_string());
        }
        if let Some(un) = &desc.user_defined_name {
            ref_targets.insert(un.clone());
        }
        if let Some(arg) = &desc.arg_name {
            ref_targets.insert(arg.clone());
        }
    }
    if ref_targets.is_empty() {
        return None;
    }
    let mut ref_candidates: Vec<f64> = Vec::new();
    for scheme in idx.schemes.values() {
        let mentions = scheme.direct_refs.iter().any(|r| {
            let norm = normalize_ident_key(r);
            ref_targets.iter().any(|t| {
                normalize_ident_key(t) == norm
                    || lookup_stdlib_primitive(r)
                        .is_some_and(|p| normalize_ident_key(p.name) == normalize_ident_key(t))
            })
        });
        if mentions
            && let Some(bits) = scheme.key_bits(env, &idx.type_aliases, &idx.fn_defs)
        {
            ref_candidates.push(bits);
        }
    }
    ref_candidates.into_iter().reduce(f64::min)
}

pub(super) fn compute_scheme_hash_out_bits(
    headers: &TheoremHeaders,
    idx: &UserIndex,
    resolved: &BTreeMap<String, ResolvedAssumptionArg>,
    env: &NumericEnv,
) -> Option<f64> {
    let mut candidates = Vec::new();
    if let Some(claim) = &headers.claim
        && let Expr::Binary {
            op: BinOp::IsNotion,
            lhs,
            ..
        } = &claim.node
    {
        let txt = format_expr_compact(&lhs.node);
        let scheme_name = txt.split('(').next().unwrap_or(&txt).trim();
        if let Some(scheme) = idx.lookup_scheme(scheme_name)
            && let Some(bits) = scheme.hash_out_bits(env, &idx.type_aliases)
        {
            candidates.push(bits);
        }
    }
    for desc in resolved.values() {
        if let Some(uname) = &desc.user_defined_name
            && let Some(scheme) = idx.lookup_scheme(uname)
            && let Some(bits) = scheme.hash_out_bits(env, &idx.type_aliases)
        {
            candidates.push(bits);
        }
    }
    candidates
        .into_iter()
        .filter(|b| b.is_finite() && *b > 0.0)
        .reduce(f64::min)
}

pub(super) fn compute_scheme_mac_tag_bits(
    headers: &TheoremHeaders,
    idx: &UserIndex,
    resolved: &BTreeMap<String, ResolvedAssumptionArg>,
    env: &NumericEnv,
) -> Option<f64> {
    let mut candidates = Vec::new();
    if let Some(claim) = &headers.claim
        && let Expr::Binary {
            op: BinOp::IsNotion,
            lhs,
            ..
        } = &claim.node
    {
        let txt = format_expr_compact(&lhs.node);
        let scheme_name = txt.split('(').next().unwrap_or(&txt).trim();
        if let Some(scheme) = idx.lookup_scheme(scheme_name)
            && let Some(bits) = scheme.mac_tag_bits(env, &idx.type_aliases, &idx.fn_defs)
        {
            candidates.push(bits);
        }
    }
    for desc in resolved.values() {
        if let Some(uname) = &desc.user_defined_name
            && let Some(scheme) = idx.lookup_scheme(uname)
            && (is_mac_or_aead_scheme_kind(&scheme.scheme_kinds)
                || !scheme.tag_out_types.is_empty()
                || !scheme.verify_tag_param_types.is_empty())
            && let Some(bits) = scheme.mac_tag_bits(env, &idx.type_aliases, &idx.fn_defs)
        {
            candidates.push(bits);
        }
    }
    candidates
        .into_iter()
        .filter(|b| b.is_finite() && *b >= 0.0)
        .reduce(f64::min)
}

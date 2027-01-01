//! Top-level assumption resolution driver and disjunction formatting/splitting.

use proofoven_ir::assumptions::lookup_assumption_meta;
use proofoven_syntax::{BinOp, Expr, Spanned, TheoremHeaders, TopDecl, UnaryOp};

use crate::bound_algebra::{canonical_assump_name, format_expr_compact};
use crate::estimator::{
    fallback_resolve_assumption_arg, normalize_ident_key, parse_assumption_parts,
    symmetric_primitive_key_bits, ResolvedAssumptionArg,
};
use crate::notions_lib::lookup_std_assumption;
use crate::RefineProfile;

use super::arg_resolve::resolve_one_arg;
use super::index::UserIndex;
use super::metrics::{
    compute_scheme_hash_out_bits, compute_scheme_keyspace, compute_scheme_mac_tag_bits,
    find_theorem_module_path,
};
use super::numeric_env::{
    build_scoped_numeric_env_inner, eval_numeric_str_with_env, split_top_level_eq,
};
use super::{ResolutionIssue, ResolutionIssueKind, ResolutionOutcome};

fn format_assumption_expr(expr: &Expr) -> String {
    match expr {
        Expr::Call { callee, args, .. } => {
            let c = format_assumption_expr(&callee.node);
            let a = args
                .iter()
                .map(|arg| match &arg.name {
                    Some(k) => format!("{k}={}", format_assumption_expr(&arg.value.node)),
                    None => format_assumption_expr(&arg.value.node),
                })
                .collect::<Vec<_>>()
                .join(", ");
            format!("{c}({a})")
        }
        Expr::Binary { op, lhs, rhs } => {
            if matches!(op, BinOp::BitOr) {
                format!(
                    "{} | {}",
                    format_assumption_expr(&lhs.node),
                    format_assumption_expr(&rhs.node)
                )
            } else {
                format_expr_compact(expr)
            }
        }
        Expr::Unary { op, expr: inner } => match op {
            UnaryOp::Neg => format!("-{}", format_assumption_expr(&inner.node)),
            _ => format_expr_compact(expr),
        },
        _ => format_expr_compact(expr),
    }
}

fn split_top_level_pipe(s: &str) -> Vec<String> {
    let mut parts = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth = depth.saturating_sub(1),
            '|' if depth == 0 => {
                let seg = s[start..idx].trim();
                if !seg.is_empty() {
                    parts.push(seg.to_string());
                }
                start = idx + 1;
            }
            _ => {}
        }
    }
    let tail = s[start..].trim();
    if !tail.is_empty() {
        parts.push(tail.to_string());
    }
    parts
}

fn split_assumption_disjunctions(expr: &Expr) -> Vec<(String, String)> {
    match expr {
        Expr::Binary {
            op: BinOp::BitOr | BinOp::Or,
            lhs,
            rhs,
        } => {
            let mut out = split_assumption_disjunctions(&lhs.node);
            out.extend(split_assumption_disjunctions(&rhs.node));
            out
        }
        _ => {
            let compact_raw = canonical_assump_name(&format_expr_compact(expr));
            let full_raw = canonical_assump_name(&format_assumption_expr(expr));
            let c_parts = split_top_level_pipe(&compact_raw);
            let f_parts = split_top_level_pipe(&full_raw);
            if c_parts.len() == f_parts.len() && !c_parts.is_empty() {
                c_parts.into_iter().zip(f_parts).collect()
            } else if !full_raw.is_empty() {
                vec![(compact_raw, full_raw)]
            } else {
                Vec::new()
            }
        }
    }
}

pub(crate) fn resolve_assumptions(
    items: &[Spanned<TopDecl>],
    headers: &TheoremHeaders,
    profile: &RefineProfile,
) -> ResolutionOutcome {
    let scope_mod = find_theorem_module_path(items, headers);
    let (mut env, unresolved_consts) = build_scoped_numeric_env_inner(items, &scope_mod);
    if let Some(lam) = profile.lambda {
        env.insert("lambda".to_string(), lam);
    }
    if let Some(q) = profile.param_q {
        env.insert("q".to_string(), q as f64);
    }
    for (k, v) in &profile.explicit_params {
        if let Some(n) = eval_numeric_str_with_env(v, &env)
            && n.is_finite()
        {
            env.entry(k.clone()).or_insert(n);
        }
    }
    let idx = UserIndex::build(items, &env, &scope_mod, unresolved_consts);
    let mut outcome = ResolutionOutcome::default();

    let assuming_iter = headers
        .assuming
        .iter()
        .map(|a| (true, a))
        .chain(headers.requires.iter().map(|a| (false, a)));
    for (is_assuming, a) in assuming_iter {
        for (cname, full_name) in split_assumption_disjunctions(&a.node) {
            if cname.is_empty() {
                continue;
            }
            let (base, args) = parse_assumption_parts(&full_name);
            let meta = lookup_assumption_meta(&base);
            let base_key = normalize_ident_key(&base);
            let is_declared = idx.assumption_decls.contains(&base)
                || idx.assumption_decls.contains(&base_key)
                || idx
                    .assumption_decls
                    .iter()
                    .any(|d| normalize_ident_key(d) == base_key)
                || profile
                    .declared_assumptions
                    .iter()
                    .any(|d| normalize_ident_key(d) == base_key);
            let base_known = meta.is_some()
                || is_declared
                || lookup_std_assumption(&base).is_some();
            let family_id = meta
                .map(|m| m.id.to_string())
                .or_else(|| lookup_std_assumption(&base).map(|s| s.name.to_string()))
                .unwrap_or_else(|| {
                    if base_known {
                        "custom".to_string()
                    } else {
                        "unknown".to_string()
                    }
                });
            let mut desc = ResolvedAssumptionArg {
                family_id,
                resolved: base_known,
                meta,
                user_declared_assumption: is_declared && meta.is_none(),
                ..ResolvedAssumptionArg::default()
            };
            let is_crhf = desc.meta.is_some_and(|m| m.id == "crhf");
            let is_rsa_class = desc
                .meta
                .is_some_and(|m| m.class == proofoven_ir::assumptions::AssumptionClass::FactoringRsa);
            let mut unnamed_bare_numeric_count = 0usize;
            let mut has_named_modulus = false;
            let mut has_explicit_rsa_tag = false;
            for (arg_idx, arg) in args.iter().enumerate() {
                let (named_key, val_str) = match split_top_level_eq(arg) {
                    Some((k, v)) => {
                        desc.named_params.insert(k.to_string(), v.to_string());
                        (Some(k), v)
                    }
                    None => (None, arg.as_str()),
                };
                if desc.arg_name.is_none() {
                    desc.arg_name = Some(val_str.to_string());
                }
                let res = resolve_one_arg(val_str, &idx, &env);
                if !res.resolved {
                    desc.resolved = false;
                    outcome.issues.push(ResolutionIssue {
                        assumption: cname.clone(),
                        arg: arg.clone(),
                        kind: ResolutionIssueKind::UnresolvedArg,
                        deps: Vec::new(),
                    });
                    continue;
                }
                if named_key.is_some_and(|k| {
                    matches!(
                        normalize_ident_key(k).as_str(),
                        "n" | "modulus" | "bits" | "rsabits"
                    )
                }) {
                    has_named_modulus = true;
                }
                if res.modulus_bits.is_some() {
                    has_explicit_rsa_tag = true;
                }
                if named_key.is_none() && res.numeric_val.is_some() && res.modulus_bits.is_none() {
                    unnamed_bare_numeric_count += 1;
                }
                if let Some(p) = res.primitive {
                    desc.primitive_id = Some(p.name);
                    if desc.key_bits.is_none() {
                        desc.key_bits = symmetric_primitive_key_bits(p);
                    }
                }
                if let Some(c) = res.curve {
                    // Kimi:RT-7-17: preserve every resolved curve (deduped in order)
                    // while keeping `known_curve` synced to the first curve.
                    if !desc.known_curves.contains(&c) {
                        desc.known_curves.push(c);
                    }
                    desc.known_curve = desc.known_curves.first().cloned();
                    desc.is_group_or_curve = true;
                }
                if res.is_multiplicative_zp_star {
                    desc.is_multiplicative_zp_star = true;
                    desc.is_group_or_curve = true;
                }
                if res.is_symmetric_pairing {
                    desc.is_symmetric_pairing = true;
                    desc.is_group_or_curve = true;
                }
                if let Some(zb) = res.zp_star_bits {
                    desc.zp_star_bits = Some(desc.zp_star_bits.map_or(zb, |prev| prev.min(zb)));
                }
                if is_crhf {
                    // Kimi:RT-7-16: extract output width from both hash schemes/primitives
                    // AND numeric/const args on `CRHF(16)` / `CollisionResistance(64)`.
                    let crhf_hb = res.hash_out_bits.or_else(|| {
                        let is_out_slot = match named_key {
                            Some(k) => matches!(
                                normalize_ident_key(k).as_str(),
                                "n" | "bits"
                                    | "out"
                                    | "outbits"
                                    | "output"
                                    | "outputbits"
                                    | "digest"
                                    | "digestbits"
                                    | "len"
                            ),
                            None => true,
                        };
                        is_out_slot
                            .then_some(res.numeric_val)
                            .flatten()
                            .filter(|v| v.is_finite() && *v >= 0.0)
                    });
                    if let Some(hb) = crhf_hb {
                        desc.hash_out_bits =
                            Some(desc.hash_out_bits.map_or(hb, |prev| prev.min(hb)));
                    }
                }
                let is_modulus_slot = match named_key {
                    Some(k) => matches!(
                        normalize_ident_key(k).as_str(),
                        "n" | "modulus" | "bits" | "rsabits"
                    ),
                    None => arg_idx == 0,
                };
                if desc.modulus_bits.is_none() && is_modulus_slot {
                    if let Some(mb) = res.modulus_bits {
                        desc.modulus_bits = Some(mb);
                        desc.is_group_or_curve = true;
                    } else if let Some(m) = desc.meta
                        && m.class == proofoven_ir::assumptions::AssumptionClass::FactoringRsa
                        && let Some(n) = res.numeric_val
                    {
                        desc.modulus_bits = Some(n);
                    }
                } else if let Some(mb) = res.modulus_bits {
                    desc.is_group_or_curve = true;
                    if desc.modulus_bits.is_none() {
                        desc.modulus_bits = Some(mb);
                    }
                }
                if res.is_generic {
                    desc.is_generic_symbol = true;
                }
                if res.is_group {
                    desc.is_group_or_curve = true;
                }
                if let Some(uname) = res.user_defined_name {
                    desc.user_defined = true;
                    if desc.user_defined_name.is_none() {
                        desc.user_defined_name = Some(uname.clone());
                    }
                    for dep in &res.deps {
                        if !desc.transitive_stdlib_deps.contains(dep) {
                            desc.transitive_stdlib_deps.push(dep);
                        }
                    }
                    if let Some(kb) = res.key_bits {
                        desc.key_bits = Some(desc.key_bits.map_or(kb, |prev| prev.min(kb)));
                    }
                    if is_assuming {
                        outcome.issues.push(ResolutionIssue {
                            assumption: cname.clone(),
                            arg: uname,
                            kind: ResolutionIssueKind::UserDefinedPrimitive,
                            deps: res.deps.iter().map(|s| s.to_string()).collect(),
                        });
                    }
                } else if let Some(kb) = res.key_bits
                    && desc.key_bits.is_none()
                {
                    desc.key_bits = Some(kb);
                }
            }
            if is_rsa_class
                && unnamed_bare_numeric_count >= 2
                && !has_named_modulus
                && !has_explicit_rsa_tag
            {
                desc.modulus_bits = None;
                desc.resolved = false;
                outcome.issues.push(ResolutionIssue {
                    assumption: cname.clone(),
                    arg: full_name.clone(),
                    kind: ResolutionIssueKind::UnresolvedArg,
                    deps: Vec::new(),
                });
            }
            desc.transitive_stdlib_deps.sort();
            desc.transitive_stdlib_deps.dedup();
            if full_name != cname {
                outcome.resolved.insert(full_name, desc.clone());
            }
            outcome.resolved.insert(cname, desc);
        }
    }

    outcome.scheme_key_bits = compute_scheme_keyspace(headers, &idx, &outcome.resolved, &env);
    outcome.scheme_hash_out_bits =
        compute_scheme_hash_out_bits(headers, &idx, &outcome.resolved, &env);
    outcome.scheme_mac_tag_bits =
        compute_scheme_mac_tag_bits(headers, &idx, &outcome.resolved, &env);
    // Ensure every key in the map can also be used through the fallback path when a
    // theorem is estimated directly without the prover context.
    let _ = fallback_resolve_assumption_arg;
    outcome
}

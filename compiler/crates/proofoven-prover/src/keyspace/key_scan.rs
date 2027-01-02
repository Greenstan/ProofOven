//! Statement/expression traversal for keyed primitive calls and public keyspace entry points.

use std::collections::BTreeSet;

use proofoven_ir::primitives::{lookup_primitive_or_alias, PrimitiveInfo, PrimitiveKind};
use proofoven_ir::stdlib_api::{
    canonical_named_param, lookup_arg_order, lookup_arg_order_owner_method, ArgOrderMode,
};
use proofoven_syntax::{Expr, Param, Spanned, Stmt};

use super::control_flow::collect_fn_returns;
use super::entropy_val::{make_source_entropy, merge_entropy_envs, EntropyEnv};
use super::expr_entropy::expr_entropy_val;
use super::pattern_bind::{
    bind_match_pattern_from_val, collect_pattern_idents, record_assign_pattern,
    record_sample_pattern, restore_pattern_scoped_vars,
};
use super::type_dist::{
    callee_root_name, eval_type_bits_with_aliases, is_key_param_name,
    is_symmetric_tuple_key_scheme_kind,
};
use super::{FnDefs, NumericEnv, TypeAliasEnv};

fn is_keyed_primitive(p: &PrimitiveInfo) -> bool {
    p.signature.key_bits > 0
        && matches!(
            p.kind,
            PrimitiveKind::BlockCipher
                | PrimitiveKind::StreamCipher
                | PrimitiveKind::Aead
                | PrimitiveKind::SymEncMode
                | PrimitiveKind::Mac
                | PrimitiveKind::Kdf
                | PrimitiveKind::PuncturedPrf
                | PrimitiveKind::ClassicalCipher
        )
}

fn find_callee_primitive(expr: &Expr) -> Option<(&'static PrimitiveInfo, Option<String>)> {
    let full = callee_root_name(expr)?;
    let segs: Vec<&str> = full.split('.').collect();
    for (i, seg) in segs.iter().enumerate() {
        let prim = lookup_primitive_or_alias(seg).or_else(|| {
            proofoven_ir::assumptions::lookup_stdlib_primitive_name(seg)
                .and_then(lookup_primitive_or_alias)
        });
        if let Some(p) = prim {
            let method = segs.get(i + 1).map(|m| (*m).to_string());
            return Some((p, method));
        }
    }
    None
}

fn visit_expr_keys(
    expr: &Expr,
    entropy: &EntropyEnv,
    env: &NumericEnv,
    aliases: &TypeAliasEnv,
    fn_defs: &FnDefs,
    out: &mut Vec<f64>,
) {
    match expr {
        Expr::Call { callee, using, args } => {
            if let Some((prim, method)) = find_callee_primitive(&callee.node)
                && is_keyed_primitive(prim)
            {
                let spec = match method.as_deref() {
                    Some(m) => lookup_arg_order_owner_method(prim.name, m),
                    None => lookup_arg_order(prim.name),
                };
                let mut found_named_key = false;
                for arg in args {
                    let is_key_arg = match arg.name.as_deref() {
                        Some(n) => {
                            if let Some(s) = spec {
                                canonical_named_param(s, n) == Some("key")
                            } else {
                                n == "key" || is_key_param_name(n)
                            }
                        }
                        None => false,
                    };
                    if is_key_arg {
                        found_named_key = true;
                        if let Some(ev) =
                            expr_entropy_val(&arg.value.node, entropy, env, aliases, fn_defs, 0)
                        {
                            out.push(ev.bits_upper);
                        }
                    }
                }
                if !found_named_key {
                    let pos_args: Vec<&proofoven_syntax::CallArg> =
                        args.iter().filter(|a| a.name.is_none()).collect();
                    let chosen = if let Some(s) = spec {
                        if s.mode == ArgOrderMode::PreferredKeyFirst
                            || s.params == s.current_params
                        {
                            s.params
                                .iter()
                                .position(|p| *p == "key")
                                .and_then(|idx| pos_args.get(idx).copied())
                        } else {
                            let key_named_pos = pos_args.iter().copied().find(|a| {
                                matches!(&a.value.node, Expr::Ident(id) if is_key_param_name(id))
                            });
                            key_named_pos.or_else(|| {
                                s.current_params
                                    .iter()
                                    .position(|p| *p == "key")
                                    .and_then(|idx| pos_args.get(idx).copied())
                            })
                        }
                    } else {
                        pos_args
                            .iter()
                            .copied()
                            .find(|a| {
                                matches!(&a.value.node, Expr::Ident(id) if is_key_param_name(id))
                            })
                            .or_else(|| {
                                if pos_args.len() >= 2 {
                                    pos_args.first().copied()
                                } else {
                                    None
                                }
                            })
                    };
                    if let Some(arg) = chosen
                        && let Some(ev) =
                            expr_entropy_val(&arg.value.node, entropy, env, aliases, fn_defs, 0)
                    {
                        out.push(ev.bits_upper);
                    }
                }
            }
            for arg in args {
                visit_expr_keys(&arg.value.node, entropy, env, aliases, fn_defs, out);
            }
            for (_, e) in using {
                visit_expr_keys(&e.node, entropy, env, aliases, fn_defs, out);
            }
        }
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => visit_expr_keys(&expr.node, entropy, env, aliases, fn_defs, out),
        Expr::Binary { lhs, rhs, .. } => {
            visit_expr_keys(&lhs.node, entropy, env, aliases, fn_defs, out);
            visit_expr_keys(&rhs.node, entropy, env, aliases, fn_defs, out);
        }
        Expr::Field { base, .. } => visit_expr_keys(&base.node, entropy, env, aliases, fn_defs, out),
        Expr::Index { base, index } => {
            visit_expr_keys(&base.node, entropy, env, aliases, fn_defs, out);
            visit_expr_keys(&index.node, entropy, env, aliases, fn_defs, out);
        }
        Expr::Slice { base, start, end, .. } => {
            visit_expr_keys(&base.node, entropy, env, aliases, fn_defs, out);
            if let Some(s) = start {
                visit_expr_keys(&s.node, entropy, env, aliases, fn_defs, out);
            }
            if let Some(e) = end {
                visit_expr_keys(&e.node, entropy, env, aliases, fn_defs, out);
            }
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                visit_expr_keys(&x.node, entropy, env, aliases, fn_defs, out);
            }
        }
        Expr::Map(xs) => {
            for (k, v) in xs {
                visit_expr_keys(&k.node, entropy, env, aliases, fn_defs, out);
                visit_expr_keys(&v.node, entropy, env, aliases, fn_defs, out);
            }
        }
        Expr::ListComp { elem, iter, filter, .. }
        | Expr::SetComp { elem, iter, filter, .. } => {
            visit_expr_keys(&elem.node, entropy, env, aliases, fn_defs, out);
            visit_expr_keys(&iter.node, entropy, env, aliases, fn_defs, out);
            if let Some(f) = filter {
                visit_expr_keys(&f.node, entropy, env, aliases, fn_defs, out);
            }
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            visit_expr_keys(&cond.node, entropy, env, aliases, fn_defs, out);
            visit_expr_keys(&then_expr.node, entropy, env, aliases, fn_defs, out);
            visit_expr_keys(&else_expr.node, entropy, env, aliases, fn_defs, out);
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn visit_stmt_keys(
    stmts: &[Spanned<Stmt>],
    entropy: &mut EntropyEnv,
    env: &NumericEnv,
    aliases: &TypeAliasEnv,
    fn_defs: &FnDefs,
    next_sample_id: &mut usize,
    out: &mut Vec<f64>,
) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, ty, value } => {
                visit_expr_keys(&value.node, entropy, env, aliases, fn_defs, out);
                record_assign_pattern(
                    pattern,
                    ty.as_ref(),
                    &value.node,
                    entropy,
                    env,
                    aliases,
                    fn_defs,
                    0,
                );
            }
            Stmt::Sample { pattern, dist, .. } => {
                visit_expr_keys(&dist.node, entropy, env, aliases, fn_defs, out);
                record_sample_pattern(pattern, &dist.node, env, "", next_sample_id, entropy);
            }
            Stmt::Recv { pattern, source, .. } => {
                // DS:EXT-GW5-48: bind/overwrite pattern vars from received source entropy
                // so `k <- 0:128` replaces stale 128-bit entropy with 0.0 b.
                visit_expr_keys(&source.node, entropy, env, aliases, fn_defs, out);
                record_assign_pattern(pattern, None, &source.node, entropy, env, aliases, fn_defs, 0);
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                visit_expr_keys(&cond.node, entropy, env, aliases, fn_defs, out)
            }
            Stmt::Print(xs) | Stmt::Log(xs) => {
                for x in xs {
                    visit_expr_keys(&x.node, entropy, env, aliases, fn_defs, out);
                }
            }
            Stmt::Output(e) | Stmt::Yield(e) | Stmt::Send { msg: e, .. } | Stmt::Deliver { msg: e, .. } => {
                visit_expr_keys(&e.node, entropy, env, aliases, fn_defs, out)
            }
            Stmt::Leak(args) | Stmt::Plot { args } => {
                for a in args {
                    visit_expr_keys(&a.value.node, entropy, env, aliases, fn_defs, out);
                }
            }
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
                visit_expr_keys(&e.node, entropy, env, aliases, fn_defs, out)
            }
            Stmt::For { iter, body, .. } => {
                visit_expr_keys(&iter.node, entropy, env, aliases, fn_defs, out);
                let mut loop_env = entropy.clone();
                visit_stmt_keys(body, &mut loop_env, env, aliases, fn_defs, next_sample_id, out);
                let merged = merge_entropy_envs(entropy, &[entropy.clone(), loop_env]);
                *entropy = merged;
            }
            Stmt::While { cond, body, .. } => {
                visit_expr_keys(&cond.node, entropy, env, aliases, fn_defs, out);
                let mut loop_env = entropy.clone();
                visit_stmt_keys(body, &mut loop_env, env, aliases, fn_defs, next_sample_id, out);
                let merged = merge_entropy_envs(entropy, &[entropy.clone(), loop_env]);
                *entropy = merged;
            }
            Stmt::Loop { body } => {
                let mut loop_env = entropy.clone();
                visit_stmt_keys(body, &mut loop_env, env, aliases, fn_defs, next_sample_id, out);
                let merged = merge_entropy_envs(entropy, &[entropy.clone(), loop_env]);
                *entropy = merged;
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                visit_expr_keys(&cond.node, entropy, env, aliases, fn_defs, out);
                let mut then_env = entropy.clone();
                visit_stmt_keys(then_branch, &mut then_env, env, aliases, fn_defs, next_sample_id, out);
                let mut else_env = entropy.clone();
                if let Some(eb) = else_branch {
                    visit_stmt_keys(eb, &mut else_env, env, aliases, fn_defs, next_sample_id, out);
                }
                let merged = merge_entropy_envs(entropy, &[then_env, else_env]);
                *entropy = merged;
            }
            Stmt::Match { scrutinee, arms } => {
                visit_expr_keys(&scrutinee.node, entropy, env, aliases, fn_defs, out);
                if !arms.is_empty() {
                    let scrut_ev =
                        expr_entropy_val(&scrutinee.node, entropy, env, aliases, fn_defs, 0);
                    let mut branch_envs = Vec::with_capacity(arms.len());
                    for (pat, body) in arms {
                        let mut arm_env = entropy.clone();
                        let mut pat_vars = BTreeSet::new();
                        collect_pattern_idents(pat, &mut pat_vars);
                        bind_match_pattern_from_val(
                            pat,
                            &scrutinee.node,
                            scrut_ev.as_ref(),
                            &mut arm_env,
                            env,
                            aliases,
                            fn_defs,
                            0,
                        );
                        visit_stmt_keys(
                            body,
                            &mut arm_env,
                            env,
                            aliases,
                            fn_defs,
                            next_sample_id,
                            out,
                        );
                        restore_pattern_scoped_vars(&mut arm_env, entropy, &pat_vars);
                        branch_envs.push(arm_env);
                    }
                    let merged = merge_entropy_envs(entropy, &branch_envs);
                    *entropy = merged;
                }
            }
            Stmt::Expr(e) => visit_expr_keys(&e.node, entropy, env, aliases, fn_defs, out),
            _ => {}
        }
    }
}

fn seed_param_entropy(
    params: &[Param],
    env: &NumericEnv,
    aliases: &TypeAliasEnv,
) -> EntropyEnv {
    let mut entropy = EntropyEnv::new();
    for p in params {
        if let Some(ty) = &p.ty
            && let Some(bits) = eval_type_bits_with_aliases(ty, env, aliases)
        {
            let src_key = format!("param:{}", p.name);
            entropy.insert(
                p.name.clone(),
                make_source_entropy(src_key.clone(), bits, Some(src_key)),
            );
        }
    }
    entropy
}

/// Derive the minimum key entropy observed inside a scheme method body by
/// seeding every typed parameter with its bit width and tracing `Stmt::Sample`
/// and `Stmt::Assign` through keyed catalog primitive calls.
#[allow(dead_code)]
pub(crate) fn scheme_method_keyspace_bits_with_fns(
    params: &[Param],
    body: &[Spanned<Stmt>],
    env: &NumericEnv,
    fn_defs: &FnDefs,
) -> Option<f64> {
    scheme_method_keyspace_bits_with_aliases(params, body, env, &TypeAliasEnv::new(), fn_defs)
}

pub(crate) fn scheme_method_keyspace_bits_with_aliases(
    params: &[Param],
    body: &[Spanned<Stmt>],
    env: &NumericEnv,
    aliases: &TypeAliasEnv,
    fn_defs: &FnDefs,
) -> Option<f64> {
    let mut entropy = seed_param_entropy(params, env, aliases);
    let mut keys = Vec::new();
    let mut next_sample_id = 0usize;
    visit_stmt_keys(
        body,
        &mut entropy,
        env,
        aliases,
        fn_defs,
        &mut next_sample_id,
        &mut keys,
    );
    keys.into_iter()
        .filter(|b| b.is_finite() && *b >= 0.0)
        .reduce(f64::min)
}

/// Derive the minimum return-value entropy (in bits) of a `keygen()`/`gen()`
/// method body (`Kimi:RT-7-4`). For asymmetric schemes returning `(pk, sk)`,
/// takes the minimum across tuple elements; for symmetric schemes, uses the
/// deduplicated joint entropy so `(k, k)` does not double-count `k`.
pub(crate) fn keygen_return_entropy_bits_with_aliases(
    params: &[Param],
    body: &[Spanned<Stmt>],
    scheme_kind: Option<&str>,
    env: &NumericEnv,
    aliases: &TypeAliasEnv,
    fn_defs: &FnDefs,
) -> Option<f64> {
    let mut entropy = seed_param_entropy(params, env, aliases);
    let mut returns = Vec::new();
    let mut dummy_keys = Vec::new();
    let mut next_sample_id = 0usize;
    collect_fn_returns(
        body,
        &mut entropy,
        env,
        aliases,
        fn_defs,
        0,
        "keygen#",
        &mut next_sample_id,
        &mut dummy_keys,
        &mut returns,
    );
    let is_sym = scheme_kind.is_some_and(is_symmetric_tuple_key_scheme_kind);
    returns
        .into_iter()
        .filter_map(|ev| {
            if !is_sym
                && let Some(elems) = ev.tuple_elems
            {
                elems
                    .into_iter()
                    .map(|el| el.bits_upper)
                    .filter(|b| b.is_finite() && *b >= 0.0)
                    .reduce(f64::min)
            } else {
                (ev.bits_upper.is_finite() && ev.bits_upper >= 0.0).then_some(ev.bits_upper)
            }
        })
        .reduce(f64::min)
}

/// Derive the minimum return-value bit-width bound of a `mac`/`tag` method body
/// (`Opus:RT-7-1`, `DS:EXT-GW5-107`). Uses `max_width` when known, falling back
/// to `bits_upper`.
pub(crate) fn method_return_width_bits_with_aliases(
    params: &[Param],
    body: &[Spanned<Stmt>],
    env: &NumericEnv,
    aliases: &TypeAliasEnv,
    fn_defs: &FnDefs,
) -> Option<f64> {
    let mut entropy = seed_param_entropy(params, env, aliases);
    let mut returns = Vec::new();
    let mut dummy_keys = Vec::new();
    let mut next_sample_id = 0usize;
    collect_fn_returns(
        body,
        &mut entropy,
        env,
        aliases,
        fn_defs,
        0,
        "ret#",
        &mut next_sample_id,
        &mut dummy_keys,
        &mut returns,
    );
    returns
        .into_iter()
        .filter_map(|ev| ev.max_width.or(Some(ev.bits_upper)))
        .filter(|b| b.is_finite() && *b >= 0.0)
        .reduce(f64::min)
}

/// Derive the minimum key entropy observed in a game body by tracing `key`
/// arguments passed to catalogued keyed primitives back to sampled/assigned
/// variables using independent-source entropy tracking.
pub(crate) fn game_keyspace_bits_with_fns(
    body: &[Spanned<Stmt>],
    env: &NumericEnv,
    fn_defs: &FnDefs,
) -> Option<f64> {
    game_keyspace_bits_with_aliases(body, env, &TypeAliasEnv::new(), fn_defs)
}

pub(crate) fn game_keyspace_bits_with_aliases(
    body: &[Spanned<Stmt>],
    env: &NumericEnv,
    aliases: &TypeAliasEnv,
    fn_defs: &FnDefs,
) -> Option<f64> {
    let mut entropy = EntropyEnv::new();
    let mut keys = Vec::new();
    let mut next_sample_id = 0usize;
    visit_stmt_keys(
        body,
        &mut entropy,
        env,
        aliases,
        fn_defs,
        &mut next_sample_id,
        &mut keys,
    );
    keys.into_iter()
        .filter(|b| b.is_finite() && *b >= 0.0)
        .reduce(f64::min)
}

pub fn game_keyspace_bits(body: &[Spanned<Stmt>], env: &NumericEnv) -> Option<f64> {
    game_keyspace_bits_with_fns(body, env, &FnDefs::new())
}

use std::collections::BTreeSet;

use proofoven_syntax::{Expr, Stmt, TopDecl};

use super::game_entropy_walk::{
    build_assumption_numeric_env, collect_computed_idents_stmts, collect_if_cond_idents_stmts,
    flatten_top_decls_ref, pattern_any_in, pattern_idents,
};
use super::lookup::{normalize_ident_key, parse_assumption_parts};

fn sample_dist_key_bits(
    dist: &Expr,
    pattern: Option<&proofoven_syntax::Pattern>,
    cond_vars: &BTreeSet<String>,
    env: &crate::keyspace::NumericEnv,
) -> Option<f64> {
    let mut bound_names = Vec::new();
    if let Some(p) = pattern {
        pattern_idents(p, &mut bound_names);
    }
    let is_challenge_coin_var = !bound_names.is_empty()
        && bound_names.iter().all(|v| cond_vars.contains(v));
    let is_key_named = bound_names
        .iter()
        .any(|v| crate::keyspace::is_key_param_name(v));
    let is_public_nonce_or_aad = !bound_names.is_empty()
        && bound_names.iter().all(|v| {
            let n = normalize_ident_key(v);
            matches!(n.as_str(), "nonce" | "iv" | "salt" | "aad" | "ad" | "aad_b")
                || n.starts_with("nonce")
                || n.starts_with("aad")
        });
    if is_public_nonce_or_aad {
        return None;
    }

    if let Expr::Ident(name) = dist {
        let norm = normalize_ident_key(name);
        match norm.as_str() {
            "bit" => {
                return if is_challenge_coin_var {
                    None
                } else {
                    Some(1.0)
                };
            }
            "bool" => {
                // Skip 1-bit challenge coins `b <-$ Bool` (e.g. `if b then m1 else m0`),
                // while capping when `Bool` is sampled directly into a key/secret variable.
                return if is_key_named && !is_challenge_coin_var {
                    Some(1.0)
                } else {
                    None
                };
            }
            _ => {}
        }
    }

    // DS:EXT-GW5-98: Delegate all distribution entropy sizing (incl. `Z_q` with scoped
    // `const q` and `uniform(2^16)`) to the shared keyspace estimator helper.
    crate::keyspace::dist_bits_for_estimator(dist, env)
}

fn scan_inline_samples_expr(
    expr: &Expr,
    cond_vars: &BTreeSet<String>,
    env: &crate::keyspace::NumericEnv,
    out: &mut Vec<f64>,
) {
    match expr {
        Expr::InlineSample(dist) => {
            if let Some(bits) = sample_dist_key_bits(&dist.node, None, cond_vars, env) {
                out.push(bits);
            }
        }
        Expr::Unary { expr, .. } | Expr::Card(expr) | Expr::Prob(expr) => {
            scan_inline_samples_expr(&expr.node, cond_vars, env, out);
        }
        Expr::Binary { lhs, rhs, .. } => {
            scan_inline_samples_expr(&lhs.node, cond_vars, env, out);
            scan_inline_samples_expr(&rhs.node, cond_vars, env, out);
        }
        Expr::Call { callee, args, using } => {
            scan_inline_samples_expr(&callee.node, cond_vars, env, out);
            for a in args {
                scan_inline_samples_expr(&a.value.node, cond_vars, env, out);
            }
            for (_, e) in using {
                scan_inline_samples_expr(&e.node, cond_vars, env, out);
            }
        }
        Expr::Field { base, .. } => scan_inline_samples_expr(&base.node, cond_vars, env, out),
        Expr::Index { base, index } => {
            scan_inline_samples_expr(&base.node, cond_vars, env, out);
            scan_inline_samples_expr(&index.node, cond_vars, env, out);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                scan_inline_samples_expr(&x.node, cond_vars, env, out);
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            scan_inline_samples_expr(&cond.node, cond_vars, env, out);
            scan_inline_samples_expr(&then_expr.node, cond_vars, env, out);
            scan_inline_samples_expr(&else_expr.node, cond_vars, env, out);
        }
        _ => {}
    }
}


fn scan_assumption_game_samples(
    stmts: &[proofoven_syntax::Spanned<Stmt>],
    cond_vars: &BTreeSet<String>,
    ideal_computed_vars: Option<&BTreeSet<String>>,
    env: &crate::keyspace::NumericEnv,
    out: &mut Vec<f64>,
) {
    for s in stmts {
        match &s.node {
            Stmt::Sample { pattern, dist, .. } => {
                // In an `Ideal` game, a uniformly sampled random output (e.g. Goldreich-Levin
                // `bit <-$ Bits(1); return (F(pre), bit)`) that is returned bare and never fed
                // into any primitive/operation is an idealized output domain, NOT a secret key.
                if let Some(computed) = ideal_computed_vars {
                    if !pattern_any_in(pattern, computed) {
                        continue;
                    }
                }
                if let Some(bits) = sample_dist_key_bits(&dist.node, Some(pattern), cond_vars, env) {
                    out.push(bits);
                }
            }
            Stmt::Assign { value, .. } => scan_inline_samples_expr(&value.node, cond_vars, env, out),
            Stmt::Recv { source, .. } => scan_inline_samples_expr(&source.node, cond_vars, env, out),
            Stmt::Return(Some(e)) | Stmt::Output(e) | Stmt::Yield(e) => {
                if ideal_computed_vars.is_none() {
                    scan_inline_samples_expr(&e.node, cond_vars, env, out);
                }
            }
            Stmt::Expr(e) => scan_inline_samples_expr(&e.node, cond_vars, env, out),
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                scan_inline_samples_expr(&cond.node, cond_vars, env, out);
                scan_assumption_game_samples(then_branch, cond_vars, ideal_computed_vars, env, out);
                if let Some(eb) = else_branch {
                    scan_assumption_game_samples(eb, cond_vars, ideal_computed_vars, env, out);
                }
            }
            Stmt::For { iter, body, .. } => {
                scan_inline_samples_expr(&iter.node, cond_vars, env, out);
                scan_assumption_game_samples(body, cond_vars, ideal_computed_vars, env, out);
            }
            Stmt::While { cond, body, .. } => {
                scan_inline_samples_expr(&cond.node, cond_vars, env, out);
                scan_assumption_game_samples(body, cond_vars, ideal_computed_vars, env, out);
            }
            Stmt::Loop { body } => {
                scan_assumption_game_samples(body, cond_vars, ideal_computed_vars, env, out);
            }
            Stmt::Match { arms, .. } => {
                for (_, body) in arms {
                    scan_assumption_game_samples(body, cond_vars, ideal_computed_vars, env, out);
                }
            }
            _ => {}
        }
    }
}

fn is_ideal_assumption_game_name(name: &str) -> bool {
    let t = name.trim();
    t.eq_ignore_ascii_case("ideal")
        || t.get(..6).is_some_and(|p| p.eq_ignore_ascii_case("ideal_"))
        || (t.len() >= 6 && t.get(t.len() - 6..).is_some_and(|s| s.eq_ignore_ascii_case("_ideal")))
}

pub(super) fn assumption_games_min_key_bits(
    games: &[proofoven_syntax::Spanned<TopDecl>],
    env: &crate::keyspace::NumericEnv,
) -> Option<f64> {
    let mut caps = Vec::new();
    for g in games {
        if let TopDecl::Game { name, body, .. } = &g.node {
            let mut cond_vars = BTreeSet::new();
            collect_if_cond_idents_stmts(body, &mut cond_vars);
            if is_ideal_assumption_game_name(name) {
                let mut computed_vars = BTreeSet::new();
                collect_computed_idents_stmts(body, &mut computed_vars);
                scan_assumption_game_samples(body, &cond_vars, Some(&computed_vars), env, &mut caps);
            } else {
                scan_assumption_game_samples(body, &cond_vars, None, env, &mut caps);
            }
        }
    }
    caps.into_iter().reduce(f64::min)
}

/// Introspect the minimum sampled key/secret entropy (in bits) across all `Real`/`Ideal`
/// games of any user-declared `assumption` in `ir` matching `assump_name` (`G14` / `RT-7-1`).
pub fn assumption_game_min_key_bits(ir: &proofoven_ir::TypedIr, assump_name: &str) -> Option<f64> {
    let (base_raw, _) = parse_assumption_parts(assump_name);
    let target_key = normalize_ident_key(&base_raw);
    let target_suffix = base_raw
        .rsplit_once('.')
        .map(|(_, suf)| normalize_ident_key(suf));
    let mut decls = Vec::new();
    flatten_top_decls_ref(&ir.ast.items, &mut decls);
    let env = build_assumption_numeric_env(&decls, None);

    let mut min_bits: Option<f64> = None;
    for decl in &decls {
        if let TopDecl::Assumption { name, games, .. } = &decl.node {
            let decl_base = normalize_ident_key(name.split('(').next().unwrap_or(name).trim());
            let matches = decl_base == target_key
                || target_suffix.as_deref().is_some_and(|s| decl_base == s);
            if matches {
                if let Some(bits) = assumption_games_min_key_bits(games, &env) {
                    min_bits = Some(min_bits.map_or(bits, |prev| prev.min(bits)));
                }
            }
        }
    }
    min_bits
}

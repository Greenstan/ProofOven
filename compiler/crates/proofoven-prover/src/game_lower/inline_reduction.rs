use proofoven_syntax::{Expr, Param, Pattern, Spanned, Stmt};
use std::collections::{BTreeMap, BTreeSet};

use super::assump_alpha::{alpha_rename_assump_stmts, is_param_called_in_stmts};
use super::assumptions::{collect_syntax_expr_idents, collect_syntax_pattern_idents, collect_syntax_stmts_all_idents};
use super::canon_ir::CanonExpr;
use super::free_ident::stmts_have_free_ident;
use super::oracle_args_stmts::collect_oracle_call_args_stmts;
use super::rewrite_oracle_stmts::{OracleReplacement, rewrite_oracle_calls_in_stmts, split_assump_prefix_and_return};
use super::syntax_subst::{subst_syntax_expr, subst_syntax_stmts};

/// Returns `true` iff replacing every call to `oracle_param` with an independent fresh sample
/// is sound (`R3-PRV-01`): no call inside a loop, and either at most one call total OR all
/// calls pass provably pairwise-distinct concrete constant arguments!
fn oracle_calls_provably_distinct(stmts: &[Spanned<Stmt>], oracle_param: &str) -> bool {
    let mut saw_loop = false;
    let mut calls = Vec::new();
    let mut all_const = true;
    collect_oracle_call_args_stmts(
        stmts,
        oracle_param,
        false,
        &mut saw_loop,
        &mut calls,
        &mut all_const,
    );
    if saw_loop {
        return false;
    }
    if calls.len() <= 1 {
        return true;
    }
    if !all_const {
        return false;
    }
    let unique: BTreeSet<Vec<CanonExpr>> = calls.iter().cloned().collect();
    unique.len() == calls.len()
}

pub(super) fn inline_assumption_into_reduction_variants(
    assump_stmts: &[Spanned<Stmt>],
    red_params: &[Param],
    red_body: &[Spanned<Stmt>],
) -> Vec<Vec<Spanned<Stmt>>> {
    inline_assumption_into_reduction_variants_checked(assump_stmts, red_params, red_body)
        .unwrap_or_default()
}

/// Checked variant of assumption-into-reduction inlining (`DS:EXT-GW5-196`): fails closed with
/// `Err(...)` whenever ANY oracle parameter reference escapes as a first-class value, cannot be
/// rewritten, or remains free in the instantiated reduction body.
pub(super) fn inline_assumption_into_reduction_variants_checked(
    assump_stmts: &[Spanned<Stmt>],
    red_params: &[Param],
    red_body: &[Spanned<Stmt>],
) -> Result<Vec<Vec<Spanned<Stmt>>>, String> {
    let mut forbidden = BTreeSet::new();
    collect_syntax_stmts_all_idents(red_body, &mut forbidden);
    for p in red_params {
        forbidden.insert(p.name.clone());
    }

    let renamed_assump = alpha_rename_assump_stmts(assump_stmts, &mut forbidden);
    let (prefix_stmts, ret_expr) = split_assump_prefix_and_return(&renamed_assump);

    let first_param = red_params.first().map(|p| p.name.as_str()).unwrap_or("ch");

    // Mode 1: Functional-oracle parameter passing (e.g., `reduction Red_PRF_CPA(f) for PRF:` calling `f(x)`).
    if is_param_called_in_stmts(red_body, first_param) {
        // Collapse local pure assignments in `prefix_stmts` into `ret_expr` so `k <-$ Bits; y = F(k, x); return y`
        // yields setup `[__ch_k <-$ Bits]` and oracle template `F(__ch_k, x)`.
        let mut setup_stmts = Vec::new();
        let mut local_assigns: BTreeMap<String, Spanned<Expr>> = BTreeMap::new();
        for s in &prefix_stmts {
            match &s.node {
                Stmt::Assign {
                    pattern: Pattern::Ident(v),
                    value,
                    ..
                } => {
                    let expanded = subst_syntax_expr(value, &local_assigns);
                    local_assigns.insert(v.clone(), expanded);
                }
                _ => setup_stmts.push(s.clone()),
            }
        }
        let template = subst_syntax_expr(&ret_expr, &local_assigns);

        // Case 1a: Pure fresh sample oracle (`y <-$ Dist; return y`)
        // R3-PRV-01: ONLY emit `FreshSample` if oracle call arguments are provably pairwise
        // distinct constants (or a single non-loop non-lazy call); otherwise emit ONLY stateful `RandomFn`!
        if setup_stmts.len() == 1 {
            if let (
                Stmt::Sample {
                    pattern: Pattern::Ident(sv),
                    dist,
                    ..
                },
                Expr::Ident(rv),
            ) = (&setup_stmts[0].node, &template.node)
            {
                if sv == rv {
                    let mut variants = Vec::new();
                    if oracle_calls_provably_distinct(red_body, first_param) {
                        let mut f1 = forbidden.clone();
                        let mut has_res1 = false;
                        let v1 = rewrite_oracle_calls_in_stmts(
                            red_body,
                            first_param,
                            &OracleReplacement::FreshSample { dist: dist.clone() },
                            &mut f1,
                            false,
                            &mut has_res1,
                        );
                        if !has_res1 && !stmts_have_free_ident(&v1, first_param) {
                            variants.push(v1);
                        }
                    }
                    let mut f2 = forbidden.clone();
                    let mut has_res2 = false;
                    let v2 = rewrite_oracle_calls_in_stmts(
                        red_body,
                        first_param,
                        &OracleReplacement::RandomFn("R".to_string()),
                        &mut f2,
                        false,
                        &mut has_res2,
                    );
                    if !has_res2 && !stmts_have_free_ident(&v2, first_param) {
                        variants.push(v2);
                    }
                    if variants.is_empty() {
                        return Err(format!(
                            "residual unsubstituted or escaping oracle parameter '{first_param}' in reduction body"
                        ));
                    }
                    return Ok(variants);
                }
            }
        }

        // Case 1b: Keyed oracle template (e.g. `F(__ch_k, x)` or `R(x)`) — find free query variable.
        let mut bound_in_setup = BTreeSet::new();
        for s in &setup_stmts {
            match &s.node {
                Stmt::Sample { pattern, .. } | Stmt::Assign { pattern, .. } => {
                    collect_syntax_pattern_idents(pattern, &mut bound_in_setup);
                }
                _ => {}
            }
        }
        let mut template_idents = BTreeSet::new();
        collect_syntax_expr_idents(&template.node, &mut template_idents);
        // Pick query variable: prefer `"x"`, else first free argument ident not bound in setup & not callee.
        let callee_name = match &template.node {
            Expr::Call { callee, .. } => match &callee.node {
                Expr::Ident(c) => Some(c.clone()),
                _ => None,
            },
            _ => None,
        };
        let query_var = if template_idents.contains("x") && !bound_in_setup.contains("x") {
            "x".to_string()
        } else {
            template_idents
                .into_iter()
                .find(|id| {
                    !bound_in_setup.contains(id)
                        && callee_name.as_deref() != Some(id.as_str())
                        && id != "g"
                        && id != "G"
                })
                .unwrap_or_else(|| "x".to_string())
        };

        let mut f1 = forbidden.clone();
        let mut has_res = false;
        let rewritten = rewrite_oracle_calls_in_stmts(
            red_body,
            first_param,
            &OracleReplacement::Template {
                query_var,
                template,
            },
            &mut f1,
            false,
            &mut has_res,
        );
        if has_res || stmts_have_free_ident(&rewritten, first_param) {
            return Err(format!(
                "residual unsubstituted or escaping oracle parameter '{first_param}' in reduction body"
            ));
        }
        let mut out = setup_stmts;
        out.extend(rewritten);
        return Ok(vec![out]);
    }

    // Mode 2: Challenge-value parameter passing (`reduction Red(ch) for DDH(G):`).
    let prefix_non_empty = !prefix_stmts.is_empty();
    let mut out = prefix_stmts;
    let mut subst: BTreeMap<String, Spanned<Expr>> = BTreeMap::new();

    // Support both single challenge tuple param `Red(ch)` and unpacked multi-param `Red(pk, c1, z)`.
    if red_params.len() > 1 {
        if let Expr::Tuple(elems) = &ret_expr.node {
            if elems.len() == red_params.len() {
                for (p, el) in red_params.iter().zip(elems.iter()) {
                    subst.insert(p.name.clone(), el.clone());
                }
            } else {
                subst.insert(first_param.to_string(), ret_expr.clone());
            }
        } else {
            subst.insert(first_param.to_string(), ret_expr.clone());
        }
    } else {
        subst.insert(first_param.to_string(), ret_expr.clone());
    }

    for s in red_body {
        // Direct tuple destructuring `(pk, c1, z) = ch` -> bind `pk -> e1`, `c1 -> e2`, `z -> e3` directly!
        if let Stmt::Assign {
            pattern: Pattern::Tuple(pats),
            value,
            ..
        } = &s.node
        {
            let expanded_rhs = subst_syntax_expr(value, &subst);
            if let Expr::Tuple(elems) = &expanded_rhs.node {
                if pats.len() == elems.len()
                    && pats
                        .iter()
                        .all(|p| matches!(p, Pattern::Ident(_) | Pattern::Wildcard))
                {
                    for (pat, el) in pats.iter().zip(elems.iter()) {
                        if let Pattern::Ident(name) = pat {
                            subst.insert(name.clone(), el.clone());
                        }
                    }
                    continue;
                }
            }
        }

        // Simple alias `t = ch` -> bind `t -> ret_expr` directly.
        if let Stmt::Assign {
            pattern: Pattern::Ident(name),
            value: Spanned {
                node: Expr::Ident(rhs_id),
                ..
            },
            ..
        } = &s.node
        {
            if rhs_id == first_param {
                if let Some(repl) = subst.get(first_param).cloned() {
                    subst.insert(name.clone(), repl);
                    continue;
                }
            }
        }

        let mut single = subst_syntax_stmts(std::slice::from_ref(s), &mut subst);
        out.append(&mut single);
    }

    // DS:EXT-GW5-196: Reject any residual free reference to a reduction parameter that looks
    // like an unsubstituted escaping oracle (e.g. `g = f; return g(1)` when `f` wasn't called directly).
    if red_params.len() == 1 && prefix_non_empty && stmts_have_free_ident(&out, first_param) {
        return Err(format!(
            "residual unsubstituted reduction parameter '{first_param}' in instantiated reduction body"
        ));
    }
    Ok(vec![out])
}


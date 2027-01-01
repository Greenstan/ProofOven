use crate::types::ReductionEndpointTraceIR;
use proofoven_syntax::{Spanned, Stmt};
use std::collections::{BTreeMap, BTreeSet};

use super::binder_canon::{GameEquivResult, canonical_binder_pair, normalize_sample_binders_for_rewrite};
use super::deep_crypto::DeepCryptoExpr;
use super::equiv_check::{check_adjacent_games_equiv_with_file_context, expr_has_invalid_empty_dist};
use super::file_context::FileLowerContext;
use super::inline_pure::inline_pure_fns_in_stmts;
use super::lift_impure::canonicalize_canon_stmts_with_params_and_budget;
use super::lower_stmt::lower_syntax_stmts;
use super::reduction_hop::equiv_result_to_endpoint_trace;
use super::to_crypto_stmts::lower_canon_stmts_rec;

/// Automatically check semantic equivalence of two adjacent `.oven` game ASTs by:
/// 1. Canonicalizing both game ASTs (alpha-renaming, dead pure assign elim, independent commuting, branch norm).
/// 2. Checking structural equality of canonicalized games / lowered `DeepCryptoExpr`s.
/// 3. Lowering to `CryptoLang` S-exprs and running `proofoven_rewrite::prove_equiv` + `replay_trace`.
fn expr_has_unknown_domain(expr: &DeepCryptoExpr) -> bool {
    let mut bound = BTreeSet::new();
    expr_has_unknown_domain_rec(expr, &mut bound)
}

fn expr_has_unknown_domain_rec(expr: &DeepCryptoExpr, bound: &mut BTreeSet<String>) -> bool {
    match expr {
        DeepCryptoExpr::Var(name) => {
            !bound.contains(name)
                && proofoven_rewrite::parse_var_type_tag(name).is_none()
                && proofoven_rewrite::parse_typed_literal(name).is_none()
                && proofoven_rewrite::parse_dist_token(name).is_none()
        }
        DeepCryptoExpr::Const(_) => false,
        DeepCryptoExpr::UnOp(_, e) => expr_has_unknown_domain_rec(e, bound),
        DeepCryptoExpr::BinOp(_, l, r) => {
            expr_has_unknown_domain_rec(l, bound) || expr_has_unknown_domain_rec(r, bound)
        }
        DeepCryptoExpr::LetBind(x, r, b) => {
            if expr_has_unknown_domain_rec(r, bound) {
                return true;
            }
            let inserted = bound.insert(x.clone());
            let res = expr_has_unknown_domain_rec(b, bound);
            if inserted {
                bound.remove(x);
            }
            res
        }
        DeepCryptoExpr::Sample(x, dist, b) => {
            if proofoven_rewrite::parse_dist_token(dist).is_none() {
                return true;
            }
            let inserted = bound.insert(x.clone());
            let res = expr_has_unknown_domain_rec(b, bound);
            if inserted {
                bound.remove(x);
            }
            res
        }
        DeepCryptoExpr::App(f, args) => {
            if f == "effect_bind" && args.len() == 3 {
                if expr_has_unknown_domain_rec(&args[1], bound) {
                    return true;
                }
                if let DeepCryptoExpr::Var(binder) = &args[0] {
                    let inserted = bound.insert(binder.clone());
                    let res = expr_has_unknown_domain_rec(&args[2], bound);
                    if inserted {
                        bound.remove(binder);
                    }
                    return res;
                }
                return expr_has_unknown_domain_rec(&args[2], bound);
            }
            args.iter().any(|a| expr_has_unknown_domain_rec(a, bound))
        }
    }
}

pub(super) fn classify_unchecked_reason(
    e1: &DeepCryptoExpr,
    e2: &DeepCryptoExpr,
    reason: &str,
) -> Option<String> {
    let lower = reason.to_ascii_lowercase();
    if lower.contains("failed to parse")
        || lower.contains("could not parse")
        || lower.contains("malformed opaque")
    {
        return Some(format!(
            "lowered game expression could not be parsed by CryptoLang ({reason}); treat as an unchecked lowering gap"
        ));
    }
    if expr_has_unknown_domain(e1) || expr_has_unknown_domain(e2) {
        return Some(format!(
            "a width or modulus is unknown/untyped, so the rewrite side condition cannot be checked ({reason})"
        ));
    }
    None
}

pub fn check_adjacent_games_equiv(
    g1: &[Spanned<Stmt>],
    g2: &[Spanned<Stmt>],
) -> GameEquivResult {
    check_adjacent_games_equiv_with_params(g1, &[], g2, &[])
}

/// Parameter-aware semantic equivalence checker (Spec 15 F2): treats all calls targeting
/// game parameters (`A.guess`, `A.first`, `A.second`, `A(...)`), oracle calls, and `<-` calls
/// as opaque side-effectful operations that are never CSE-merged, reordered, or dead-eliminated.
pub fn check_adjacent_games_equiv_with_params(
    g1: &[Spanned<Stmt>],
    p1: &[String],
    g2: &[Spanned<Stmt>],
    p2: &[String],
) -> GameEquivResult {
    let empty_types = BTreeMap::new();
    check_adjacent_games_equiv_with_context(g1, p1, &empty_types, g2, p2, &empty_types)
}

/// Align matching outer `Sample` binder names across `(e1, e2)` when `e1` and `e2`
/// have the same outer sampling distribution sequence (preventing `normalize_sample_binders_for_rewrite`
/// from picking `(k, r)` on `g^(a+b)` vs `(_c0, k)` on `g^a * g^b`).
fn rename_bound_sample_var(expr: &DeepCryptoExpr, old: &str, new_name: &str) -> DeepCryptoExpr {
    match expr {
        DeepCryptoExpr::Sample(v, d, b) if v == old => DeepCryptoExpr::Sample(
            new_name.to_string(),
            d.clone(),
            Box::new(b.subst_var(old, &DeepCryptoExpr::Var(new_name.to_string()))),
        ),
        DeepCryptoExpr::Sample(v, d, b) => DeepCryptoExpr::Sample(
            v.clone(),
            d.clone(),
            Box::new(rename_bound_sample_var(b, old, new_name)),
        ),
        other => other.clone(),
    }
}

fn align_outer_sample_binders(e1: &DeepCryptoExpr, e2: &DeepCryptoExpr) -> DeepCryptoExpr {
    match (e1, e2) {
        (
            DeepCryptoExpr::Sample(v1, d1, b1),
            DeepCryptoExpr::Sample(v2, d2, b2),
        ) if d1 == d2 => {
            if v1 == v2 {
                DeepCryptoExpr::Sample(
                    v2.clone(),
                    d2.clone(),
                    Box::new(align_outer_sample_binders(b1, b2)),
                )
            } else if !b2.has_any_var(v1) {
                let renamed_b2 = b2.subst_var(v2, &DeepCryptoExpr::Var(v1.clone()));
                DeepCryptoExpr::Sample(
                    v1.clone(),
                    d2.clone(),
                    Box::new(align_outer_sample_binders(b1, &renamed_b2)),
                )
            } else if !b2.has_free_var(v1) {
                let tmp = format!("__align_{v1}");
                if !b2.has_any_var(&tmp) {
                    let b2_renamed_bound = rename_bound_sample_var(b2, v1, &tmp);
                    if !b2_renamed_bound.has_any_var(v1) {
                        let b2_swapped =
                            b2_renamed_bound.subst_var(v2, &DeepCryptoExpr::Var(v1.clone()));
                        return DeepCryptoExpr::Sample(
                            v1.clone(),
                            d2.clone(),
                            Box::new(align_outer_sample_binders(b1, &b2_swapped)),
                        );
                    }
                }
                DeepCryptoExpr::Sample(
                    v2.clone(),
                    d2.clone(),
                    Box::new(align_outer_sample_binders(b1, b2)),
                )
            } else {
                DeepCryptoExpr::Sample(
                    v2.clone(),
                    d2.clone(),
                    Box::new(align_outer_sample_binders(b1, b2)),
                )
            }
        }
        _ => e2.clone(),
    }
}

/// Full context-aware equivalence checker carrying both effectful parameter/impure-fn names
/// (`AUD-PRV-21`) and declared game parameter type tags (`DEEP-KRN-12`, e.g. `m: Bits(256)`).
pub fn check_adjacent_games_equiv_with_context(
    g1: &[Spanned<Stmt>],
    p1: &[String],
    t1: &BTreeMap<String, String>,
    g2: &[Spanned<Stmt>],
    p2: &[String],
    t2: &BTreeMap<String, String>,
) -> GameEquivResult {
    let empty_groups = BTreeSet::new();
    check_adjacent_games_equiv_with_group_context(
        g1,
        p1,
        t1,
        &empty_groups,
        g2,
        p2,
        t2,
        &empty_groups,
    )
}

/// Full context-aware equivalence checker additionally carrying positively group-typed game
/// parameters (`G12`, e.g. `pk: G.Elem`, `h: GroupElem`).
#[allow(clippy::too_many_arguments)]
pub fn check_adjacent_games_equiv_with_group_context(
    g1: &[Spanned<Stmt>],
    p1: &[String],
    t1: &BTreeMap<String, String>,
    grp1: &BTreeSet<String>,
    g2: &[Spanned<Stmt>],
    p2: &[String],
    t2: &BTreeMap<String, String>,
    grp2: &BTreeSet<String>,
) -> GameEquivResult {
    let non_grp1: BTreeSet<String> = p1
        .iter()
        .filter(|p| !grp1.contains(*p))
        .cloned()
        .collect();
    let non_grp2: BTreeSet<String> = p2
        .iter()
        .filter(|p| !grp2.contains(*p))
        .cloned()
        .collect();
    let default_ctx = FileLowerContext::default();
    check_adjacent_games_equiv_with_file_context(
        g1,
        p1,
        t1,
        grp1,
        &non_grp1,
        g2,
        p2,
        t2,
        grp2,
        &non_grp2,
        &default_ctx,
    )
}

/// Full file-aware equivalence checker carrying effectful params/impure-fns, parameter type tags,
/// positive group params, explicit non-group params (`RT-GW1-6`), and file-level user function /
/// declared group algebra context (`RT-GW1-6`, `RT-GW1-7`).
#[allow(clippy::too_many_arguments)]
pub(super) fn prepare_adjacent_games_exprs(
    g1: &[Spanned<Stmt>],
    p1: &[String],
    t1: &BTreeMap<String, String>,
    grp1: &BTreeSet<String>,
    non_grp1: &BTreeSet<String>,
    g2: &[Spanned<Stmt>],
    p2: &[String],
    t2: &BTreeMap<String, String>,
    grp2: &BTreeSet<String>,
    non_grp2: &BTreeSet<String>,
    file_ctx: &FileLowerContext,
) -> (DeepCryptoExpr, DeepCryptoExpr, Option<String>) {
    let eff1: BTreeSet<String> = p1.iter().cloned().collect();
    let eff2: BTreeSet<String> = p2.iter().cloned().collect();
    // Opus:RT-5-3: Inline verified-pure, non-recursive straight-line helper functions before
    // canonicalization and lowering (respecting `effect_params` and local shadowing).
    let lowered1 = inline_pure_fns_in_stmts(&lower_syntax_stmts(g1), &file_ctx.pure_fn_defs, &eff1);
    let lowered2 = inline_pure_fns_in_stmts(&lower_syntax_stmts(g2), &file_ctx.pure_fn_defs, &eff2);
    let (c1, b1) = canonicalize_canon_stmts_with_params_and_budget(&lowered1, &eff1);
    let (c2, b2) = canonicalize_canon_stmts_with_params_and_budget(&lowered2, &eff2);
    let budget_reason = b1.reason.or(b2.reason);
    let mut ng1 = non_grp1.clone();
    ng1.extend(file_ctx.non_group_consts.iter().cloned());
    for p in p1 {
        if !grp1.contains(p) {
            ng1.insert(p.clone());
        }
    }
    let mut ng2 = non_grp2.clone();
    ng2.extend(file_ctx.non_group_consts.iter().cloned());
    for p in p2 {
        if !grp2.contains(p) {
            ng2.insert(p.clone());
        }
    }
    let raw1 = lower_canon_stmts_rec(&c1, &eff1, t1, grp1, &ng1, file_ctx);
    let raw2 = lower_canon_stmts_rec(&c2, &eff2, t2, grp2, &ng2, file_ctx);
    let (cb1, cb2) = canonical_binder_pair(&raw1, &raw2);
    let e1 = normalize_sample_binders_for_rewrite(&cb1);
    let e2_raw = normalize_sample_binders_for_rewrite(&cb2);
    let e2 = align_outer_sample_binders(&e1, &e2_raw);
    (e1, e2, budget_reason)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn check_adjacent_games_canon_identical_only(
    g1: &[Spanned<Stmt>],
    p1: &[String],
    t1: &BTreeMap<String, String>,
    grp1: &BTreeSet<String>,
    non_grp1: &BTreeSet<String>,
    g2: &[Spanned<Stmt>],
    p2: &[String],
    t2: &BTreeMap<String, String>,
    grp2: &BTreeSet<String>,
    non_grp2: &BTreeSet<String>,
    file_ctx: &FileLowerContext,
) -> Option<ReductionEndpointTraceIR> {
    let (e1, e2, budget_reason) = prepare_adjacent_games_exprs(
        g1, p1, t1, grp1, non_grp1, g2, p2, t2, grp2, non_grp2, file_ctx,
    );
    // Never equate games when lowering hit a budget cutoff (e.g., branch depth cutoff).
    if budget_reason.is_some() {
        return None;
    }
    // AUD-PRV-7: Never equate games containing an empty/invalid sampling distribution.
    if expr_has_invalid_empty_dist(&e1) || expr_has_invalid_empty_dist(&e2) {
        return None;
    }
    if e1 == e2 {
        equiv_result_to_endpoint_trace(GameEquivResult::CanonIdentical {
            lhs_expr: e1,
            rhs_expr: e2,
        })
        .ok()
    } else {
        None
    }
}


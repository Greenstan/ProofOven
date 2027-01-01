use std::collections::{BTreeMap, BTreeSet};

use super::canon_ir::{CanonExpr, CanonStmt};
use super::deep_crypto::{DeepCryptoBinOp, DeepCryptoConst, DeepCryptoExpr, DeepCryptoUnOp};
use super::file_context::FileLowerContext;
use super::lean_emit::normalize_canon_dist_env;
use super::to_crypto_expr::lower_canon_expr_to_crypto_expr_env;

pub(super) fn is_group_crypto_expr_with_vars(
    e: &DeepCryptoExpr,
    group_vars: &BTreeSet<String>,
    non_group_vars: &BTreeSet<String>,
    file_ctx: &FileLowerContext,
) -> bool {
    match e {
        DeepCryptoExpr::BinOp(
            DeepCryptoBinOp::Gexp | DeepCryptoBinOp::Gmul | DeepCryptoBinOp::Pairing,
            _,
            _,
        )
        | DeepCryptoExpr::UnOp(DeepCryptoUnOp::GrpInv, _)
        | DeepCryptoExpr::Const(DeepCryptoConst::Id) => true,
        DeepCryptoExpr::Var(v) => {
            if non_group_vars.contains(v) {
                return false;
            }
            if group_vars.contains(v) || v.contains("$grp$") {
                return true;
            }
            if let Some((base, field)) = v.split_once('.') {
                return matches!(
                    field,
                    "g" | "h" | "g1" | "g2" | "gen" | "generator" | "id" | "identity"
                ) && !non_group_vars.contains(base)
                    && file_ctx.is_group_algebra(base);
            }
            matches!(v.as_str(), "g" | "h" | "g1" | "g2")
        }
        DeepCryptoExpr::App(f, args) => match f.as_str() {
            // RT-GW1-6: Never classify arbitrary struct fields (`b.g` where `struct Box { g: Z(17) }`)
            // as group generators! Only classify `$field$<gen>` when the base is a declared group
            // algebra identifier (not a local/struct variable in `non_group_vars`).
            "$field$g"
            | "$field$h"
            | "$field$g1"
            | "$field$g2"
            | "$field$gen"
            | "$field$generator"
            | "$field$id"
            | "$field$identity" => {
                if args.len() != 1 {
                    return false;
                }
                matches!(
                    &args[0],
                    DeepCryptoExpr::Var(base)
                        if !non_group_vars.contains(base) && file_ctx.is_group_algebra(base)
                )
            }
            "pedersen_commit"
            | "elgamal_dec"
            | "elgamal_rerand"
            | "paillier_rerand"
            | "gm_rerand"
            | "agm_rep"
            | "agm_pair_check" => !file_ctx.is_user_defined_fn(f),
            _ => false,
        },
        _ => false,
    }
}

pub(super) fn deep_expr_size(e: &DeepCryptoExpr) -> usize {
    match e {
        DeepCryptoExpr::Var(_) | DeepCryptoExpr::Const(_) => 1,
        DeepCryptoExpr::UnOp(_, inner) => 1 + deep_expr_size(inner),
        DeepCryptoExpr::BinOp(_, l, r) => 1 + deep_expr_size(l) + deep_expr_size(r),
        DeepCryptoExpr::LetBind(_, r, b) => 1 + deep_expr_size(r) + deep_expr_size(b),
        DeepCryptoExpr::Sample(_, _, b) => 1 + deep_expr_size(b),
        DeepCryptoExpr::App(_, args) => 1 + args.iter().map(deep_expr_size).sum::<usize>(),
    }
}

pub(super) fn count_var_uses(e: &DeepCryptoExpr, var: &str) -> usize {
    match e {
        DeepCryptoExpr::Var(y) => usize::from(y == var),
        DeepCryptoExpr::Const(_) => 0,
        DeepCryptoExpr::UnOp(_, inner) => count_var_uses(inner, var),
        DeepCryptoExpr::BinOp(_, l, r) => count_var_uses(l, var) + count_var_uses(r, var),
        DeepCryptoExpr::LetBind(y, r, b) => {
            count_var_uses(r, var) + if y == var { 0 } else { count_var_uses(b, var) }
        }
        DeepCryptoExpr::Sample(y, _, b) => {
            if y == var {
                0
            } else {
                count_var_uses(b, var)
            }
        }
        DeepCryptoExpr::App(f, args) => {
            if f == "effect_bind" && args.len() == 3 {
                if let DeepCryptoExpr::Var(y) = &args[0] {
                    return count_var_uses(&args[1], var)
                        + if y == var {
                            0
                        } else {
                            count_var_uses(&args[2], var)
                        };
                }
            }
            args.iter().map(|a| count_var_uses(a, var)).sum()
        }
    }
}

pub(super) fn canon_int_lit(e: &CanonExpr) -> Option<u64> {
    match e {
        CanonExpr::Int(n) if *n > 0 => u64::try_from(*n).ok(),
        _ => None,
    }
}

/// Dedicated opaque loop-body lowering (`Kimi:RT-1-46`): never uses `$fallthrough$`, never
/// dead-inlines assignments, and never emits top-level `DeepCryptoExpr::Sample` nodes that
/// `rw_dead_sample_elim` could erase.
pub(super) fn lower_loop_body_to_crypto_expr(
    stmts: &[CanonStmt],
    var_types: &BTreeMap<String, String>,
    group_vars: &BTreeSet<String>,
    non_group_vars: &BTreeSet<String>,
    file_ctx: &FileLowerContext,
) -> DeepCryptoExpr {
    let Some((first, rest)) = stmts.split_first() else {
        return DeepCryptoExpr::App("$loop_end$".to_string(), Vec::new());
    };
    let tail_expr = |vt: &BTreeMap<String, String>,
                     gv: &BTreeSet<String>,
                     ngv: &BTreeSet<String>| {
        lower_loop_body_to_crypto_expr(rest, vt, gv, ngv, file_ctx)
    };
    match first {
        CanonStmt::Assign { var, rhs } => {
            let r = lower_canon_expr_to_crypto_expr_env(
                rhs,
                var_types,
                group_vars,
                non_group_vars,
                file_ctx,
            );
            let mut rest_env = var_types.clone();
            rest_env.remove(var);
            let mut rest_gv = group_vars.clone();
            let mut rest_ngv = non_group_vars.clone();
            rest_gv.remove(var);
            rest_ngv.insert(var.clone());
            DeepCryptoExpr::App(
                "$loop_assign$".to_string(),
                vec![DeepCryptoExpr::Var(var.clone()), r, tail_expr(&rest_env, &rest_gv, &rest_ngv)],
            )
        }
        CanonStmt::Sample { var, dist } => {
            let d = normalize_canon_dist_env(dist, var_types);
            let mut rest_env = var_types.clone();
            rest_env.remove(var);
            let mut rest_gv = group_vars.clone();
            let mut rest_ngv = non_group_vars.clone();
            rest_gv.remove(var);
            rest_ngv.insert(var.clone());
            DeepCryptoExpr::App(
                "$loop_sample$".to_string(),
                vec![
                    DeepCryptoExpr::Var(var.clone()),
                    DeepCryptoExpr::Const(DeepCryptoConst::Sym(d)),
                    tail_expr(&rest_env, &rest_gv, &rest_ngv),
                ],
            )
        }
        CanonStmt::Recv { var, source } => {
            let r = lower_canon_expr_to_crypto_expr_env(
                source,
                var_types,
                group_vars,
                non_group_vars,
                file_ctx,
            );
            let mut rest_env = var_types.clone();
            rest_env.remove(var);
            let mut rest_gv = group_vars.clone();
            let mut rest_ngv = non_group_vars.clone();
            rest_gv.remove(var);
            rest_ngv.insert(var.clone());
            DeepCryptoExpr::App(
                "$loop_recv$".to_string(),
                vec![DeepCryptoExpr::Var(var.clone()), r, tail_expr(&rest_env, &rest_gv, &rest_ngv)],
            )
        }
        CanonStmt::Return(e) => {
            let val = e
                .as_ref()
                .map(|x| {
                    lower_canon_expr_to_crypto_expr_env(
                        x,
                        var_types,
                        group_vars,
                        non_group_vars,
                        file_ctx,
                    )
                })
                .unwrap_or_else(|| DeepCryptoExpr::Var("$unit$".to_string()));
            DeepCryptoExpr::App("$loop_ret$".to_string(), vec![val])
        }
        CanonStmt::Verify { cond, abort_msg } => {
            let c = lower_canon_expr_to_crypto_expr_env(
                cond,
                var_types,
                group_vars,
                non_group_vars,
                file_ctx,
            );
            DeepCryptoExpr::App(
                "$loop_verify$".to_string(),
                vec![
                    c,
                    DeepCryptoExpr::Const(DeepCryptoConst::Sym(
                        abort_msg.clone().unwrap_or_default(),
                    )),
                    tail_expr(var_types, group_vars, non_group_vars),
                ],
            )
        }
        CanonStmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let c = lower_canon_expr_to_crypto_expr_env(
                cond,
                var_types,
                group_vars,
                non_group_vars,
                file_ctx,
            );
            let tb = lower_loop_body_to_crypto_expr(
                then_branch,
                var_types,
                group_vars,
                non_group_vars,
                file_ctx,
            );
            let eb = lower_loop_body_to_crypto_expr(
                else_branch,
                var_types,
                group_vars,
                non_group_vars,
                file_ctx,
            );
            DeepCryptoExpr::App(
                "$loop_if$".to_string(),
                vec![c, tb, eb, tail_expr(var_types, group_vars, non_group_vars)],
            )
        }
        CanonStmt::For { var, iter, body } => {
            let it = lower_canon_expr_to_crypto_expr_env(
                iter,
                var_types,
                group_vars,
                non_group_vars,
                file_ctx,
            );
            let mut inner_env = var_types.clone();
            inner_env.remove(var);
            let mut inner_gv = group_vars.clone();
            let mut inner_ngv = non_group_vars.clone();
            inner_gv.remove(var);
            inner_ngv.insert(var.clone());
            let bd = lower_loop_body_to_crypto_expr(body, &inner_env, &inner_gv, &inner_ngv, file_ctx);
            DeepCryptoExpr::App(
                "$opaque_for$".to_string(),
                vec![
                    DeepCryptoExpr::Var(var.clone()),
                    it,
                    bd,
                    tail_expr(&inner_env, &inner_gv, &inner_ngv),
                ],
            )
        }
        CanonStmt::While { cond, body, .. } => {
            let c = lower_canon_expr_to_crypto_expr_env(
                cond,
                var_types,
                group_vars,
                non_group_vars,
                file_ctx,
            );
            let bd = lower_loop_body_to_crypto_expr(
                body,
                var_types,
                group_vars,
                non_group_vars,
                file_ctx,
            );
            DeepCryptoExpr::App(
                "$opaque_while$".to_string(),
                vec![c, bd, tail_expr(var_types, group_vars, non_group_vars)],
            )
        }
        CanonStmt::Send { to, msg } => {
            let m = lower_canon_expr_to_crypto_expr_env(
                msg,
                var_types,
                group_vars,
                non_group_vars,
                file_ctx,
            );
            DeepCryptoExpr::App(
                "$loop_send$".to_string(),
                vec![
                    DeepCryptoExpr::Const(DeepCryptoConst::Sym(to.clone())),
                    m,
                    tail_expr(var_types, group_vars, non_group_vars),
                ],
            )
        }
        CanonStmt::LoopBarrier {
            var,
            prev_var,
            indexed,
            dep,
        } => {
            let prev_mapped = var_types
                .get(prev_var)
                .cloned()
                .unwrap_or_else(|| prev_var.clone());
            let d_dep = lower_canon_expr_to_crypto_expr_env(
                dep,
                var_types,
                group_vars,
                non_group_vars,
                file_ctx,
            );
            let mut rest_env = var_types.clone();
            rest_env.remove(var);
            let mut rest_gv = group_vars.clone();
            let mut rest_ngv = non_group_vars.clone();
            rest_gv.remove(var);
            rest_ngv.insert(var.clone());
            let head = if *indexed {
                "$loop_idx_barrier$"
            } else {
                "$loop_barrier$"
            };
            DeepCryptoExpr::App(
                head.to_string(),
                vec![
                    DeepCryptoExpr::Var(var.clone()),
                    DeepCryptoExpr::Var(prev_mapped),
                    d_dep,
                    tail_expr(&rest_env, &rest_gv, &rest_ngv),
                ],
            )
        }
        CanonStmt::EffectExpr(e) => {
            let ex = lower_canon_expr_to_crypto_expr_env(
                e,
                var_types,
                group_vars,
                non_group_vars,
                file_ctx,
            );
            DeepCryptoExpr::App(
                "$loop_seq$".to_string(),
                vec![ex, tail_expr(var_types, group_vars, non_group_vars)],
            )
        }
    }
}


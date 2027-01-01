use std::collections::{BTreeMap, BTreeSet};

use super::canon_ir::{CanonExpr, CanonStmt};
use super::deep_crypto::{DeepCryptoConst, DeepCryptoExpr};
use super::file_context::FileLowerContext;
use super::lean_emit::normalize_canon_dist_env;
use super::loops::{branch_definitely_returns, branch_may_return};
use super::mutation_check::{expr_calls_var, is_group_sample_dist, stmts_mutates_var};
use super::purity::is_pure_expr_with_params;
use super::to_crypto_expr::lower_canon_expr_to_crypto_expr_env;
use super::to_crypto_loop::{count_var_uses, deep_expr_size, is_group_crypto_expr_with_vars, lower_loop_body_to_crypto_expr};

/// Lower a canonicalized statement sequence directly into a nested deep `CryptoExpr` AST.
/// Pure `Assign` bindings that inline cleanly into a `Sample` body are substituted when
/// matching Lean `CryptoExpr` canonical rule patterns (e.g., `k <-$ BitVec; c = k ^ m; return c`
/// -> `.sample "k" "BitVec" (.binOp .xor (.var "k") (.var "m"))`), while effectful bindings
/// (`Recv` or effectful `Assign`) emit opaque `effect_bind` frames that are NEVER CSE'd,
/// reordered, or dead-code-eliminated.
pub fn lower_canon_stmts_to_crypto_expr(stmts: &[CanonStmt]) -> DeepCryptoExpr {
    let empty = BTreeSet::new();
    let types = BTreeMap::new();
    let default_ctx = FileLowerContext::default();
    lower_canon_stmts_rec(stmts, &empty, &types, &empty, &empty, &default_ctx)
}

pub fn lower_canon_stmts_to_crypto_expr_with_params(
    stmts: &[CanonStmt],
    effect_params: &BTreeSet<String>,
) -> DeepCryptoExpr {
    let types = BTreeMap::new();
    let empty = BTreeSet::new();
    let default_ctx = FileLowerContext::default();
    lower_canon_stmts_rec(stmts, effect_params, &types, &empty, &empty, &default_ctx)
}

pub(super) fn lower_canon_stmts_rec(
    stmts: &[CanonStmt],
    effect_params: &BTreeSet<String>,
    var_types: &BTreeMap<String, String>,
    group_vars: &BTreeSet<String>,
    non_group_vars: &BTreeSet<String>,
    file_ctx: &FileLowerContext,
) -> DeepCryptoExpr {
    let Some((first, rest)) = stmts.split_first() else {
        // W1-P2-23: Fall-through without explicit `return` must NEVER collapse to `Zero` (`return 0`).
        return DeepCryptoExpr::Var("$fallthrough$".to_string());
    };
    match first {
        CanonStmt::Return(e) => e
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
            .unwrap_or_else(|| DeepCryptoExpr::Var("$unit$".to_string())),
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
            // G12 (RT-GW1-3, RT-GW1-6): Forward domain propagation across assignments so group-typed
            // bindings (`h = g^a`, `pk = G.g ^ sk`, `c2 = m * g^r`) propagate positive group
            // typing into `rest`, while non-group bindings (`x = 2 % 17`, `h = 2 % 17`,
            // `b = Box { g: Z(17)(2) }`) explicitly shadow any default generator/algebra name
            // and stay non-group.
            let mut rest_group_vars = group_vars.clone();
            let mut rest_non_group_vars = non_group_vars.clone();
            if is_group_crypto_expr_with_vars(&r, group_vars, non_group_vars, file_ctx) {
                rest_group_vars.insert(var.clone());
                rest_non_group_vars.remove(var);
            } else {
                rest_group_vars.remove(var);
                rest_non_group_vars.insert(var.clone());
            }
            let b = lower_canon_stmts_rec(
                rest,
                effect_params,
                &rest_env,
                &rest_group_vars,
                &rest_non_group_vars,
                file_ctx,
            );
            if !is_pure_expr_with_params(rhs, effect_params)
                || stmts_mutates_var(rest, var)
                || matches!(rhs, CanonExpr::Lambda { .. })
                || expr_calls_var(&b, var)
            {
                // Spec 15 F2 + RT4-W1-02 + RT4-W1-03: Effectful calls, assignments mutated later
                // (including inside `match` arms via `CanonExpr::MatchArmAssign`), and local closures or
                // callable bindings MUST NEVER be silently dropped/inlined via `subst_var`!
                return DeepCryptoExpr::App(
                    "effect_bind".to_string(),
                    vec![DeepCryptoExpr::Var(var.clone()), r, b],
                );
            }
            // Inline single-use (or small bounded-use) pure local assignments so OTP/DDH/ElGamal
            // expressions lower directly to the canonical `CryptoExpr` form.
            let uses = count_var_uses(&b, var);
            if uses <= 1 || (uses <= 4 && deep_expr_size(&r) <= 8) {
                b.subst_var(var, &r)
            } else {
                DeepCryptoExpr::LetBind(var.clone(), Box::new(r), Box::new(b))
            }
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
            let mut rest_group_vars = group_vars.clone();
            let mut rest_non_group_vars = non_group_vars.clone();
            rest_group_vars.remove(var);
            rest_non_group_vars.insert(var.clone());
            let b = lower_canon_stmts_rec(
                rest,
                effect_params,
                &rest_env,
                &rest_group_vars,
                &rest_non_group_vars,
                file_ctx,
            );
            DeepCryptoExpr::App(
                "effect_bind".to_string(),
                vec![DeepCryptoExpr::Var(var.clone()), r, b],
            )
        }
        CanonStmt::Sample { var, dist } => {
            let dist_name = normalize_canon_dist_env(dist, var_types);
            let tagged_var = if let Some(domain) =
                proofoven_rewrite::parse_dist_token(&dist_name)
            {
                proofoven_rewrite::tag_var_name(var, domain)
            } else {
                var.clone()
            };
            let mut rest_env = var_types.clone();
            rest_env.insert(var.clone(), tagged_var.clone());
            let mut rest_group_vars = group_vars.clone();
            let mut rest_non_group_vars = non_group_vars.clone();
            if is_group_sample_dist(dist) {
                rest_group_vars.insert(tagged_var.clone());
                rest_non_group_vars.remove(&tagged_var);
                rest_group_vars.insert(var.clone());
                rest_non_group_vars.remove(var);
            } else {
                rest_group_vars.remove(&tagged_var);
                rest_non_group_vars.insert(tagged_var.clone());
                rest_group_vars.remove(var);
                rest_non_group_vars.insert(var.clone());
            }
            let b = lower_canon_stmts_rec(
                rest,
                effect_params,
                &rest_env,
                &rest_group_vars,
                &rest_non_group_vars,
                file_ctx,
            );
            DeepCryptoExpr::Sample(tagged_var, dist_name, Box::new(b))
        }
        CanonStmt::Verify { cond, .. } => {
            let c = lower_canon_expr_to_crypto_expr_env(
                cond,
                var_types,
                group_vars,
                non_group_vars,
                file_ctx,
            );
            let b = lower_canon_stmts_rec(
                rest,
                effect_params,
                var_types,
                group_vars,
                non_group_vars,
                file_ctx,
            );
            DeepCryptoExpr::App("verify".to_string(), vec![c, b])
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
            // W1-P2-23: Thread `rest` into any branch that does not definitely return so early
            // returns skip `rest` while fall-through branches execute `rest`.
            if !rest.is_empty()
                && (branch_may_return(then_branch) || branch_may_return(else_branch))
            {
                let t = if branch_definitely_returns(then_branch) {
                    lower_canon_stmts_rec(
                        then_branch,
                        effect_params,
                        var_types,
                        group_vars,
                        non_group_vars,
                        file_ctx,
                    )
                } else {
                    let mut tb = then_branch.clone();
                    tb.extend_from_slice(rest);
                    lower_canon_stmts_rec(
                        &tb,
                        effect_params,
                        var_types,
                        group_vars,
                        non_group_vars,
                        file_ctx,
                    )
                };
                let e = if branch_definitely_returns(else_branch) {
                    lower_canon_stmts_rec(
                        else_branch,
                        effect_params,
                        var_types,
                        group_vars,
                        non_group_vars,
                        file_ctx,
                    )
                } else {
                    let mut eb = else_branch.clone();
                    eb.extend_from_slice(rest);
                    lower_canon_stmts_rec(
                        &eb,
                        effect_params,
                        var_types,
                        group_vars,
                        non_group_vars,
                        file_ctx,
                    )
                };
                return DeepCryptoExpr::App("ite".to_string(), vec![c, t, e]);
            }
            let t = lower_canon_stmts_rec(
                then_branch,
                effect_params,
                var_types,
                group_vars,
                non_group_vars,
                file_ctx,
            );
            let e = lower_canon_stmts_rec(
                else_branch,
                effect_params,
                var_types,
                group_vars,
                non_group_vars,
                file_ctx,
            );
            let branch_expr = DeepCryptoExpr::App("ite".to_string(), vec![c, t, e]);
            if rest.is_empty() {
                branch_expr
            } else {
                DeepCryptoExpr::App(
                    "seq".to_string(),
                    vec![
                        branch_expr,
                        lower_canon_stmts_rec(
                            rest,
                            effect_params,
                            var_types,
                            group_vars,
                            non_group_vars,
                            file_ctx,
                        ),
                    ],
                )
            }
        }
        CanonStmt::For { var, iter, body } => {
            // Kimi:RT-1-46: NEVER lower loop bodies against `$fallthrough$` or emit top-level
            // `DeepCryptoExpr::Sample` nodes inside loops where dead-sample elimination could drop them!
            let it = lower_canon_expr_to_crypto_expr_env(
                iter,
                var_types,
                group_vars,
                non_group_vars,
                file_ctx,
            );
            let mut body_env = var_types.clone();
            body_env.remove(var);
            let mut body_group_vars = group_vars.clone();
            let mut body_non_group_vars = non_group_vars.clone();
            body_group_vars.remove(var);
            body_non_group_vars.insert(var.clone());
            let bd = lower_loop_body_to_crypto_expr(
                body,
                &body_env,
                &body_group_vars,
                &body_non_group_vars,
                file_ctx,
            );
            let loop_expr = DeepCryptoExpr::App(
                "$opaque_for$".to_string(),
                vec![DeepCryptoExpr::Var(var.clone()), it, bd],
            );
            if rest.is_empty() {
                loop_expr
            } else {
                let mut rest_env = var_types.clone();
                rest_env.remove(var);
                let mut rest_group_vars = group_vars.clone();
                let mut rest_non_group_vars = non_group_vars.clone();
                rest_group_vars.remove(var);
                rest_non_group_vars.insert(var.clone());
                DeepCryptoExpr::App(
                    "seq".to_string(),
                    vec![
                        loop_expr,
                        lower_canon_stmts_rec(
                            rest,
                            effect_params,
                            &rest_env,
                            &rest_group_vars,
                            &rest_non_group_vars,
                            file_ctx,
                        ),
                    ],
                )
            }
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
            let loop_expr = DeepCryptoExpr::App("$opaque_while$".to_string(), vec![c, bd]);
            if rest.is_empty() {
                loop_expr
            } else {
                DeepCryptoExpr::App(
                    "seq".to_string(),
                    vec![
                        loop_expr,
                        lower_canon_stmts_rec(
                            rest,
                            effect_params,
                            var_types,
                            group_vars,
                            non_group_vars,
                            file_ctx,
                        ),
                    ],
                )
            }
        }
        CanonStmt::Send { to, msg } => {
            let m = lower_canon_expr_to_crypto_expr_env(
                msg,
                var_types,
                group_vars,
                non_group_vars,
                file_ctx,
            );
            let send_expr = DeepCryptoExpr::App(
                "send".to_string(),
                vec![DeepCryptoExpr::Const(DeepCryptoConst::Sym(to.clone())), m],
            );
            if rest.is_empty() {
                send_expr
            } else {
                DeepCryptoExpr::App(
                    "seq".to_string(),
                    vec![
                        send_expr,
                        lower_canon_stmts_rec(
                            rest,
                            effect_params,
                            var_types,
                            group_vars,
                            non_group_vars,
                            file_ctx,
                        ),
                    ],
                )
            }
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
            let mut rest_group_vars = group_vars.clone();
            let mut rest_non_group_vars = non_group_vars.clone();
            rest_group_vars.remove(var);
            rest_non_group_vars.insert(var.clone());
            let b = lower_canon_stmts_rec(
                rest,
                effect_params,
                &rest_env,
                &rest_group_vars,
                &rest_non_group_vars,
                file_ctx,
            );
            let head = if *indexed {
                "$loop_idx_barrier$"
            } else {
                "$loop_barrier$"
            };
            let barrier_expr = DeepCryptoExpr::App(
                head.to_string(),
                vec![DeepCryptoExpr::Var(prev_mapped), d_dep],
            );
            DeepCryptoExpr::App(
                "effect_bind".to_string(),
                vec![DeepCryptoExpr::Var(var.clone()), barrier_expr, b],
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
            if rest.is_empty() {
                ex
            } else {
                DeepCryptoExpr::App(
                    "seq".to_string(),
                    vec![
                        ex,
                        lower_canon_stmts_rec(
                            rest,
                            effect_params,
                            var_types,
                            group_vars,
                            non_group_vars,
                            file_ctx,
                        ),
                    ],
                )
            }
        }
    }
}


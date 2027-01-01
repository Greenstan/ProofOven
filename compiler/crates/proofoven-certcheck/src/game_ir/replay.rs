use super::inline::inline_oracle_at;
use super::kp_provenance::contains_kp_tag;
use super::limits::validate_game_limits;
use super::subst::{rename_var_in_game, subst_single_expr, subst_var_in_stmts};
use super::types::{GameIr, GameStmt, PrhlStep, MAX_LOOP_UNROLL};
use super::vars::{
    expr_free_vars, expr_preserves_domain, game_all_vars, stmt_reads, stmt_writes,
    stmts_has_opaque_env_effect, stmts_reads, stmts_writes, var_is_locally_bound_in_stmts,
};
use crate::cert::CheckLimits;
use crate::crypto_expr::{replay_crypto_expr_steps, validate_expr_limits, CryptoConst, CryptoExpr};

/// Apply a single verified `PrhlStep` to `g` under deterministic `CheckLimits`.
pub fn apply_prhl_step(
    g: &GameIr,
    step: &PrhlStep,
    limits: &CheckLimits,
) -> Result<GameIr, String> {
    let next = match step {
        PrhlStep::AlphaRename { old_var, new_var } => {
            if old_var.trim().is_empty() || new_var.trim().is_empty() {
                return Err("AlphaRename variable names must be non-empty".to_string());
            }
            if old_var == new_var {
                return Err("AlphaRename old_var and new_var must differ".to_string());
            }
            if g.params.iter().any(|p| p == old_var) {
                return Err(format!(
                    "AlphaRename cannot rename game parameter `{old_var}`"
                ));
            }
            // R4-PRV-03: `old_var` must be locally bound in `g.stmts` before any read
            // (prevents renaming ambient/free variables like `secret` to `public_zero`).
            if !var_is_locally_bound_in_stmts(&g.stmts, old_var) {
                return Err(format!(
                    "AlphaRename rejected: `{old_var}` is not locally bound in game `{}`",
                    g.name
                ));
            }
            // RT2-2-1 / RT-2-2 / RT-2-3: Cannot rename any local when an opaque `OracleCall`
            // or `AdvCall` is present (both receive full `GameEnv`).
            if stmts_has_opaque_env_effect(&g.stmts) {
                return Err(format!(
                    "AlphaRename rejected: game `{}` contains an opaque OracleCall/AdvCall that receives full GameEnv",
                    g.name
                ));
            }
            // RT3-2-1: Cannot forge or break `$kp$` key-pair provenance via AlphaRename.
            if contains_kp_tag(old_var) || contains_kp_tag(new_var) {
                return Err(format!(
                    "AlphaRename rejected: cannot rename `$kp$`-tagged identifier (`{old_var}` -> `{new_var}`)"
                ));
            }
            if game_all_vars(g).contains(new_var.as_str()) {
                return Err(format!(
                    "AlphaRename target `{new_var}` already occurs in game `{}` (variable capture)",
                    g.name
                ));
            }
            rename_var_in_game(g, old_var, new_var)
        }

        PrhlStep::DeadAssignElim { stmt_idx } => {
            let Some(stmt) = g.stmts.get(*stmt_idx) else {
                return Err(format!(
                    "DeadAssignElim stmt_idx {} out of bounds (len {})",
                    stmt_idx,
                    g.stmts.len()
                ));
            };
            let var = match stmt {
                GameStmt::Assign { var, .. } | GameStmt::Sample { var, .. } => var,
                _ => {
                    return Err(format!(
                        "DeadAssignElim at stmt_idx {} requires Assign or Sample",
                        stmt_idx
                    ));
                }
            };
            let rest = &g.stmts[*stmt_idx + 1..];
            if stmts_reads(rest).contains(var.as_str()) || stmts_has_opaque_env_effect(rest) {
                return Err(format!(
                    "DeadAssignElim rejected: variable `{var}` is still observable after stmt_idx {stmt_idx}"
                ));
            }
            let mut new_stmts = Vec::with_capacity(g.stmts.len().saturating_sub(1));
            new_stmts.extend_from_slice(&g.stmts[..*stmt_idx]);
            new_stmts.extend_from_slice(rest);
            GameIr {
                name: g.name.clone(),
                params: g.params.clone(),
                private_state: g.private_state.clone(),
                stmts: new_stmts,
            }
        }

        PrhlStep::SwapIndependent { stmt_idx } => {
            let Some(next_idx) = stmt_idx.checked_add(1) else {
                return Err(format!(
                    "SwapIndependent stmt_idx {} overflows usize",
                    stmt_idx
                ));
            };
            let (Some(s1), Some(s2)) = (g.stmts.get(*stmt_idx), g.stmts.get(next_idx)) else {
                return Err(format!(
                    "SwapIndependent stmt_idx {} requires stmt_idx + 1 < len {}",
                    stmt_idx,
                    g.stmts.len()
                ));
            };
            let is_assign_or_sample =
                |s: &GameStmt| matches!(s, GameStmt::Assign { .. } | GameStmt::Sample { .. });
            if !is_assign_or_sample(s1) || !is_assign_or_sample(s2) {
                return Err(format!(
                    "SwapIndependent at stmt_idx {} requires two adjacent Assign/Sample statements",
                    stmt_idx
                ));
            }
            let r1 = stmt_reads(s1);
            let w1 = stmt_writes(s1);
            let r2 = stmt_reads(s2);
            let w2 = stmt_writes(s2);
            if !w1.is_disjoint(&r2) || !w1.is_disjoint(&w2) || !w2.is_disjoint(&r1) {
                return Err(format!(
                    "SwapIndependent at stmt_idx {} failed data-dependence check",
                    stmt_idx
                ));
            }
            let mut new_stmts = g.stmts.clone();
            new_stmts.swap(*stmt_idx, next_idx);
            GameIr {
                name: g.name.clone(),
                params: g.params.clone(),
                private_state: g.private_state.clone(),
                stmts: new_stmts,
            }
        }

        PrhlStep::BijectiveSample {
            stmt_idx,
            var,
            param_var,
            fwd_expr,
            inv_expr,
            fwd_inv_steps,
            inv_fwd_steps,
        } => {
            if var.trim().is_empty() || param_var.trim().is_empty() {
                return Err("BijectiveSample var and param_var must be non-empty".to_string());
            }
            if fwd_inv_steps.len() > limits.max_hops || inv_fwd_steps.len() > limits.max_hops {
                return Err("BijectiveSample rewrite steps exceed max_hops".to_string());
            }
            let Some(stmt) = g.stmts.get(*stmt_idx) else {
                return Err(format!(
                    "BijectiveSample stmt_idx {} out of bounds (len {})",
                    stmt_idx,
                    g.stmts.len()
                ));
            };
            let GameStmt::Sample { var: v, domain } = stmt else {
                return Err(format!(
                    "BijectiveSample at stmt_idx {} requires a Sample statement",
                    stmt_idx
                ));
            };
            if v != var {
                return Err(format!(
                    "BijectiveSample var `{var}` does not match sampled variable `{v}`"
                ));
            }
            if !domain.is_valid() {
                return Err(format!(
                    "BijectiveSample sampled domain {:?} is invalid",
                    domain
                ));
            }

            let prefix = &g.stmts[..*stmt_idx];
            let rest = &g.stmts[*stmt_idx + 1..];
            if !expr_preserves_domain(prefix, domain, param_var, fwd_expr) {
                return Err(format!(
                    "BijectiveSample fwd_expr does not preserve sampled domain {:?} (`R2-LEAN-05`)",
                    domain
                ));
            }
            let rest_writes = stmts_writes(rest);
            if rest_writes.contains(var.as_str()) {
                return Err(format!(
                    "BijectiveSample variable `{var}` is overwritten after stmt_idx {stmt_idx}"
                ));
            }
            if stmts_has_opaque_env_effect(rest) {
                return Err(format!(
                    "BijectiveSample rejected: opaque OracleCall/AdvCall in tail can observe or overwrite `{var}` or bijection parameters"
                ));
            }

            let fwd_free = expr_free_vars(fwd_expr);
            let inv_free = expr_free_vars(inv_expr);
            for fv in fwd_free.union(&inv_free) {
                if fv == param_var {
                    continue;
                }
                if fv == var {
                    return Err(format!(
                        "BijectiveSample bijection expression illegally references sampled var `{var}` directly"
                    ));
                }
                if rest_writes.contains(fv.as_str()) {
                    return Err(format!(
                        "BijectiveSample parameter `{fv}` is mutated after stmt_idx {stmt_idx}"
                    ));
                }
            }

            validate_expr_limits(fwd_expr, limits.max_expr_depth, limits.max_expr_nodes)
                .map_err(|e| format!("BijectiveSample fwd_expr: {e}"))?;
            validate_expr_limits(inv_expr, limits.max_expr_depth, limits.max_expr_nodes)
                .map_err(|e| format!("BijectiveSample inv_expr: {e}"))?;

            let target_param = CryptoExpr::Var(param_var.clone());
            let fwd_of_inv = subst_single_expr(fwd_expr, param_var, inv_expr);
            replay_crypto_expr_steps(
                &fwd_of_inv,
                &target_param,
                fwd_inv_steps,
                limits.max_expr_depth,
                limits.max_expr_nodes,
            )
            .map_err(|e| format!("BijectiveSample fwd(inv(x)) == x check failed: {e}"))?;

            let inv_of_fwd = subst_single_expr(inv_expr, param_var, fwd_expr);
            replay_crypto_expr_steps(
                &inv_of_fwd,
                &target_param,
                inv_fwd_steps,
                limits.max_expr_depth,
                limits.max_expr_nodes,
            )
            .map_err(|e| format!("BijectiveSample inv(fwd(x)) == x check failed: {e}"))?;

            let replacement = subst_single_expr(fwd_expr, param_var, &CryptoExpr::Var(var.clone()));
            let new_rest = subst_var_in_stmts(rest, var, &replacement);
            let mut new_stmts = Vec::with_capacity(g.stmts.len());
            new_stmts.extend_from_slice(&g.stmts[..=*stmt_idx]);
            new_stmts.extend(new_rest);
            GameIr {
                name: g.name.clone(),
                params: g.params.clone(),
                private_state: g.private_state.clone(),
                stmts: new_stmts,
            }
        }

        PrhlStep::ExprRewriteAt {
            stmt_idx,
            expected_rhs,
            steps,
        } => {
            if steps.len() > limits.max_hops {
                return Err("ExprRewriteAt steps exceed max_hops".to_string());
            }
            let Some(stmt) = g.stmts.get(*stmt_idx) else {
                return Err(format!(
                    "ExprRewriteAt stmt_idx {} out of bounds (len {})",
                    stmt_idx,
                    g.stmts.len()
                ));
            };
            let new_stmt = match stmt {
                GameStmt::Assign { var, expr } => {
                    replay_crypto_expr_steps(
                        expr,
                        expected_rhs,
                        steps,
                        limits.max_expr_depth,
                        limits.max_expr_nodes,
                    )
                    .map_err(|e| format!("ExprRewriteAt stmt_idx {stmt_idx} Assign failed: {e}"))?;
                    GameStmt::Assign {
                        var: var.clone(),
                        expr: expected_rhs.clone(),
                    }
                }
                GameStmt::Return { expr } => {
                    replay_crypto_expr_steps(
                        expr,
                        expected_rhs,
                        steps,
                        limits.max_expr_depth,
                        limits.max_expr_nodes,
                    )
                    .map_err(|e| format!("ExprRewriteAt stmt_idx {stmt_idx} Return failed: {e}"))?;
                    GameStmt::Return {
                        expr: expected_rhs.clone(),
                    }
                }
                GameStmt::If {
                    cond,
                    then_stmts,
                    else_stmts,
                } => {
                    replay_crypto_expr_steps(
                        cond,
                        expected_rhs,
                        steps,
                        limits.max_expr_depth,
                        limits.max_expr_nodes,
                    )
                    .map_err(|e| format!("ExprRewriteAt stmt_idx {stmt_idx} If cond failed: {e}"))?;
                    GameStmt::If {
                        cond: expected_rhs.clone(),
                        then_stmts: then_stmts.clone(),
                        else_stmts: else_stmts.clone(),
                    }
                }
                _ => {
                    return Err(format!(
                        "ExprRewriteAt at stmt_idx {} requires Assign, Return, or If",
                        stmt_idx
                    ));
                }
            };
            let mut new_stmts = g.stmts.clone();
            new_stmts[*stmt_idx] = new_stmt;
            GameIr {
                name: g.name.clone(),
                params: g.params.clone(),
                private_state: g.private_state.clone(),
                stmts: new_stmts,
            }
        }

        PrhlStep::InlineCall { stmt_idx, callee } => {
            validate_game_limits(callee, limits)?;
            let mut caller_protected = g.private_state.clone();
            for p in &g.params {
                if !caller_protected.contains(p) {
                    caller_protected.push(p.clone());
                }
            }
            for pv in &callee.private_state {
                if g.params.contains(pv) {
                    return Err(format!(
                        "private_state_leak: callee `{}` private variable `{}` collides with game param",
                        callee.name, pv
                    ));
                }
            }
            let new_stmts = inline_oracle_at(&g.stmts, *stmt_idx, callee, &caller_protected)?;
            let mut private_state = g.private_state.clone();
            private_state.extend(callee.private_state.iter().cloned());
            GameIr {
                name: g.name.clone(),
                params: g.params.clone(),
                private_state,
                stmts: new_stmts,
            }
        }

        PrhlStep::LoopUnroll { stmt_idx } => {
            let Some(stmt) = g.stmts.get(*stmt_idx) else {
                return Err(format!(
                    "LoopUnroll stmt_idx {} out of bounds (len {})",
                    stmt_idx,
                    g.stmts.len()
                ));
            };
            let GameStmt::Loop {
                bound_expr,
                bound_val,
                idx_var,
                body,
            } = stmt
            else {
                return Err(format!(
                    "LoopUnroll at stmt_idx {} requires a Loop statement",
                    stmt_idx
                ));
            };
            if *bound_val == 0 || *bound_val > MAX_LOOP_UNROLL {
                return Err(format!(
                    "LoopUnroll bound_val {} must be in 1..={}",
                    bound_val, MAX_LOOP_UNROLL
                ));
            }
            if idx_var.trim().is_empty() {
                return Err("LoopUnroll requires non-empty idx_var".to_string());
            }
            // RT3-2-2: Require exact canonical decimal agreement between `bound_expr` and `bound_val`.
            if bound_expr.trim() != bound_val.to_string() {
                return Err(format!(
                    "LoopUnroll rejected: bound_expr `{bound_expr}` does not match canonical bound_val `{bound_val}`"
                ));
            }
            // R4-PRV-04 / R2-LEAN-05 / RT2-2-1: Reject unrolling if the loop body writes `idx_var`
            // (including inside `If` branches or `SetFlag`), if `idx_var` is read after the loop,
            // or if `idx_var` is observable via `OracleCall` (as `private_state`) or `AdvCall`.
            let tail = &g.stmts[*stmt_idx + 1..];
            if stmts_writes(body).contains(idx_var.as_str()) {
                return Err(format!(
                    "LoopUnroll rejected: loop body mutates index variable `{idx_var}`"
                ));
            }
            if stmts_reads(tail).contains(idx_var.as_str()) {
                return Err(format!(
                    "LoopUnroll rejected: loop index `{idx_var}` is read after the loop"
                ));
            }
            if stmts_has_opaque_env_effect(body) || stmts_has_opaque_env_effect(tail) {
                return Err(format!(
                    "LoopUnroll rejected: loop index `{idx_var}` is observable via OracleCall/AdvCall"
                ));
            }

            let mut unrolled = Vec::new();
            for i in 0..*bound_val {
                let iter_stmts =
                    subst_var_in_stmts(body, idx_var, &CryptoExpr::Const(CryptoConst::Nat(i)));
                unrolled.extend(iter_stmts);
            }

            let mut new_stmts = Vec::with_capacity(g.stmts.len() + unrolled.len());
            new_stmts.extend_from_slice(&g.stmts[..*stmt_idx]);
            new_stmts.extend(unrolled);
            new_stmts.extend_from_slice(&g.stmts[*stmt_idx + 1..]);
            GameIr {
                name: g.name.clone(),
                params: g.params.clone(),
                private_state: g.private_state.clone(),
                stmts: new_stmts,
            }
        }

        PrhlStep::BranchCollapse { stmt_idx } => {
            let Some(stmt) = g.stmts.get(*stmt_idx) else {
                return Err(format!(
                    "BranchCollapse stmt_idx {} out of bounds (len {})",
                    stmt_idx,
                    g.stmts.len()
                ));
            };
            let GameStmt::If {
                cond,
                then_stmts,
                else_stmts,
            } = stmt
            else {
                return Err(format!(
                    "BranchCollapse at stmt_idx {} requires an If statement",
                    stmt_idx
                ));
            };
            let chosen: &[GameStmt] = if *cond == CryptoExpr::Const(CryptoConst::One) {
                then_stmts
            } else if *cond == CryptoExpr::Const(CryptoConst::Zero) {
                else_stmts
            } else if then_stmts == else_stmts {
                then_stmts
            } else {
                return Err(format!(
                    "BranchCollapse at stmt_idx {} requires cond One/Zero or identical branches",
                    stmt_idx
                ));
            };
            let mut new_stmts = Vec::with_capacity(g.stmts.len() + chosen.len());
            new_stmts.extend_from_slice(&g.stmts[..*stmt_idx]);
            new_stmts.extend_from_slice(chosen);
            new_stmts.extend_from_slice(&g.stmts[*stmt_idx + 1..]);
            GameIr {
                name: g.name.clone(),
                params: g.params.clone(),
                private_state: g.private_state.clone(),
                stmts: new_stmts,
            }
        }
    };

    validate_game_limits(&next, limits)?;
    Ok(next)
}

/// Replay a sequence of `PrhlStep`s from `g_from` to `g_to` under `limits`.
/// Succeeds iff every step is valid and final `params` and `stmts` equal `g_to`.
pub fn replay_prhl_steps(
    g_from: &GameIr,
    g_to: &GameIr,
    steps: &[PrhlStep],
    limits: &CheckLimits,
) -> Result<(), String> {
    if steps.len() > limits.max_hops {
        return Err(format!(
            "pRHL step count {} exceeds max_hops {}",
            steps.len(),
            limits.max_hops
        ));
    }
    validate_game_limits(g_from, limits)?;
    validate_game_limits(g_to, limits)?;

    let mut cur = g_from.clone();
    for (idx, step) in steps.iter().enumerate() {
        cur = apply_prhl_step(&cur, step, limits)
            .map_err(|e| format!("pRHL step {idx}: {e}"))?;
    }

    if cur.params == g_to.params
        && cur.private_state == g_to.private_state
        && cur.stmts == g_to.stmts
    {
        Ok(())
    } else {
        Err(format!(
            "pRHL replay mismatch: final game does not match target `{}` (params, private_state, and stmts must match)",
            g_to.name
        ))
    }
}

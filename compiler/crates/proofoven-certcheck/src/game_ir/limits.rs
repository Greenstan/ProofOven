use super::kp_provenance::{
    check_kp_provenance_stmts, contains_kp_tag, kp_id_of_var, valid_kp_assign,
};
use super::types::{is_valid_loop_bound, GameIr, GameStmt};
use crate::cert::CheckLimits;
use crate::crypto_expr::{validate_expr_limits, CryptoExpr, CryptoUnOp};
use std::collections::{BTreeMap, BTreeSet};

/// Iteratively validate resource limits (nesting depth, total statements, non-blank/distinct
/// `params` and `private_state`, sampling domains, and all embedded `CryptoExpr` limits) on a
/// `GameIr`, mirroring `GameIr.isValid` 1-to-1 (`RT2-2-2`).
pub fn validate_game_limits(g: &GameIr, limits: &CheckLimits) -> Result<(), String> {
    let mut seen_params = BTreeSet::new();
    for p in &g.params {
        if p.trim().is_empty() {
            return Err(format!("game `{}` has empty param identifier", g.name));
        }
        if contains_kp_tag(p) {
            return Err(format!(
                "game `{}` param `{p}` cannot carry `$kp$` key-pair provenance tag",
                g.name
            ));
        }
        if !seen_params.insert(p.as_str()) {
            return Err(format!("game `{}` has duplicate param `{p}`", g.name));
        }
    }
    let mut seen_priv = BTreeSet::new();
    for pv in &g.private_state {
        if pv.trim().is_empty() {
            return Err(format!(
                "game `{}` has empty private_state identifier",
                g.name
            ));
        }
        if contains_kp_tag(pv) {
            return Err(format!(
                "game `{}` private_state `{pv}` cannot carry `$kp$` key-pair provenance tag",
                g.name
            ));
        }
        if !seen_priv.insert(pv.as_str()) {
            return Err(format!(
                "game `{}` has duplicate private_state `{pv}`",
                g.name
            ));
        }
    }

    let mut stack: Vec<(&[GameStmt], usize)> = vec![(&g.stmts, 1)];
    let mut total_stmts: usize = 0;
    let mut kp_keygens: BTreeMap<&str, &CryptoExpr> = BTreeMap::new();

    while let Some((stmts, depth)) = stack.pop() {
        if depth > limits.max_expr_depth {
            return Err(format!(
                "game `{}` statement nesting depth {} exceeds limit {}",
                g.name, depth, limits.max_expr_depth
            ));
        }
        for stmt in stmts {
            total_stmts = total_stmts.saturating_add(1);
            if total_stmts > limits.max_expr_nodes {
                return Err(format!(
                    "game `{}` statement count {} exceeds limit {}",
                    g.name, total_stmts, limits.max_expr_nodes
                ));
            }
            match stmt {
                GameStmt::Assign { var, expr } => {
                    if var.trim().is_empty() {
                        return Err(format!("game `{}` has empty Assign var", g.name));
                    }
                    if !valid_kp_assign(var, expr) {
                        return Err(format!(
                            "game `{}` illegally assigns `$kp$`-tagged variable `{var}` without canonical keygen projection",
                            g.name
                        ));
                    }
                    if let Some(kp_id) = kp_id_of_var(var) {
                        if let CryptoExpr::UnOp(
                            CryptoUnOp::ProjFst | CryptoUnOp::ProjSnd,
                            app_expr,
                        ) = expr
                        {
                            if let Some(prev) = kp_keygens.insert(kp_id, app_expr.as_ref()) {
                                if prev != app_expr.as_ref() {
                                    return Err(format!(
                                        "game `{}` has conflicting keygen expressions for `$kp${kp_id}`",
                                        g.name
                                    ));
                                }
                            }
                        }
                    }
                    validate_expr_limits(expr, limits.max_expr_depth, limits.max_expr_nodes)
                        .map_err(|e| format!("game `{}` Assign expr: {e}", g.name))?;
                }
                GameStmt::Sample { var, domain } => {
                    if var.trim().is_empty() {
                        return Err(format!("game `{}` has empty Sample var", g.name));
                    }
                    if contains_kp_tag(var) {
                        return Err(format!(
                            "game `{}` illegally samples into `$kp$`-tagged variable `{var}`",
                            g.name
                        ));
                    }
                    if !domain.is_valid() {
                        return Err(format!(
                            "game `{}` has invalid Sample domain {:?}",
                            g.name, domain
                        ));
                    }
                }
                GameStmt::If {
                    cond,
                    then_stmts,
                    else_stmts,
                } => {
                    validate_expr_limits(cond, limits.max_expr_depth, limits.max_expr_nodes)
                        .map_err(|e| format!("game `{}` If cond: {e}", g.name))?;
                    stack.push((else_stmts, depth + 1));
                    stack.push((then_stmts, depth + 1));
                }
                GameStmt::Loop {
                    bound_expr,
                    bound_val,
                    idx_var,
                    body,
                } => {
                    if idx_var.trim().is_empty() {
                        return Err(format!("game `{}` has empty Loop idx_var", g.name));
                    }
                    if contains_kp_tag(idx_var) {
                        return Err(format!(
                            "game `{}` illegally uses `$kp$`-tagged variable `{idx_var}` as Loop idx_var",
                            g.name
                        ));
                    }
                    if !is_valid_loop_bound(bound_expr, *bound_val) {
                        return Err(format!(
                            "game `{}` has invalid or mismatched Loop bound_expr `{bound_expr}` vs bound_val `{bound_val}`",
                            g.name
                        ));
                    }
                    stack.push((body, depth + 1));
                }
                GameStmt::OracleCall {
                    dst,
                    oracle_name,
                    args,
                } => {
                    if dst.trim().is_empty() || oracle_name.trim().is_empty() {
                        return Err(format!(
                            "game `{}` has empty OracleCall dst or oracle_name",
                            g.name
                        ));
                    }
                    if contains_kp_tag(dst) {
                        return Err(format!(
                            "game `{}` illegally assigns `$kp$`-tagged variable `{dst}` via OracleCall",
                            g.name
                        ));
                    }
                    for arg in args {
                        validate_expr_limits(arg, limits.max_expr_depth, limits.max_expr_nodes)
                            .map_err(|e| format!("game `{}` OracleCall arg: {e}", g.name))?;
                    }
                }
                GameStmt::AdvCall {
                    dst,
                    adv_id,
                    args,
                    write_state,
                    ..
                } => {
                    if dst.trim().is_empty() || adv_id.trim().is_empty() {
                        return Err(format!(
                            "game `{}` has empty AdvCall dst or adv_id",
                            g.name
                        ));
                    }
                    if contains_kp_tag(dst) || write_state.iter().any(|w| contains_kp_tag(w)) {
                        return Err(format!(
                            "game `{}` illegally mutates `$kp$`-tagged variable via AdvCall",
                            g.name
                        ));
                    }
                    for arg in args {
                        validate_expr_limits(arg, limits.max_expr_depth, limits.max_expr_nodes)
                            .map_err(|e| format!("game `{}` AdvCall arg: {e}", g.name))?;
                    }
                }
                GameStmt::SetFlag { bad_flag } => {
                    if bad_flag.trim().is_empty() {
                        return Err(format!("game `{}` has empty SetFlag bad_flag", g.name));
                    }
                    if contains_kp_tag(bad_flag) {
                        return Err(format!(
                            "game `{}` illegally uses `$kp$`-tagged variable `{bad_flag}` as SetFlag",
                            g.name
                        ));
                    }
                }
                GameStmt::Return { expr } => {
                    validate_expr_limits(expr, limits.max_expr_depth, limits.max_expr_nodes)
                        .map_err(|e| format!("game `{}` Return expr: {e}", g.name))?;
                }
            }
        }
    }

    check_kp_provenance_stmts(
        &g.stmts,
        &BTreeSet::new(),
        &BTreeSet::new(),
        &BTreeMap::new(),
        None,
        &g.name,
    )?;

    Ok(())
}

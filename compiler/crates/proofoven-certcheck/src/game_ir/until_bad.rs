use super::types::{GameIr, GameStmt};
use crate::crypto_expr::{CryptoConst, CryptoExpr};

fn check_flag_monotonic(stmts: &[GameStmt], bad_flag: &str, game_name: &str) -> Result<(), String> {
    for stmt in stmts {
        match stmt {
            GameStmt::Assign { var, expr } => {
                if var == bad_flag && *expr != CryptoExpr::Const(CryptoConst::One) {
                    return Err(format!(
                        "game `{game_name}` non-monotonically assigns `{bad_flag}` to non-One expression"
                    ));
                }
            }
            GameStmt::Sample { var, .. } => {
                if var == bad_flag {
                    return Err(format!(
                        "game `{game_name}` illegally samples into bad_flag `{bad_flag}`"
                    ));
                }
            }
            GameStmt::OracleCall { dst, .. } => {
                if dst == bad_flag {
                    return Err(format!(
                        "game `{game_name}` illegally overwrites bad_flag `{bad_flag}` via OracleCall"
                    ));
                }
            }
            GameStmt::AdvCall {
                dst, write_state, ..
            } => {
                if dst == bad_flag || write_state.iter().any(|w| w == bad_flag) {
                    return Err(format!(
                        "game `{game_name}` illegally mutates bad_flag `{bad_flag}` via AdvCall"
                    ));
                }
            }
            GameStmt::If {
                then_stmts,
                else_stmts,
                ..
            } => {
                check_flag_monotonic(then_stmts, bad_flag, game_name)?;
                check_flag_monotonic(else_stmts, bad_flag, game_name)?;
            }
            GameStmt::Loop { idx_var, body, .. } => {
                if idx_var == bad_flag {
                    return Err(format!(
                        "game `{game_name}` illegally uses bad_flag `{bad_flag}` as Loop idx_var"
                    ));
                }
                check_flag_monotonic(body, bad_flag, game_name)?;
            }
            GameStmt::SetFlag { .. } | GameStmt::Return { .. } => {}
        }
    }
    Ok(())
}

fn contains_flag_set(stmts: &[GameStmt], bad_flag: &str) -> bool {
    for stmt in stmts {
        match stmt {
            GameStmt::Return { .. } => return false,
            GameStmt::SetFlag { bad_flag: f } if f == bad_flag => return true,
            GameStmt::Assign { var, expr }
                if var == bad_flag && *expr == CryptoExpr::Const(CryptoConst::One) =>
            {
                return true;
            }
            GameStmt::If {
                then_stmts,
                else_stmts,
                ..
            } => {
                if contains_flag_set(then_stmts, bad_flag)
                    || contains_flag_set(else_stmts, bad_flag)
                {
                    return true;
                }
            }
            GameStmt::Loop { body, .. } => {
                if contains_flag_set(body, bad_flag) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn stmts_guarantee_bad(stmts: &[GameStmt], bad_flag: &str) -> bool {
    for stmt in stmts {
        match stmt {
            // R4-PRV-06: Dead SetFlag after Return is unreachable and does NOT guarantee `bad`.
            GameStmt::Return { .. } => return false,
            GameStmt::SetFlag { bad_flag: f } if f == bad_flag => return true,
            GameStmt::Assign { var, expr }
                if var == bad_flag && *expr == CryptoExpr::Const(CryptoConst::One) =>
            {
                return true;
            }
            GameStmt::If {
                then_stmts,
                else_stmts,
                ..
            } => {
                if stmts_guarantee_bad(then_stmts, bad_flag)
                    && stmts_guarantee_bad(else_stmts, bad_flag)
                {
                    return true;
                }
            }
            // Loops may execute 0 times or conditionally; never propagate bad_guaranteed out.
            GameStmt::Loop { .. } => {}
            _ => {}
        }
    }
    false
}

fn check_stmts_identical_until_bad(
    s1s: &[GameStmt],
    s2s: &[GameStmt],
    bad_flag: &str,
    mut bad_guaranteed: bool,
) -> Result<bool, String> {
    if bad_guaranteed {
        return Ok(true);
    }

    let max_len = s1s.len().max(s2s.len());
    for i in 0..max_len {
        if bad_guaranteed {
            return Ok(true);
        }
        let (Some(s1), Some(s2)) = (s1s.get(i), s2s.get(i)) else {
            return Err(format!(
                "games have differing lengths at stmt_idx {i} before `{bad_flag}` is guaranteed set"
            ));
        };

        if s1 == s2 {
            match s1 {
                GameStmt::Return { .. } => {
                    return Ok(bad_guaranteed);
                }
                GameStmt::SetFlag { bad_flag: f } if f == bad_flag => {
                    bad_guaranteed = true;
                }
                GameStmt::Assign { var, expr }
                    if var == bad_flag && *expr == CryptoExpr::Const(CryptoConst::One) =>
                {
                    bad_guaranteed = true;
                }
                GameStmt::If {
                    then_stmts,
                    else_stmts,
                    ..
                } => {
                    if stmts_guarantee_bad(then_stmts, bad_flag)
                        && stmts_guarantee_bad(else_stmts, bad_flag)
                    {
                        bad_guaranteed = true;
                    }
                }
                _ => {}
            }
            continue;
        }

        match (s1, s2) {
            (
                GameStmt::If {
                    cond: c1,
                    then_stmts: t1,
                    else_stmts: e1,
                },
                GameStmt::If {
                    cond: c2,
                    then_stmts: t2,
                    else_stmts: e2,
                },
            ) if c1 == c2 => {
                if *c1 == CryptoExpr::Var(bad_flag.to_string()) {
                    // Inside `then`, `bad_flag` is guaranteed true, so `t1` and `t2` may differ.
                    let else_bad = check_stmts_identical_until_bad(e1, e2, bad_flag, false)?;
                    if else_bad {
                        bad_guaranteed = true;
                    }
                } else {
                    let then_bad = check_stmts_identical_until_bad(t1, t2, bad_flag, false)?;
                    let else_bad = check_stmts_identical_until_bad(e1, e2, bad_flag, false)?;
                    if then_bad && else_bad {
                        bad_guaranteed = true;
                    }
                }
            }
            (
                GameStmt::Loop {
                    bound_expr: be1,
                    bound_val: bv1,
                    idx_var: iv1,
                    body: b1,
                },
                GameStmt::Loop {
                    bound_expr: be2,
                    bound_val: bv2,
                    idx_var: iv2,
                    body: b2,
                },
            ) if be1 == be2 && bv1 == bv2 && iv1 == iv2 => {
                // Verify body is identical until bad, but DO NOT propagate `bad_guaranteed` outside.
                let _ = check_stmts_identical_until_bad(b1, b2, bad_flag, false)?;
            }
            _ => {
                return Err(format!(
                    "games diverge at stmt_idx {i} before `{bad_flag}` is guaranteed set"
                ));
            }
        }
    }

    Ok(bad_guaranteed)
}

/// Structurally verify the Fundamental Lemma of Game Playing (`is_identical_until_bad`):
/// - `bad_flag` is non-empty and NOT a game parameter (`bad_flag ∉ g.params`),
/// - `g_from.params == g_to.params`,
/// - `bad_flag` is strictly monotonic (`false -> true` only) in BOTH games,
/// - `bad_flag` is actually set in at least one of the two games,
/// - statements may differ ONLY once `bad_flag` is guaranteed true (after `SetFlag(bad_flag)`
///   in the same block or inside the `then` branch of `If(Var(bad_flag), _, _)`).
pub fn is_identical_until_bad(
    g_from: &GameIr,
    g_to: &GameIr,
    bad_flag: &str,
) -> Result<(), String> {
    if bad_flag.trim().is_empty() {
        return Err("bad_flag must be non-empty".to_string());
    }
    if g_from.params != g_to.params {
        return Err(format!(
            "identical-until-bad parameter mismatch between `{}` and `{}`",
            g_from.name, g_to.name
        ));
    }
    // R4-PRV-06: `bad_flag` must start at `false`, so it cannot be an attacker-controlled parameter.
    if g_from.params.iter().any(|p| p == bad_flag) || g_to.params.iter().any(|p| p == bad_flag) {
        return Err(format!(
            "bad_flag `{bad_flag}` cannot be a game parameter in `{}` / `{}`",
            g_from.name, g_to.name
        ));
    }

    check_flag_monotonic(&g_from.stmts, bad_flag, &g_from.name)?;
    check_flag_monotonic(&g_to.stmts, bad_flag, &g_to.name)?;

    if !contains_flag_set(&g_from.stmts, bad_flag) && !contains_flag_set(&g_to.stmts, bad_flag) {
        return Err(format!(
            "bad_flag `{bad_flag}` is never set in `{}` or `{}`",
            g_from.name, g_to.name
        ));
    }

    let _ = check_stmts_identical_until_bad(&g_from.stmts, &g_to.stmts, bad_flag, false)?;
    Ok(())
}

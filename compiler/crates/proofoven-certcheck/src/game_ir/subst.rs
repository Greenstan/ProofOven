use super::types::{loop_bound_var, GameIr, GameStmt};
use super::vars::stmts_writes;
use crate::crypto_expr::{rename_free_var, subst_expr, CryptoExpr};
use std::collections::BTreeMap;

fn rename_ident(s: &str, old_var: &str, new_var: &str) -> String {
    if s == old_var {
        new_var.to_string()
    } else {
        s.to_string()
    }
}

fn rename_var_in_stmts(stmts: &[GameStmt], old_var: &str, new_var: &str) -> Vec<GameStmt> {
    stmts
        .iter()
        .map(|stmt| match stmt {
            GameStmt::Assign { var, expr } => GameStmt::Assign {
                var: rename_ident(var, old_var, new_var),
                expr: rename_free_var(old_var, new_var, expr),
            },
            GameStmt::Sample { var, domain } => GameStmt::Sample {
                var: rename_ident(var, old_var, new_var),
                domain: domain.clone(),
            },
            GameStmt::If {
                cond,
                then_stmts,
                else_stmts,
            } => GameStmt::If {
                cond: rename_free_var(old_var, new_var, cond),
                then_stmts: rename_var_in_stmts(then_stmts, old_var, new_var),
                else_stmts: rename_var_in_stmts(else_stmts, old_var, new_var),
            },
            GameStmt::Loop {
                bound_expr,
                bound_val,
                idx_var,
                body,
            } => GameStmt::Loop {
                bound_expr: if loop_bound_var(bound_expr) == Some(old_var) {
                    new_var.to_string()
                } else {
                    bound_expr.clone()
                },
                bound_val: *bound_val,
                idx_var: rename_ident(idx_var, old_var, new_var),
                body: rename_var_in_stmts(body, old_var, new_var),
            },
            GameStmt::OracleCall {
                dst,
                oracle_name,
                args,
            } => GameStmt::OracleCall {
                dst: rename_ident(dst, old_var, new_var),
                oracle_name: oracle_name.clone(),
                args: args
                    .iter()
                    .map(|a| rename_free_var(old_var, new_var, a))
                    .collect(),
            },
            GameStmt::AdvCall {
                dst,
                adv_id,
                args,
                read_state,
                write_state,
            } => GameStmt::AdvCall {
                dst: rename_ident(dst, old_var, new_var),
                adv_id: adv_id.clone(),
                args: args
                    .iter()
                    .map(|a| rename_free_var(old_var, new_var, a))
                    .collect(),
                read_state: read_state
                    .iter()
                    .map(|r| rename_ident(r, old_var, new_var))
                    .collect(),
                write_state: write_state
                    .iter()
                    .map(|w| rename_ident(w, old_var, new_var))
                    .collect(),
            },
            GameStmt::SetFlag { bad_flag } => GameStmt::SetFlag {
                bad_flag: rename_ident(bad_flag, old_var, new_var),
            },
            GameStmt::Return { expr } => GameStmt::Return {
                expr: rename_free_var(old_var, new_var, expr),
            },
        })
        .collect()
}

/// Alpha-rename local/private variable `old_var` to `new_var` throughout `g`.
pub fn rename_var_in_game(g: &GameIr, old_var: &str, new_var: &str) -> GameIr {
    GameIr {
        name: g.name.clone(),
        params: g.params.clone(),
        private_state: g
            .private_state
            .iter()
            .map(|v| rename_ident(v, old_var, new_var))
            .collect(),
        stmts: rename_var_in_stmts(&g.stmts, old_var, new_var),
    }
}

pub(super) fn subst_single_expr(expr: &CryptoExpr, x: &str, rep: &CryptoExpr) -> CryptoExpr {
    let mut m = BTreeMap::new();
    m.insert(x.to_string(), rep.clone());
    subst_expr(&m, expr)
}

/// Capture-avoiding substitution `x -> rep` across a sequence of `GameStmt`s,
/// stopping substitution in a block once `x` is shadowed/overwritten.
pub fn subst_var_in_stmts(stmts: &[GameStmt], x: &str, rep: &CryptoExpr) -> Vec<GameStmt> {
    let mut map = BTreeMap::new();
    map.insert(x.to_string(), rep.clone());
    subst_var_in_stmts_with_map(stmts, x, &map)
}

fn subst_var_in_stmts_with_map(
    stmts: &[GameStmt],
    x: &str,
    map: &BTreeMap<String, CryptoExpr>,
) -> Vec<GameStmt> {
    let mut out = Vec::with_capacity(stmts.len());
    let mut shadowed = false;

    for stmt in stmts {
        if shadowed {
            out.push(stmt.clone());
            continue;
        }
        match stmt {
            GameStmt::Assign { var, expr } => {
                out.push(GameStmt::Assign {
                    var: var.clone(),
                    expr: subst_expr(map, expr),
                });
                if var == x {
                    shadowed = true;
                }
            }
            GameStmt::Sample { var, domain } => {
                out.push(GameStmt::Sample {
                    var: var.clone(),
                    domain: domain.clone(),
                });
                if var == x {
                    shadowed = true;
                }
            }
            GameStmt::If {
                cond,
                then_stmts,
                else_stmts,
            } => {
                let writes_x =
                    stmts_writes(then_stmts).contains(x) || stmts_writes(else_stmts).contains(x);
                out.push(GameStmt::If {
                    cond: subst_expr(map, cond),
                    then_stmts: subst_var_in_stmts_with_map(then_stmts, x, map),
                    else_stmts: subst_var_in_stmts_with_map(else_stmts, x, map),
                });
                // R4-PRV-04: if either branch mutates `x`, `x` is shadowed after the `If`.
                if writes_x {
                    shadowed = true;
                }
            }
            GameStmt::Loop {
                bound_expr,
                bound_val,
                idx_var,
                body,
            } => {
                let writes_x = idx_var == x || stmts_writes(body).contains(x);
                let new_body = if idx_var == x {
                    body.clone()
                } else {
                    subst_var_in_stmts_with_map(body, x, map)
                };
                out.push(GameStmt::Loop {
                    bound_expr: bound_expr.clone(),
                    bound_val: *bound_val,
                    idx_var: idx_var.clone(),
                    body: new_body,
                });
                if writes_x {
                    shadowed = true;
                }
            }
            GameStmt::OracleCall {
                dst,
                oracle_name,
                args,
            } => {
                out.push(GameStmt::OracleCall {
                    dst: dst.clone(),
                    oracle_name: oracle_name.clone(),
                    args: args.iter().map(|a| subst_expr(map, a)).collect(),
                });
                if dst == x {
                    shadowed = true;
                }
            }
            GameStmt::AdvCall {
                dst,
                adv_id,
                args,
                read_state,
                write_state,
            } => {
                out.push(GameStmt::AdvCall {
                    dst: dst.clone(),
                    adv_id: adv_id.clone(),
                    args: args.iter().map(|a| subst_expr(map, a)).collect(),
                    read_state: read_state.clone(),
                    write_state: write_state.clone(),
                });
                if dst == x || write_state.iter().any(|w| w == x) {
                    shadowed = true;
                }
            }
            GameStmt::SetFlag { bad_flag } => {
                out.push(GameStmt::SetFlag {
                    bad_flag: bad_flag.clone(),
                });
                // R4-PRV-04: SetFlag writes `bad_flag = 1`, shadowing any prior binding of `x`.
                if bad_flag == x {
                    shadowed = true;
                }
            }
            GameStmt::Return { expr } => {
                out.push(GameStmt::Return {
                    expr: subst_expr(map, expr),
                });
            }
        }
    }

    out
}

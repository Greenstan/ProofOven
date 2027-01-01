use proofoven_syntax::{Spanned, Stmt};
use std::collections::BTreeSet;

use super::alpha::{alpha_rename_block, canonicalize_canon_stmts, commute_independent_stmts};
use super::canon_ir::{CanonExpr, CanonGame, CanonStmt, LowerBudget};
use super::liveness::eliminate_dead_assigns;
use super::loops::preserve_branch_and_loop_mutations;
use super::lower_stmt::lower_syntax_stmts;
use super::purity::{is_pure_expr_with_params, normalize_branches};
use super::to_crypto_stmts::lower_canon_stmts_to_crypto_expr;

/// AUD-PRV-21: Lift every nested call to an impure/effectful function (such as a user `fn`
/// containing `<-$` sampling, e.g. `coin_bit() - coin_bit()`) into its own fresh sequential
/// assignment so distinct calls NEVER collapse via algebraic self-cancellation (`a - a == 0`).
fn lift_impure_calls_in_expr(
    expr: &CanonExpr,
    effect_params: &BTreeSet<String>,
    lifted: &mut Vec<CanonStmt>,
    counter: &mut usize,
) -> CanonExpr {
    match expr {
        CanonExpr::Int(_) | CanonExpr::Bool(_) | CanonExpr::Str(_) | CanonExpr::Var(_) => {
            expr.clone()
        }
        CanonExpr::Unary { op, expr: inner } => CanonExpr::Unary {
            op: *op,
            expr: Box::new(lift_impure_calls_in_expr(
                inner,
                effect_params,
                lifted,
                counter,
            )),
        },
        CanonExpr::Binary { op, lhs, rhs } => {
            let l = lift_impure_calls_in_expr(lhs, effect_params, lifted, counter);
            let r = lift_impure_calls_in_expr(rhs, effect_params, lifted, counter);
            CanonExpr::Binary {
                op: *op,
                lhs: Box::new(l),
                rhs: Box::new(r),
            }
        }
        CanonExpr::Tuple(xs) => CanonExpr::Tuple(
            xs.iter()
                .map(|x| lift_impure_calls_in_expr(x, effect_params, lifted, counter))
                .collect(),
        ),
        CanonExpr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => CanonExpr::IfExpr {
            cond: Box::new(lift_impure_calls_in_expr(
                cond,
                effect_params,
                lifted,
                counter,
            )),
            // RT3-W1-05: Tag every impure call site inside lazy `IfExpr` branches with a unique
            // call-site identifier so two independent calls (`coin() - coin()`) NEVER collapse
            // to the same atom and cancel via `rw_mod_sub_self` / `rw_xor_self`.
            then_expr: Box::new(tag_impure_calls_in_lazy_expr(
                then_expr,
                effect_params,
                counter,
            )),
            else_expr: Box::new(tag_impure_calls_in_lazy_expr(
                else_expr,
                effect_params,
                counter,
            )),
        },
        CanonExpr::Lambda { params, body } => CanonExpr::Lambda {
            params: params.clone(),
            body: Box::new(tag_impure_calls_in_lazy_expr(body, effect_params, counter)),
        },
        CanonExpr::MatchArmAssign { target, value } => CanonExpr::MatchArmAssign {
            target: target.clone(),
            value: Box::new(tag_impure_calls_in_lazy_expr(value, effect_params, counter)),
        },
        CanonExpr::StmtMatch { scrutinee, arms } => CanonExpr::StmtMatch {
            scrutinee: Box::new(lift_impure_calls_in_expr(
                scrutinee,
                effect_params,
                lifted,
                counter,
            )),
            arms: arms
                .iter()
                .map(|arm| tag_impure_calls_in_lazy_expr(arm, effect_params, counter))
                .collect(),
        },
        CanonExpr::BranchDepthCutoff { depth, captured } => CanonExpr::BranchDepthCutoff {
            depth: *depth,
            captured: captured
                .iter()
                .map(|c| tag_impure_calls_in_lazy_expr(c, effect_params, counter))
                .collect(),
        },
        CanonExpr::Call { callee, args } => {
            let new_args: Vec<CanonExpr> = args
                .iter()
                .map(|a| lift_impure_calls_in_expr(a, effect_params, lifted, counter))
                .collect();
            let rebuilt = CanonExpr::Call {
                callee: callee.clone(),
                args: new_args,
            };
            if !is_pure_expr_with_params(&rebuilt, effect_params) {
                let tmp = format!("__eff_{}", *counter);
                *counter += 1;
                lifted.push(CanonStmt::Assign {
                    var: tmp.clone(),
                    rhs: rebuilt,
                });
                CanonExpr::Var(tmp)
            } else {
                rebuilt
            }
        }
    }
}

fn tag_impure_calls_in_lazy_expr(
    expr: &CanonExpr,
    effect_params: &BTreeSet<String>,
    counter: &mut usize,
) -> CanonExpr {
    match expr {
        CanonExpr::Unary { op, expr } => CanonExpr::Unary {
            op: *op,
            expr: Box::new(tag_impure_calls_in_lazy_expr(expr, effect_params, counter)),
        },
        CanonExpr::Binary { op, lhs, rhs } => CanonExpr::Binary {
            op: *op,
            lhs: Box::new(tag_impure_calls_in_lazy_expr(lhs, effect_params, counter)),
            rhs: Box::new(tag_impure_calls_in_lazy_expr(rhs, effect_params, counter)),
        },
        CanonExpr::Tuple(xs) => CanonExpr::Tuple(
            xs.iter()
                .map(|x| tag_impure_calls_in_lazy_expr(x, effect_params, counter))
                .collect(),
        ),
        CanonExpr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => CanonExpr::IfExpr {
            cond: Box::new(tag_impure_calls_in_lazy_expr(cond, effect_params, counter)),
            then_expr: Box::new(tag_impure_calls_in_lazy_expr(
                then_expr,
                effect_params,
                counter,
            )),
            else_expr: Box::new(tag_impure_calls_in_lazy_expr(
                else_expr,
                effect_params,
                counter,
            )),
        },
        CanonExpr::Lambda { params, body } => CanonExpr::Lambda {
            params: params.clone(),
            body: Box::new(tag_impure_calls_in_lazy_expr(body, effect_params, counter)),
        },
        CanonExpr::MatchArmAssign { target, value } => CanonExpr::MatchArmAssign {
            target: target.clone(),
            value: Box::new(tag_impure_calls_in_lazy_expr(value, effect_params, counter)),
        },
        CanonExpr::StmtMatch { scrutinee, arms } => CanonExpr::StmtMatch {
            scrutinee: Box::new(tag_impure_calls_in_lazy_expr(
                scrutinee,
                effect_params,
                counter,
            )),
            arms: arms
                .iter()
                .map(|arm| tag_impure_calls_in_lazy_expr(arm, effect_params, counter))
                .collect(),
        },
        CanonExpr::BranchDepthCutoff { depth, captured } => CanonExpr::BranchDepthCutoff {
            depth: *depth,
            captured: captured
                .iter()
                .map(|c| tag_impure_calls_in_lazy_expr(c, effect_params, counter))
                .collect(),
        },
        CanonExpr::Call { callee, args } => {
            let new_args: Vec<CanonExpr> = args
                .iter()
                .map(|a| tag_impure_calls_in_lazy_expr(a, effect_params, counter))
                .collect();
            let rebuilt = CanonExpr::Call {
                callee: callee.clone(),
                args: new_args,
            };
            if !is_pure_expr_with_params(&rebuilt, effect_params) {
                let CanonExpr::Call { args, .. } = rebuilt else {
                    return rebuilt;
                };
                let id = *counter;
                *counter += 1;
                let base = callee.split_once("$eff_").map(|(b, _)| b).unwrap_or(callee.as_str());
                CanonExpr::Call {
                    callee: format!("{base}$eff_{id}"),
                    args,
                }
            } else {
                rebuilt
            }
        }
        CanonExpr::Int(_) | CanonExpr::Bool(_) | CanonExpr::Str(_) | CanonExpr::Var(_) => {
            expr.clone()
        }
    }
}

fn lift_impure_calls_in_stmts(
    stmts: &[CanonStmt],
    effect_params: &BTreeSet<String>,
    counter: &mut usize,
) -> Vec<CanonStmt> {
    let mut out = Vec::with_capacity(stmts.len());
    for s in stmts {
        let mut lifted = Vec::new();
        let rebuilt = match s {
            CanonStmt::Assign { var, rhs } => {
                // If RHS is itself a single top-level impure call, keep it directly as the
                // assignment's RHS (only lift impure arguments) so we don't duplicate bindings.
                let new_rhs = match rhs {
                    CanonExpr::Call { callee, args }
                        if !is_pure_expr_with_params(rhs, effect_params) =>
                    {
                        let new_args = args
                            .iter()
                            .map(|a| lift_impure_calls_in_expr(a, effect_params, &mut lifted, counter))
                            .collect();
                        CanonExpr::Call {
                            callee: callee.clone(),
                            args: new_args,
                        }
                    }
                    _ => lift_impure_calls_in_expr(rhs, effect_params, &mut lifted, counter),
                };
                CanonStmt::Assign {
                    var: var.clone(),
                    rhs: new_rhs,
                }
            }
            CanonStmt::Return(e) => CanonStmt::Return(
                e.as_ref()
                    .map(|ex| lift_impure_calls_in_expr(ex, effect_params, &mut lifted, counter)),
            ),
            CanonStmt::Verify { cond, abort_msg } => CanonStmt::Verify {
                cond: lift_impure_calls_in_expr(cond, effect_params, &mut lifted, counter),
                abort_msg: abort_msg.clone(),
            },
            CanonStmt::Send { to, msg } => CanonStmt::Send {
                to: to.clone(),
                msg: lift_impure_calls_in_expr(msg, effect_params, &mut lifted, counter),
            },
            CanonStmt::If {
                cond,
                then_branch,
                else_branch,
            } => CanonStmt::If {
                cond: lift_impure_calls_in_expr(cond, effect_params, &mut lifted, counter),
                then_branch: lift_impure_calls_in_stmts(then_branch, effect_params, counter),
                else_branch: lift_impure_calls_in_stmts(else_branch, effect_params, counter),
            },
            CanonStmt::For { var, iter, body } => CanonStmt::For {
                var: var.clone(),
                iter: lift_impure_calls_in_expr(iter, effect_params, &mut lifted, counter),
                body: lift_impure_calls_in_stmts(body, effect_params, counter),
            },
            CanonStmt::Sample { var, dist } => CanonStmt::Sample {
                var: var.clone(),
                dist: lift_impure_calls_in_expr(dist, effect_params, &mut lifted, counter),
            },
            CanonStmt::Recv { var, source } => {
                let new_src = match source {
                    CanonExpr::Call { callee, args } => CanonExpr::Call {
                        callee: callee.clone(),
                        args: args
                            .iter()
                            .map(|a| lift_impure_calls_in_expr(a, effect_params, &mut lifted, counter))
                            .collect(),
                    },
                    _ => lift_impure_calls_in_expr(source, effect_params, &mut lifted, counter),
                };
                CanonStmt::Recv {
                    var: var.clone(),
                    source: new_src,
                }
            }
            CanonStmt::EffectExpr(e) => {
                let new_e = match e {
                    CanonExpr::Call { callee, args }
                        if !is_pure_expr_with_params(e, effect_params) =>
                    {
                        CanonExpr::Call {
                            callee: callee.clone(),
                            args: args
                                .iter()
                                .map(|a| {
                                    lift_impure_calls_in_expr(a, effect_params, &mut lifted, counter)
                                })
                                .collect(),
                        }
                    }
                    _ => lift_impure_calls_in_expr(e, effect_params, &mut lifted, counter),
                };
                CanonStmt::EffectExpr(new_e)
            }
            CanonStmt::LoopBarrier {
                var,
                prev_var,
                indexed,
                dep,
            } => CanonStmt::LoopBarrier {
                var: var.clone(),
                prev_var: prev_var.clone(),
                indexed: *indexed,
                dep: tag_impure_calls_in_lazy_expr(dep, effect_params, counter),
            },
            CanonStmt::While {
                cond,
                expected_iters,
                body,
            } => CanonStmt::While {
                cond: tag_impure_calls_in_lazy_expr(cond, effect_params, counter),
                expected_iters: expected_iters.clone(),
                body: lift_impure_calls_in_stmts(body, effect_params, counter),
            },
        };
        out.extend(lifted);
        out.push(rebuilt);
    }
    out
}

fn detect_branch_depth_cutoff_in_expr(expr: &CanonExpr, budget: &mut LowerBudget) {
    match expr {
        CanonExpr::BranchDepthCutoff { depth, captured } => {
            budget.record_branch_depth_cutoff(*depth);
            for c in captured {
                detect_branch_depth_cutoff_in_expr(c, budget);
            }
        }
        CanonExpr::MatchArmAssign { value, .. } => {
            detect_branch_depth_cutoff_in_expr(value, budget);
        }
        CanonExpr::StmtMatch { scrutinee, arms } => {
            detect_branch_depth_cutoff_in_expr(scrutinee, budget);
            for arm in arms {
                detect_branch_depth_cutoff_in_expr(arm, budget);
            }
        }
        CanonExpr::Call { args, .. } => {
            for a in args {
                detect_branch_depth_cutoff_in_expr(a, budget);
            }
        }
        CanonExpr::Unary { expr, .. } => detect_branch_depth_cutoff_in_expr(expr, budget),
        CanonExpr::Binary { lhs, rhs, .. } => {
            detect_branch_depth_cutoff_in_expr(lhs, budget);
            detect_branch_depth_cutoff_in_expr(rhs, budget);
        }
        CanonExpr::Tuple(xs) => {
            for x in xs {
                detect_branch_depth_cutoff_in_expr(x, budget);
            }
        }
        CanonExpr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            detect_branch_depth_cutoff_in_expr(cond, budget);
            detect_branch_depth_cutoff_in_expr(then_expr, budget);
            detect_branch_depth_cutoff_in_expr(else_expr, budget);
        }
        CanonExpr::Lambda { body, .. } => detect_branch_depth_cutoff_in_expr(body, budget),
        CanonExpr::Int(_) | CanonExpr::Bool(_) | CanonExpr::Str(_) | CanonExpr::Var(_) => {}
    }
}

fn detect_branch_depth_cutoff_in_stmts(stmts: &[CanonStmt], budget: &mut LowerBudget) {
    for s in stmts {
        match s {
            CanonStmt::Assign { rhs, .. } => detect_branch_depth_cutoff_in_expr(rhs, budget),
            CanonStmt::Sample { dist, .. } => detect_branch_depth_cutoff_in_expr(dist, budget),
            CanonStmt::Recv { source, .. } => detect_branch_depth_cutoff_in_expr(source, budget),
            CanonStmt::Return(e) => {
                if let Some(ex) = e {
                    detect_branch_depth_cutoff_in_expr(ex, budget);
                }
            }
            CanonStmt::Verify { cond, .. } => detect_branch_depth_cutoff_in_expr(cond, budget),
            CanonStmt::Send { msg, .. } => detect_branch_depth_cutoff_in_expr(msg, budget),
            CanonStmt::LoopBarrier { dep, .. } => detect_branch_depth_cutoff_in_expr(dep, budget),
            CanonStmt::EffectExpr(e) => detect_branch_depth_cutoff_in_expr(e, budget),
            CanonStmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                detect_branch_depth_cutoff_in_expr(cond, budget);
                detect_branch_depth_cutoff_in_stmts(then_branch, budget);
                detect_branch_depth_cutoff_in_stmts(else_branch, budget);
            }
            CanonStmt::For { iter, body, .. } => {
                detect_branch_depth_cutoff_in_expr(iter, budget);
                detect_branch_depth_cutoff_in_stmts(body, budget);
            }
            CanonStmt::While {
                cond,
                expected_iters,
                body,
            } => {
                detect_branch_depth_cutoff_in_expr(cond, budget);
                if let Some(ei) = expected_iters {
                    detect_branch_depth_cutoff_in_expr(ei, budget);
                }
                detect_branch_depth_cutoff_in_stmts(body, budget);
            }
        }
    }
}

pub fn canonicalize_canon_stmts_with_params(
    stmts: &[CanonStmt],
    effect_params: &BTreeSet<String>,
) -> Vec<CanonStmt> {
    canonicalize_canon_stmts_with_params_and_budget(stmts, effect_params).0
}

pub(super) fn canonicalize_canon_stmts_with_params_and_budget(
    stmts: &[CanonStmt],
    effect_params: &BTreeSet<String>,
) -> (Vec<CanonStmt>, LowerBudget) {
    let mut budget = LowerBudget::default();
    detect_branch_depth_cutoff_in_stmts(stmts, &mut budget);
    let mut cur = stmts.to_vec();
    let empty_live = BTreeSet::new();
    for _ in 0..32 {
        let prev = cur.clone();
        cur = preserve_branch_and_loop_mutations(&cur, &BTreeSet::new(), 0, &mut budget);
        cur = normalize_branches(&cur, effect_params);
        let mut lift_counter = 0usize;
        cur = lift_impure_calls_in_stmts(&cur, effect_params, &mut lift_counter);
        cur = eliminate_dead_assigns(&cur, &empty_live, effect_params);
        cur = alpha_rename_block(&cur);
        cur = commute_independent_stmts(&cur, effect_params);
        cur = alpha_rename_block(&cur);
        cur = normalize_branches(&cur, effect_params);
        if cur == prev {
            break;
        }
    }
    (cur, budget)
}

/// Canonicalize a `.oven` `game` statement slice directly.
pub fn canonicalize_game_stmts(stmts: &[Spanned<Stmt>]) -> Vec<CanonStmt> {
    let lowered = lower_syntax_stmts(stmts);
    canonicalize_canon_stmts(&lowered)
}

pub fn canonicalize_game_stmts_with_params(
    stmts: &[Spanned<Stmt>],
    effect_params: &BTreeSet<String>,
) -> Vec<CanonStmt> {
    let lowered = lower_syntax_stmts(stmts);
    canonicalize_canon_stmts_with_params(&lowered, effect_params)
}

/// Canonicalize and lower a named `.oven` `game` declaration into `CanonGame`.
pub fn canonicalize_game_decl(name: &str, stmts: &[Spanned<Stmt>]) -> CanonGame {
    let lowered = lower_syntax_stmts(stmts);
    let empty = BTreeSet::new();
    let (cstmts, budget) = canonicalize_canon_stmts_with_params_and_budget(&lowered, &empty);
    let crypto_expr = lower_canon_stmts_to_crypto_expr(&cstmts);
    let serialized = serde_json::to_string(&cstmts).unwrap_or_default();
    let digest = blake3::hash(serialized.as_bytes()).to_hex().to_string();
    CanonGame {
        name: name.to_string(),
        stmts: cstmts,
        crypto_expr,
        digest,
        budget_exhausted: budget.exhausted,
        budget_reason: budget.reason,
    }
}


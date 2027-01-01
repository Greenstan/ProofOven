use std::collections::{BTreeMap, BTreeSet};

use super::canon_ir::{CanonExpr, CanonStmt, is_internal_canon_callee};
use super::file_context::PureFnDef;
use super::liveness::{collect_canon_expr_vars, collect_free_vars_expr};
use super::loops::collect_stmts_assigned_vars;

pub(super) fn canon_expr_size(e: &CanonExpr) -> usize {
    match e {
        CanonExpr::Int(_) | CanonExpr::Bool(_) | CanonExpr::Str(_) | CanonExpr::Var(_) => 1,
        CanonExpr::Unary { expr, .. } => 1 + canon_expr_size(expr),
        CanonExpr::Binary { lhs, rhs, .. } => 1 + canon_expr_size(lhs) + canon_expr_size(rhs),
        CanonExpr::Call { args, .. } => 1 + args.iter().map(canon_expr_size).sum::<usize>(),
        CanonExpr::Tuple(xs) => 1 + xs.iter().map(canon_expr_size).sum::<usize>(),
        CanonExpr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => 1 + canon_expr_size(cond) + canon_expr_size(then_expr) + canon_expr_size(else_expr),
        CanonExpr::Lambda { body, .. } => 1 + canon_expr_size(body),
        CanonExpr::MatchArmAssign { value, .. } => 1 + canon_expr_size(value),
        CanonExpr::StmtMatch { scrutinee, arms } => {
            1 + canon_expr_size(scrutinee) + arms.iter().map(canon_expr_size).sum::<usize>()
        }
        CanonExpr::BranchDepthCutoff { captured, .. } => {
            1 + captured.iter().map(canon_expr_size).sum::<usize>()
        }
    }
}

fn fresh_canon_var(base: &str, avoid: &BTreeSet<String>) -> String {
    let mut i = 0usize;
    loop {
        let cand = format!("$inl_{base}_{i}");
        if !avoid.contains(&cand) {
            return cand;
        }
        i += 1;
    }
}

pub(super) fn subst_canon_expr_map(expr: &CanonExpr, map: &BTreeMap<String, CanonExpr>) -> CanonExpr {
    if map.is_empty() {
        return expr.clone();
    }
    match expr {
        CanonExpr::Var(v) => map.get(v).cloned().unwrap_or_else(|| expr.clone()),
        CanonExpr::Int(_) | CanonExpr::Bool(_) | CanonExpr::Str(_) => expr.clone(),
        CanonExpr::Unary { op, expr: inner } => CanonExpr::Unary {
            op: *op,
            expr: Box::new(subst_canon_expr_map(inner, map)),
        },
        CanonExpr::Binary { op, lhs, rhs } => CanonExpr::Binary {
            op: *op,
            lhs: Box::new(subst_canon_expr_map(lhs, map)),
            rhs: Box::new(subst_canon_expr_map(rhs, map)),
        },
        CanonExpr::Call { callee, args } => CanonExpr::Call {
            callee: callee.clone(),
            args: args.iter().map(|a| subst_canon_expr_map(a, map)).collect(),
        },
        CanonExpr::Tuple(xs) => {
            CanonExpr::Tuple(xs.iter().map(|x| subst_canon_expr_map(x, map)).collect())
        }
        CanonExpr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => CanonExpr::IfExpr {
            cond: Box::new(subst_canon_expr_map(cond, map)),
            then_expr: Box::new(subst_canon_expr_map(then_expr, map)),
            else_expr: Box::new(subst_canon_expr_map(else_expr, map)),
        },
        CanonExpr::Lambda { params, body } => {
            let mut inner_map = map.clone();
            for p in params {
                inner_map.remove(p);
            }
            let mut repl_free = BTreeSet::new();
            for v in inner_map.values() {
                collect_free_vars_expr(v, &BTreeSet::new(), &mut repl_free);
            }
            let mut avoid = repl_free.clone();
            collect_canon_expr_vars(body, &mut avoid);
            let mut new_params = Vec::with_capacity(params.len());
            for p in params {
                if repl_free.contains(p) {
                    let fresh = fresh_canon_var(p, &avoid);
                    avoid.insert(fresh.clone());
                    inner_map.insert(p.clone(), CanonExpr::Var(fresh.clone()));
                    new_params.push(fresh);
                } else {
                    new_params.push(p.clone());
                }
            }
            CanonExpr::Lambda {
                params: new_params,
                body: Box::new(subst_canon_expr_map(body, &inner_map)),
            }
        }
        CanonExpr::MatchArmAssign { target, value } => {
            let new_target = match map.get(target) {
                Some(CanonExpr::Var(v)) => v.clone(),
                _ => target.clone(),
            };
            CanonExpr::MatchArmAssign {
                target: new_target,
                value: Box::new(subst_canon_expr_map(value, map)),
            }
        }
        CanonExpr::StmtMatch { scrutinee, arms } => CanonExpr::StmtMatch {
            scrutinee: Box::new(subst_canon_expr_map(scrutinee, map)),
            arms: arms
                .iter()
                .map(|arm| subst_canon_expr_map(arm, map))
                .collect(),
        },
        CanonExpr::BranchDepthCutoff { depth, captured } => CanonExpr::BranchDepthCutoff {
            depth: *depth,
            captured: captured
                .iter()
                .map(|c| subst_canon_expr_map(c, map))
                .collect(),
        },
    }
}

fn inline_pure_fns_in_expr(
    expr: &CanonExpr,
    pure_fns: &BTreeMap<String, PureFnDef>,
    blocked: &BTreeSet<String>,
    depth: usize,
) -> CanonExpr {
    if pure_fns.is_empty() || depth >= 8 {
        return expr.clone();
    }
    match expr {
        CanonExpr::Call { callee, args } => {
            let new_args: Vec<CanonExpr> = args
                .iter()
                .map(|a| inline_pure_fns_in_expr(a, pure_fns, blocked, depth))
                .collect();
            if !blocked.contains(callee) && !is_internal_canon_callee(callee) {
                if let Some(def) = pure_fns.get(callee) {
                    if def.params.len() == new_args.len() {
                        // Prevent dynamic capture of any free global referenced inside `def`.
                        let pset: BTreeSet<String> = def.params.iter().cloned().collect();
                        let mut def_free = BTreeSet::new();
                        collect_free_vars_expr(&def.return_expr, &pset, &mut def_free);
                        if !def_free.iter().any(|fv| blocked.contains(fv)) {
                            let map: BTreeMap<String, CanonExpr> = def
                                .params
                                .iter()
                                .cloned()
                                .zip(new_args.into_iter())
                                .collect();
                            let inlined = subst_canon_expr_map(&def.return_expr, &map);
                            return inline_pure_fns_in_expr(&inlined, pure_fns, blocked, depth + 1);
                        }
                    }
                }
            }
            CanonExpr::Call {
                callee: callee.clone(),
                args: new_args,
            }
        }
        CanonExpr::Unary { op, expr: inner } => CanonExpr::Unary {
            op: *op,
            expr: Box::new(inline_pure_fns_in_expr(inner, pure_fns, blocked, depth)),
        },
        CanonExpr::Binary { op, lhs, rhs } => CanonExpr::Binary {
            op: *op,
            lhs: Box::new(inline_pure_fns_in_expr(lhs, pure_fns, blocked, depth)),
            rhs: Box::new(inline_pure_fns_in_expr(rhs, pure_fns, blocked, depth)),
        },
        CanonExpr::Tuple(xs) => CanonExpr::Tuple(
            xs.iter()
                .map(|x| inline_pure_fns_in_expr(x, pure_fns, blocked, depth))
                .collect(),
        ),
        CanonExpr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => CanonExpr::IfExpr {
            cond: Box::new(inline_pure_fns_in_expr(cond, pure_fns, blocked, depth)),
            then_expr: Box::new(inline_pure_fns_in_expr(then_expr, pure_fns, blocked, depth)),
            else_expr: Box::new(inline_pure_fns_in_expr(else_expr, pure_fns, blocked, depth)),
        },
        CanonExpr::Lambda { params, body } => {
            let mut inner_blocked = blocked.clone();
            for p in params {
                inner_blocked.insert(p.clone());
            }
            CanonExpr::Lambda {
                params: params.clone(),
                body: Box::new(inline_pure_fns_in_expr(
                    body,
                    pure_fns,
                    &inner_blocked,
                    depth,
                )),
            }
        }
        CanonExpr::MatchArmAssign { target, value } => CanonExpr::MatchArmAssign {
            target: target.clone(),
            value: Box::new(inline_pure_fns_in_expr(value, pure_fns, blocked, depth)),
        },
        CanonExpr::StmtMatch { scrutinee, arms } => CanonExpr::StmtMatch {
            scrutinee: Box::new(inline_pure_fns_in_expr(scrutinee, pure_fns, blocked, depth)),
            arms: arms
                .iter()
                .map(|arm| inline_pure_fns_in_expr(arm, pure_fns, blocked, depth))
                .collect(),
        },
        CanonExpr::BranchDepthCutoff {
            depth: cutoff_depth,
            captured,
        } => CanonExpr::BranchDepthCutoff {
            depth: *cutoff_depth,
            captured: captured
                .iter()
                .map(|c| inline_pure_fns_in_expr(c, pure_fns, blocked, depth))
                .collect(),
        },
        CanonExpr::Int(_) | CanonExpr::Bool(_) | CanonExpr::Str(_) | CanonExpr::Var(_) => {
            expr.clone()
        }
    }
}

pub(super) fn inline_pure_fns_in_stmts(
    stmts: &[CanonStmt],
    pure_fns: &BTreeMap<String, PureFnDef>,
    effect_params: &BTreeSet<String>,
) -> Vec<CanonStmt> {
    if pure_fns.is_empty() {
        return stmts.to_vec();
    }
    let mut blocked = effect_params.clone();
    let mut out = Vec::with_capacity(stmts.len());
    for s in stmts {
        match s {
            CanonStmt::Assign { var, rhs } => {
                let nrhs = inline_pure_fns_in_expr(rhs, pure_fns, &blocked, 0);
                blocked.insert(var.clone());
                out.push(CanonStmt::Assign {
                    var: var.clone(),
                    rhs: nrhs,
                });
            }
            CanonStmt::Sample { var, dist } => {
                let ndist = inline_pure_fns_in_expr(dist, pure_fns, &blocked, 0);
                blocked.insert(var.clone());
                out.push(CanonStmt::Sample {
                    var: var.clone(),
                    dist: ndist,
                });
            }
            CanonStmt::Recv { var, source } => {
                let nsrc = inline_pure_fns_in_expr(source, pure_fns, &blocked, 0);
                blocked.insert(var.clone());
                out.push(CanonStmt::Recv {
                    var: var.clone(),
                    source: nsrc,
                });
            }
            CanonStmt::Return(e) => out.push(CanonStmt::Return(
                e.as_ref()
                    .map(|ex| inline_pure_fns_in_expr(ex, pure_fns, &blocked, 0)),
            )),
            CanonStmt::Verify { cond, abort_msg } => out.push(CanonStmt::Verify {
                cond: inline_pure_fns_in_expr(cond, pure_fns, &blocked, 0),
                abort_msg: abort_msg.clone(),
            }),
            CanonStmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let nc = inline_pure_fns_in_expr(cond, pure_fns, &blocked, 0);
                let tb = inline_pure_fns_in_stmts(then_branch, pure_fns, &blocked);
                let eb = inline_pure_fns_in_stmts(else_branch, pure_fns, &blocked);
                collect_stmts_assigned_vars(then_branch, &mut blocked);
                collect_stmts_assigned_vars(else_branch, &mut blocked);
                out.push(CanonStmt::If {
                    cond: nc,
                    then_branch: tb,
                    else_branch: eb,
                });
            }
            CanonStmt::For { var, iter, body } => {
                let ni = inline_pure_fns_in_expr(iter, pure_fns, &blocked, 0);
                let mut inner_blocked = blocked.clone();
                inner_blocked.insert(var.clone());
                let nb = inline_pure_fns_in_stmts(body, pure_fns, &inner_blocked);
                blocked.insert(var.clone());
                collect_stmts_assigned_vars(body, &mut blocked);
                out.push(CanonStmt::For {
                    var: var.clone(),
                    iter: ni,
                    body: nb,
                });
            }
            CanonStmt::While {
                cond,
                expected_iters,
                body,
            } => {
                let nc = inline_pure_fns_in_expr(cond, pure_fns, &blocked, 0);
                let nei = expected_iters
                    .as_ref()
                    .map(|e| inline_pure_fns_in_expr(e, pure_fns, &blocked, 0));
                let nb = inline_pure_fns_in_stmts(body, pure_fns, &blocked);
                collect_stmts_assigned_vars(body, &mut blocked);
                out.push(CanonStmt::While {
                    cond: nc,
                    expected_iters: nei,
                    body: nb,
                });
            }
            CanonStmt::Send { to, msg } => out.push(CanonStmt::Send {
                to: to.clone(),
                msg: inline_pure_fns_in_expr(msg, pure_fns, &blocked, 0),
            }),
            CanonStmt::LoopBarrier {
                var,
                prev_var,
                indexed,
                dep,
            } => {
                let ndep = inline_pure_fns_in_expr(dep, pure_fns, &blocked, 0);
                blocked.insert(var.clone());
                out.push(CanonStmt::LoopBarrier {
                    var: var.clone(),
                    prev_var: prev_var.clone(),
                    indexed: *indexed,
                    dep: ndep,
                });
            }
            CanonStmt::EffectExpr(e) => out.push(CanonStmt::EffectExpr(
                inline_pure_fns_in_expr(e, pure_fns, &blocked, 0),
            )),
        }
    }
    out
}


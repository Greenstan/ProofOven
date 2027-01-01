use std::collections::BTreeSet;

use super::canon_ir::{CanonExpr, CanonStmt, is_internal_canon_callee};
use super::purity::is_pure_expr_with_params;

pub(super) fn collect_canon_expr_vars(expr: &CanonExpr, out: &mut BTreeSet<String>) {
    match expr {
        CanonExpr::Var(v) => {
            out.insert(v.clone());
        }
        CanonExpr::Unary { expr, .. } => collect_canon_expr_vars(expr, out),
        CanonExpr::Binary { lhs, rhs, .. } => {
            collect_canon_expr_vars(lhs, out);
            collect_canon_expr_vars(rhs, out);
        }
        CanonExpr::Call { callee, args } => {
            // RT4-W1-02: Track local closure / function-alias callees (and dotted receiver roots)
            // so `eliminate_dead_assigns` NEVER deletes live local closures like `f = |u| sk`.
            if !callee.is_empty() && !is_internal_canon_callee(callee) {
                out.insert(callee.clone());
                if let Some((root, _)) = callee.split_once('.') {
                    if !root.is_empty() {
                        out.insert(root.to_string());
                    }
                }
            }
            for a in args {
                collect_canon_expr_vars(a, out);
            }
        }
        CanonExpr::Tuple(args) => {
            for a in args {
                collect_canon_expr_vars(a, out);
            }
        }
        CanonExpr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_canon_expr_vars(cond, out);
            collect_canon_expr_vars(then_expr, out);
            collect_canon_expr_vars(else_expr, out);
        }
        CanonExpr::Lambda { params, body } => {
            let mut inner = BTreeSet::new();
            collect_canon_expr_vars(body, &mut inner);
            for p in params {
                inner.remove(p);
            }
            out.extend(inner);
        }
        CanonExpr::MatchArmAssign { target, value } => {
            if !target.is_empty() {
                out.insert(target.clone());
            }
            collect_canon_expr_vars(value, out);
        }
        CanonExpr::StmtMatch { scrutinee, arms } => {
            collect_canon_expr_vars(scrutinee, out);
            for arm in arms {
                collect_canon_expr_vars(arm, out);
            }
        }
        CanonExpr::BranchDepthCutoff { captured, .. } => {
            for c in captured {
                collect_canon_expr_vars(c, out);
            }
        }
        CanonExpr::Int(_) | CanonExpr::Bool(_) | CanonExpr::Str(_) => {}
    }
}

/// Backward liveness pass eliminating dead pure local assignments (`x = pure_rhs` where `x` is
/// never read afterwards). Effectful calls (`Assign` with effectful RHS or `Recv`) are NEVER eliminated!
pub(super) fn eliminate_dead_assigns(
    stmts: &[CanonStmt],
    live_out: &BTreeSet<String>,
    effect_params: &BTreeSet<String>,
) -> Vec<CanonStmt> {
    let mut live = live_out.clone();
    let mut rev_out = Vec::with_capacity(stmts.len());

    for s in stmts.iter().rev() {
        match s {
            CanonStmt::Assign { var, rhs } => {
                if !live.contains(var) && is_pure_expr_with_params(rhs, effect_params) {
                    // Dead pure local assignment eliminated!
                    continue;
                }
                live.remove(var);
                collect_canon_expr_vars(rhs, &mut live);
                rev_out.push(s.clone());
            }
            CanonStmt::Sample { var, dist } => {
                live.remove(var);
                collect_canon_expr_vars(dist, &mut live);
                rev_out.push(s.clone());
            }
            CanonStmt::Recv { var, source } => {
                // Effectful call (`<-`): NEVER dead-code-eliminated!
                live.remove(var);
                collect_canon_expr_vars(source, &mut live);
                rev_out.push(s.clone());
            }
            CanonStmt::Return(e) => {
                live.clear();
                if let Some(ex) = e {
                    collect_canon_expr_vars(ex, &mut live);
                }
                rev_out.push(s.clone());
            }
            CanonStmt::Verify { cond, .. } => {
                collect_canon_expr_vars(cond, &mut live);
                rev_out.push(s.clone());
            }
            CanonStmt::Send { msg, .. } => {
                collect_canon_expr_vars(msg, &mut live);
                rev_out.push(s.clone());
            }
            CanonStmt::LoopBarrier {
                var,
                prev_var,
                dep,
                ..
            } => {
                // Effectful post-loop state barrier: NEVER dead-code-eliminated!
                live.remove(var);
                live.insert(prev_var.clone());
                collect_canon_expr_vars(dep, &mut live);
                rev_out.push(s.clone());
            }
            CanonStmt::EffectExpr(e) => {
                collect_canon_expr_vars(e, &mut live);
                rev_out.push(s.clone());
            }
            CanonStmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let tb = eliminate_dead_assigns(then_branch, &live, effect_params);
                let eb = eliminate_dead_assigns(else_branch, &live, effect_params);
                let mut live_t = live.clone();
                collect_stmt_list_reads(&tb, &mut live_t);
                let mut live_e = live.clone();
                collect_stmt_list_reads(&eb, &mut live_e);
                live = live_t.union(&live_e).cloned().collect();
                collect_canon_expr_vars(cond, &mut live);
                rev_out.push(CanonStmt::If {
                    cond: cond.clone(),
                    then_branch: tb,
                    else_branch: eb,
                });
            }
            CanonStmt::For { var, iter, body } => {
                // Kimi:RT-1-45 / RT-1-46: Loops may execute 0 or >=1 times in a flat frame and
                // `alpha_rename_stmts` renames loop-body binders in a cloned `loop_env` disjoint
                // from post-loop `LoopBarrier` barriers. Never dead-eliminate assignments inside
                // a loop body, and keep all post-loop live vars + body reads live before the loop.
                let mut pre_loop = live.clone();
                collect_stmt_list_reads(body, &mut pre_loop);
                live.extend(pre_loop);
                collect_canon_expr_vars(iter, &mut live);
                rev_out.push(CanonStmt::For {
                    var: var.clone(),
                    iter: iter.clone(),
                    body: body.clone(),
                });
            }
            CanonStmt::While {
                cond,
                expected_iters,
                body,
            } => {
                let mut pre_loop = live.clone();
                collect_stmt_list_reads(body, &mut pre_loop);
                live.extend(pre_loop);
                collect_canon_expr_vars(cond, &mut live);
                if let Some(ei) = expected_iters {
                    collect_canon_expr_vars(ei, &mut live);
                }
                rev_out.push(CanonStmt::While {
                    cond: cond.clone(),
                    expected_iters: expected_iters.clone(),
                    body: body.clone(),
                });
            }
        }
    }

    rev_out.reverse();
    rev_out
}

pub(super) fn collect_stmt_list_reads(stmts: &[CanonStmt], live: &mut BTreeSet<String>) {
    for s in stmts.iter().rev() {
        match s {
            CanonStmt::Assign { var, rhs } => {
                live.remove(var);
                collect_canon_expr_vars(rhs, live);
            }
            CanonStmt::Sample { var, dist } => {
                live.remove(var);
                collect_canon_expr_vars(dist, live);
            }
            CanonStmt::Recv { var, source } => {
                live.remove(var);
                collect_canon_expr_vars(source, live);
            }
            CanonStmt::Return(e) => {
                if let Some(ex) = e {
                    collect_canon_expr_vars(ex, live);
                }
            }
            CanonStmt::Verify { cond, .. } => collect_canon_expr_vars(cond, live),
            CanonStmt::Send { msg, .. } => collect_canon_expr_vars(msg, live),
            CanonStmt::LoopBarrier {
                var,
                prev_var,
                dep,
                ..
            } => {
                live.remove(var);
                live.insert(prev_var.clone());
                collect_canon_expr_vars(dep, live);
            }
            CanonStmt::EffectExpr(e) => collect_canon_expr_vars(e, live),
            CanonStmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                // Kimi:RT-1-45: Compute liveness of each branch independently from the immutable
                // post-if snapshot, then take their union before adding condition reads.
                let post_if = live.clone();
                let mut live_then = post_if.clone();
                collect_stmt_list_reads(then_branch, &mut live_then);
                let mut live_else = post_if;
                collect_stmt_list_reads(else_branch, &mut live_else);
                *live = live_then.union(&live_else).cloned().collect();
                collect_canon_expr_vars(cond, live);
            }
            CanonStmt::For { var: _, iter, body } => {
                // Kimi:RT-1-45 / RT-1-46: `for` may run 0 or multiple times in a flat frame,
                // so preserve `post_for` (do NOT remove `var`!) and take the fixpoint of body reads.
                let mut acc = live.clone();
                loop {
                    let mut iter_live = acc.clone();
                    collect_stmt_list_reads(body, &mut iter_live);
                    let before = acc.len();
                    acc.extend(iter_live);
                    if acc.len() == before {
                        break;
                    }
                }
                collect_canon_expr_vars(iter, &mut acc);
                *live = acc;
            }
            CanonStmt::While {
                cond,
                expected_iters,
                body,
            } => {
                let mut acc = live.clone();
                collect_canon_expr_vars(cond, &mut acc);
                loop {
                    let mut iter_live = acc.clone();
                    collect_stmt_list_reads(body, &mut iter_live);
                    collect_canon_expr_vars(cond, &mut iter_live);
                    let before = acc.len();
                    acc.extend(iter_live);
                    if acc.len() == before {
                        break;
                    }
                }
                if let Some(ei) = expected_iters {
                    collect_canon_expr_vars(ei, &mut acc);
                }
                *live = acc;
            }
        }
    }
}

/// Collect all free variables of a statement block (variables read before any local binding).
pub(super) fn collect_free_vars_stmts(stmts: &[CanonStmt], bound: &BTreeSet<String>, free: &mut BTreeSet<String>) {
    let mut local_bound = bound.clone();
    for s in stmts {
        match s {
            CanonStmt::Assign { var, rhs } => {
                collect_free_vars_expr(rhs, &local_bound, free);
                local_bound.insert(var.clone());
            }
            CanonStmt::Sample { var, dist } => {
                collect_free_vars_expr(dist, &local_bound, free);
                local_bound.insert(var.clone());
            }
            CanonStmt::Recv { var, source } => {
                collect_free_vars_expr(source, &local_bound, free);
                local_bound.insert(var.clone());
            }
            CanonStmt::Return(e) => {
                if let Some(ex) = e {
                    collect_free_vars_expr(ex, &local_bound, free);
                }
            }
            CanonStmt::Verify { cond, .. } => collect_free_vars_expr(cond, &local_bound, free),
            CanonStmt::Send { msg, .. } => collect_free_vars_expr(msg, &local_bound, free),
            CanonStmt::LoopBarrier {
                var,
                prev_var,
                dep,
                ..
            } => {
                if !local_bound.contains(prev_var) {
                    free.insert(prev_var.clone());
                }
                collect_free_vars_expr(dep, &local_bound, free);
                local_bound.insert(var.clone());
            }
            CanonStmt::EffectExpr(e) => collect_free_vars_expr(e, &local_bound, free),
            CanonStmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                collect_free_vars_expr(cond, &local_bound, free);
                collect_free_vars_stmts(then_branch, &local_bound, free);
                collect_free_vars_stmts(else_branch, &local_bound, free);
            }
            CanonStmt::For { var, iter, body } => {
                collect_free_vars_expr(iter, &local_bound, free);
                let mut inner = local_bound.clone();
                inner.insert(var.clone());
                collect_free_vars_stmts(body, &inner, free);
            }
            CanonStmt::While {
                cond,
                expected_iters,
                body,
            } => {
                collect_free_vars_expr(cond, &local_bound, free);
                if let Some(ei) = expected_iters {
                    collect_free_vars_expr(ei, &local_bound, free);
                }
                collect_free_vars_stmts(body, &local_bound, free);
            }
        }
    }
}

pub(super) fn collect_free_vars_expr(expr: &CanonExpr, bound: &BTreeSet<String>, free: &mut BTreeSet<String>) {
    match expr {
        CanonExpr::Var(v) => {
            if !bound.contains(v) {
                free.insert(v.clone());
            }
        }
        CanonExpr::Unary { expr, .. } => collect_free_vars_expr(expr, bound, free),
        CanonExpr::Binary { lhs, rhs, .. } => {
            collect_free_vars_expr(lhs, bound, free);
            collect_free_vars_expr(rhs, bound, free);
        }
        CanonExpr::Call { callee, args } => {
            if !callee.is_empty() && !is_internal_canon_callee(callee) {
                if !bound.contains(callee) {
                    free.insert(callee.clone());
                }
                if let Some((root, _)) = callee.split_once('.') {
                    if !root.is_empty() && !bound.contains(root) {
                        free.insert(root.to_string());
                    }
                }
            }
            for a in args {
                collect_free_vars_expr(a, bound, free);
            }
        }
        CanonExpr::Tuple(args) => {
            for a in args {
                collect_free_vars_expr(a, bound, free);
            }
        }
        CanonExpr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_free_vars_expr(cond, bound, free);
            collect_free_vars_expr(then_expr, bound, free);
            collect_free_vars_expr(else_expr, bound, free);
        }
        CanonExpr::Lambda { params, body } => {
            let mut inner = bound.clone();
            for p in params {
                inner.insert(p.clone());
            }
            collect_free_vars_expr(body, &inner, free);
        }
        CanonExpr::MatchArmAssign { target, value } => {
            if !target.is_empty() && !bound.contains(target) {
                free.insert(target.clone());
            }
            collect_free_vars_expr(value, bound, free);
        }
        CanonExpr::StmtMatch { scrutinee, arms } => {
            collect_free_vars_expr(scrutinee, bound, free);
            for arm in arms {
                collect_free_vars_expr(arm, bound, free);
            }
        }
        CanonExpr::BranchDepthCutoff { captured, .. } => {
            for c in captured {
                collect_free_vars_expr(c, bound, free);
            }
        }
        CanonExpr::Int(_) | CanonExpr::Bool(_) | CanonExpr::Str(_) => {}
    }
}


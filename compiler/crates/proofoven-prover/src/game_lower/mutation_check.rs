use std::collections::BTreeSet;

use super::canon_ir::{CanonExpr, CanonStmt};
use super::deep_crypto::DeepCryptoExpr;
use super::loops::collect_stmts_assigned_vars;

pub(super) fn collect_expr_arm_assigns(expr: &CanonExpr, out: &mut BTreeSet<String>) {
    match expr {
        CanonExpr::MatchArmAssign { target, value } => {
            if !target.is_empty() {
                out.insert(target.clone());
            }
            collect_expr_arm_assigns(value, out);
        }
        CanonExpr::StmtMatch { scrutinee, arms } => {
            collect_expr_arm_assigns(scrutinee, out);
            for arm in arms {
                collect_expr_arm_assigns(arm, out);
            }
        }
        CanonExpr::BranchDepthCutoff { captured, .. } => {
            for c in captured {
                collect_expr_arm_assigns(c, out);
            }
        }
        CanonExpr::Call { args, .. } => {
            for a in args {
                collect_expr_arm_assigns(a, out);
            }
        }
        CanonExpr::Unary { expr, .. } => collect_expr_arm_assigns(expr, out),
        CanonExpr::Binary { lhs, rhs, .. } => {
            collect_expr_arm_assigns(lhs, out);
            collect_expr_arm_assigns(rhs, out);
        }
        CanonExpr::Tuple(xs) => {
            for x in xs {
                collect_expr_arm_assigns(x, out);
            }
        }
        CanonExpr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_expr_arm_assigns(cond, out);
            collect_expr_arm_assigns(then_expr, out);
            collect_expr_arm_assigns(else_expr, out);
        }
        CanonExpr::Lambda { body, .. } => collect_expr_arm_assigns(body, out),
        CanonExpr::Int(_) | CanonExpr::Bool(_) | CanonExpr::Str(_) | CanonExpr::Var(_) => {}
    }
}

fn expr_contains_stmt_match(expr: &CanonExpr) -> bool {
    match expr {
        CanonExpr::StmtMatch { .. } => true,
        CanonExpr::MatchArmAssign { value, .. } => expr_contains_stmt_match(value),
        CanonExpr::BranchDepthCutoff { captured, .. } => {
            captured.iter().any(expr_contains_stmt_match)
        }
        CanonExpr::Call { args, .. } => args.iter().any(expr_contains_stmt_match),
        CanonExpr::Unary { expr, .. } => expr_contains_stmt_match(expr),
        CanonExpr::Binary { lhs, rhs, .. } => {
            expr_contains_stmt_match(lhs) || expr_contains_stmt_match(rhs)
        }
        CanonExpr::Tuple(xs) => xs.iter().any(expr_contains_stmt_match),
        CanonExpr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            expr_contains_stmt_match(cond)
                || expr_contains_stmt_match(then_expr)
                || expr_contains_stmt_match(else_expr)
        }
        CanonExpr::Lambda { body, .. } => expr_contains_stmt_match(body),
        CanonExpr::Int(_) | CanonExpr::Bool(_) | CanonExpr::Str(_) | CanonExpr::Var(_) => false,
    }
}

fn stmts_contains_stmt_match(stmts: &[CanonStmt]) -> bool {
    stmts.iter().any(|s| match s {
        CanonStmt::Assign { rhs, .. } => expr_contains_stmt_match(rhs),
        CanonStmt::Sample { dist, .. } => expr_contains_stmt_match(dist),
        CanonStmt::Recv { source, .. } => expr_contains_stmt_match(source),
        CanonStmt::Return(e) => e.as_ref().is_some_and(expr_contains_stmt_match),
        CanonStmt::Verify { cond, .. } => expr_contains_stmt_match(cond),
        CanonStmt::Send { msg, .. } => expr_contains_stmt_match(msg),
        CanonStmt::LoopBarrier { dep, .. } => expr_contains_stmt_match(dep),
        CanonStmt::EffectExpr(e) => expr_contains_stmt_match(e),
        CanonStmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_contains_stmt_match(cond)
                || stmts_contains_stmt_match(then_branch)
                || stmts_contains_stmt_match(else_branch)
        }
        CanonStmt::For { iter, body, .. } => {
            expr_contains_stmt_match(iter) || stmts_contains_stmt_match(body)
        }
        CanonStmt::While {
            cond,
            expected_iters,
            body,
        } => {
            expr_contains_stmt_match(cond)
                || expected_iters.as_ref().is_some_and(expr_contains_stmt_match)
                || stmts_contains_stmt_match(body)
        }
    })
}

pub(super) fn stmts_mutates_var(stmts: &[CanonStmt], target: &str) -> bool {
    // Conservatively treat any `StmtMatch` in `stmts` as potentially mutating `target`
    // (covers direct assignments, nested `if`/`for`/`while`/`sample` inside match arms).
    if stmts_contains_stmt_match(stmts) {
        return true;
    }
    let mut assigned = BTreeSet::new();
    collect_stmts_assigned_vars(stmts, &mut assigned);
    assigned.contains(target)
}

pub(super) fn expr_calls_var(e: &DeepCryptoExpr, var: &str) -> bool {
    match e {
        DeepCryptoExpr::Var(_) | DeepCryptoExpr::Const(_) => false,
        DeepCryptoExpr::UnOp(_, inner) => expr_calls_var(inner, var),
        DeepCryptoExpr::BinOp(_, l, r) => expr_calls_var(l, var) || expr_calls_var(r, var),
        DeepCryptoExpr::LetBind(y, r, b) => {
            expr_calls_var(r, var) || (y != var && expr_calls_var(b, var))
        }
        DeepCryptoExpr::Sample(y, _, b) => y != var && expr_calls_var(b, var),
        DeepCryptoExpr::App(f, args) => {
            if f == var || f.split_once('.').is_some_and(|(root, _)| root == var) {
                return true;
            }
            if f == "effect_bind" && args.len() == 3 {
                if let DeepCryptoExpr::Var(y) = &args[0] {
                    return expr_calls_var(&args[1], var)
                        || (y != var && expr_calls_var(&args[2], var));
                }
            }
            args.iter().any(|a| expr_calls_var(a, var))
        }
    }
}

pub(super) fn is_group_sample_dist(dist: &CanonExpr) -> bool {
    match dist {
        CanonExpr::Var(s) => matches!(s.as_str(), "G" | "G1" | "G2" | "GT" | "Group" | "GroupElem"),
        CanonExpr::Call { callee, args } => {
            let low = callee.to_ascii_lowercase();
            matches!(
                low.as_str(),
                "$field$elem"
                    | "$field$element"
                    | "$field$point"
                    | "$field$g1"
                    | "$field$g2"
                    | "$field$gt"
            ) && args.len() == 1
        }
        _ => false,
    }
}


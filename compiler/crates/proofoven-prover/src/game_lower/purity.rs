use std::collections::BTreeSet;

use super::canon_ir::{CanonBinOp, CanonExpr, CanonStmt, CanonUnaryOp};
use super::impure_fns::is_pure_method_namespace;

// ============================================================================
// 4. ProofFrog-Style Idempotent Canonicalization Passes
// ============================================================================

/// Returns `true` if `expr` is side-effect-free (no adversary, oracle, randomized, or stateful calls).
/// Spec 15 F2: Any call whose receiver is a game parameter (`A.guess`, `A.first`, `A.second`, `A(...)`),
/// any dotted method call on an object/adversary/oracle (except pure field projections `field.*` and
/// deterministic math/byte namespaces), or any oracle/randomized call is EFFECTFUL.
pub(super) fn is_pure_expr_with_params(expr: &CanonExpr, effect_params: &BTreeSet<String>) -> bool {
    match expr {
        CanonExpr::Int(_) | CanonExpr::Bool(_) | CanonExpr::Str(_) | CanonExpr::Var(_) => true,
        CanonExpr::Unary { expr, .. } => is_pure_expr_with_params(expr, effect_params),
        CanonExpr::Binary { lhs, rhs, .. } => {
            is_pure_expr_with_params(lhs, effect_params)
                && is_pure_expr_with_params(rhs, effect_params)
        }
        CanonExpr::Tuple(xs) => xs
            .iter()
            .all(|x| is_pure_expr_with_params(x, effect_params)),
        CanonExpr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            is_pure_expr_with_params(cond, effect_params)
                && is_pure_expr_with_params(then_expr, effect_params)
                && is_pure_expr_with_params(else_expr, effect_params)
        }
        CanonExpr::Lambda { params, body } => {
            // DS:EXT-GW5-129: NEVER treat lambdas as unconditionally pure! Recursively inspect
            // the body with the lambda's own parameters treated as potentially effectful callables.
            let mut inner = effect_params.clone();
            for p in params {
                inner.insert(p.clone());
            }
            is_pure_expr_with_params(body, &inner)
        }
        CanonExpr::MatchArmAssign { .. }
        | CanonExpr::StmtMatch { .. }
        | CanonExpr::BranchDepthCutoff { .. } => false,
        CanonExpr::Call { callee, args } => {
            let base_callee = callee
                .split_once("$eff_")
                .map(|(b, _)| b)
                .unwrap_or(callee.as_str());
            if effect_params.contains(base_callee) {
                return false;
            }
            // DS:EXT-GW5-129: Dynamic `$apply` calls are IMPURE unless the callee is statically
            // a lambda whose body is proven pure (with its own params treated as dynamic).
            if base_callee == "$apply" {
                let Some(CanonExpr::Lambda { params, body }) = args.first() else {
                    return false;
                };
                let mut inner = effect_params.clone();
                for p in params {
                    inner.insert(p.clone());
                }
                return is_pure_expr_with_params(body, &inner)
                    && args[1..]
                        .iter()
                        .all(|a| is_pure_expr_with_params(a, effect_params));
            }
            // Reserved `$field$<f>` projections are pure if their base argument is pure.
            if base_callee.starts_with("$field$") {
                return args
                    .iter()
                    .all(|a| is_pure_expr_with_params(a, effect_params));
            }
            if let Some((recv, _method)) = base_callee.split_once('.') {
                if effect_params.contains(recv) {
                    return false;
                }
                // Known pure namespaces remain pure; all other object/adversary/oracle method calls
                // (e.g. `A.guess`, `A.first`, `A.second`, `O.query`, `RO.eval`, `Adv.run`) are EFFECTFUL.
                if !is_pure_method_namespace(recv) {
                    return false;
                }
            }
            let low = base_callee.to_ascii_lowercase();
            let effectful = low.starts_with("oracle")
                || low.starts_with("ro.")
                || low.starts_with("__on_")
                || low.starts_with("__stmt_")
                || low.starts_with("__lambda_")
                || low.starts_with("$arm_")
                || low.starts_with("$loop_")
                || low.starts_with("$opaque_")
                || low.starts_with("$using_")
                || low.starts_with("$method$")
                || low.starts_with("adv_")
                || low == "adv"
                || low == "$match_arm"
                || low == "$prob"
                || low == "$realizes"
                || low == "$indiff"
                || low == "$list_comp"
                || low == "$set_comp"
                || low == "$tbl_upd"
                || low == "$field_upd"
                || low == "tbl_upd"
                || low == "field_upd"
                || low.contains("reprogram")
                || low.contains("query")
                || low.contains("send")
                || low.contains("deliver")
                || low.contains("abort")
                || low.contains("sample_inline")
                || low.contains("write")
                || low.contains("put")
                || low.contains("update")
                || low.contains("recv")
                || low.contains("random")
                || low.contains("rand_")
                || low == "rand"
                || low == "assert"
                || low == "verify"
                || low == "print"
                || low == "log"
                || low == "leak"
                || low == "sample"
                || low.starts_with("sample_");
            !effectful
                && args
                    .iter()
                    .all(|a| is_pure_expr_with_params(a, effect_params))
        }
    }
}

/// Normalize expressions: double negation, boolean identities, commutative operand sorting
/// (ONLY on pure sub-expressions so effectful calls are never reordered!), and constant `IfExpr` folding.
pub fn normalize_canon_expr(expr: &CanonExpr) -> CanonExpr {
    let empty = BTreeSet::new();
    normalize_canon_expr_with_params(expr, &empty)
}

fn normalize_canon_expr_with_params(
    expr: &CanonExpr,
    effect_params: &BTreeSet<String>,
) -> CanonExpr {
    match expr {
        CanonExpr::Unary { op, expr: inner } => {
            let e = normalize_canon_expr_with_params(inner, effect_params);
            match (*op, e) {
                (CanonUnaryOp::Not, CanonExpr::Bool(b)) => CanonExpr::Bool(!b),
                (
                    CanonUnaryOp::Not,
                    CanonExpr::Unary {
                        op: CanonUnaryOp::Not,
                        expr: inner2,
                    },
                ) => *inner2,
                (
                    CanonUnaryOp::Not,
                    CanonExpr::Binary {
                        op: CanonBinOp::Eq,
                        lhs,
                        rhs,
                    },
                ) => normalize_canon_expr_with_params(
                    &CanonExpr::Binary {
                        op: CanonBinOp::Ne,
                        lhs,
                        rhs,
                    },
                    effect_params,
                ),
                (
                    CanonUnaryOp::Not,
                    CanonExpr::Binary {
                        op: CanonBinOp::Ne,
                        lhs,
                        rhs,
                    },
                ) => normalize_canon_expr_with_params(
                    &CanonExpr::Binary {
                        op: CanonBinOp::Eq,
                        lhs,
                        rhs,
                    },
                    effect_params,
                ),
                (
                    CanonUnaryOp::Neg,
                    CanonExpr::Unary {
                        op: CanonUnaryOp::Neg,
                        expr: inner2,
                    },
                ) => *inner2,
                (
                    CanonUnaryOp::BitNot,
                    CanonExpr::Unary {
                        op: CanonUnaryOp::BitNot,
                        expr: inner2,
                    },
                ) => *inner2,
                (op2, e2) => CanonExpr::Unary {
                    op: op2,
                    expr: Box::new(e2),
                },
            }
        }
        CanonExpr::Binary { op, lhs, rhs } => {
            let mut l = normalize_canon_expr_with_params(lhs, effect_params);
            let mut r = normalize_canon_expr_with_params(rhs, effect_params);
            if op.is_commutative()
                && is_pure_expr_with_params(&l, effect_params)
                && is_pure_expr_with_params(&r, effect_params)
                && l > r
            {
                std::mem::swap(&mut l, &mut r);
            }
            CanonExpr::Binary {
                op: *op,
                lhs: Box::new(l),
                rhs: Box::new(r),
            }
        }
        CanonExpr::Call { callee, args } => CanonExpr::Call {
            callee: callee.clone(),
            args: args
                .iter()
                .map(|a| normalize_canon_expr_with_params(a, effect_params))
                .collect(),
        },
        CanonExpr::Tuple(xs) => CanonExpr::Tuple(
            xs.iter()
                .map(|x| normalize_canon_expr_with_params(x, effect_params))
                .collect(),
        ),
        CanonExpr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            let c = normalize_canon_expr_with_params(cond, effect_params);
            let t = normalize_canon_expr_with_params(then_expr, effect_params);
            let e = normalize_canon_expr_with_params(else_expr, effect_params);
            match c {
                CanonExpr::Bool(true) => t,
                CanonExpr::Bool(false) => e,
                CanonExpr::Unary {
                    op: CanonUnaryOp::Not,
                    expr: inner_c,
                } => CanonExpr::IfExpr {
                    cond: inner_c,
                    then_expr: Box::new(e),
                    else_expr: Box::new(t),
                },
                other => {
                    if t == e && is_pure_expr_with_params(&other, effect_params) {
                        t
                    } else {
                        CanonExpr::IfExpr {
                            cond: Box::new(other),
                            then_expr: Box::new(t),
                            else_expr: Box::new(e),
                        }
                    }
                }
            }
        }
        CanonExpr::Lambda { params, body } => CanonExpr::Lambda {
            params: params.clone(),
            body: Box::new(normalize_canon_expr_with_params(body, effect_params)),
        },
        CanonExpr::MatchArmAssign { target, value } => CanonExpr::MatchArmAssign {
            target: target.clone(),
            value: Box::new(normalize_canon_expr_with_params(value, effect_params)),
        },
        CanonExpr::StmtMatch { scrutinee, arms } => CanonExpr::StmtMatch {
            scrutinee: Box::new(normalize_canon_expr_with_params(scrutinee, effect_params)),
            arms: arms
                .iter()
                .map(|arm| normalize_canon_expr_with_params(arm, effect_params))
                .collect(),
        },
        CanonExpr::BranchDepthCutoff { depth, captured } => CanonExpr::BranchDepthCutoff {
            depth: *depth,
            captured: captured
                .iter()
                .map(|c| normalize_canon_expr_with_params(c, effect_params))
                .collect(),
        },
        CanonExpr::Int(_) | CanonExpr::Bool(_) | CanonExpr::Str(_) | CanonExpr::Var(_) => {
            expr.clone()
        }
    }
}

/// Branch normalization pass over statements.
pub(super) fn normalize_branches(stmts: &[CanonStmt], effect_params: &BTreeSet<String>) -> Vec<CanonStmt> {
    let mut out = Vec::with_capacity(stmts.len());
    for s in stmts {
        match s {
            CanonStmt::Assign { var, rhs } => out.push(CanonStmt::Assign {
                var: var.clone(),
                rhs: normalize_canon_expr_with_params(rhs, effect_params),
            }),
            CanonStmt::Sample { var, dist } => out.push(CanonStmt::Sample {
                var: var.clone(),
                dist: normalize_canon_expr_with_params(dist, effect_params),
            }),
            CanonStmt::Recv { var, source } => out.push(CanonStmt::Recv {
                var: var.clone(),
                source: normalize_canon_expr_with_params(source, effect_params),
            }),
            CanonStmt::Return(e) => {
                out.push(CanonStmt::Return(
                    e.as_ref()
                        .map(|ex| normalize_canon_expr_with_params(ex, effect_params)),
                ));
            }
            CanonStmt::Verify { cond, abort_msg } => out.push(CanonStmt::Verify {
                cond: normalize_canon_expr_with_params(cond, effect_params),
                abort_msg: abort_msg.clone(),
            }),
            CanonStmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let c = normalize_canon_expr_with_params(cond, effect_params);
                let tb = normalize_branches(then_branch, effect_params);
                let eb = normalize_branches(else_branch, effect_params);
                match c {
                    CanonExpr::Bool(true) => out.extend(tb),
                    CanonExpr::Bool(false) => out.extend(eb),
                    CanonExpr::Unary {
                        op: CanonUnaryOp::Not,
                        expr: inner_c,
                    } if !eb.is_empty() => {
                        out.push(CanonStmt::If {
                            cond: *inner_c,
                            then_branch: eb,
                            else_branch: tb,
                        });
                    }
                    other => {
                        if tb == eb && is_pure_expr_with_params(&other, effect_params) {
                            out.extend(tb);
                        } else if tb.is_empty()
                            && eb.is_empty()
                            && is_pure_expr_with_params(&other, effect_params)
                        {
                            // Dead pure empty branch eliminated
                        } else {
                            out.push(CanonStmt::If {
                                cond: other,
                                then_branch: tb,
                                else_branch: eb,
                            });
                        }
                    }
                }
            }
            CanonStmt::For { var, iter, body } => out.push(CanonStmt::For {
                var: var.clone(),
                iter: normalize_canon_expr_with_params(iter, effect_params),
                body: normalize_branches(body, effect_params),
            }),
            CanonStmt::While {
                cond,
                expected_iters,
                body,
            } => out.push(CanonStmt::While {
                cond: normalize_canon_expr_with_params(cond, effect_params),
                expected_iters: expected_iters
                    .as_ref()
                    .map(|ex| normalize_canon_expr_with_params(ex, effect_params)),
                body: normalize_branches(body, effect_params),
            }),
            CanonStmt::Send { to, msg } => out.push(CanonStmt::Send {
                to: to.clone(),
                msg: normalize_canon_expr_with_params(msg, effect_params),
            }),
            CanonStmt::LoopBarrier {
                var,
                prev_var,
                indexed,
                dep,
            } => out.push(CanonStmt::LoopBarrier {
                var: var.clone(),
                prev_var: prev_var.clone(),
                indexed: *indexed,
                dep: normalize_canon_expr_with_params(dep, effect_params),
            }),
            CanonStmt::EffectExpr(e) => {
                let ne = normalize_canon_expr_with_params(e, effect_params);
                if !is_pure_expr_with_params(&ne, effect_params) {
                    out.push(CanonStmt::EffectExpr(ne));
                }
            }
        }
    }
    out
}


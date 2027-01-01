use proofoven_syntax::*;
use std::collections::BTreeMap;

use crate::lower::collect_pattern_idents;

use super::decreases_check::{NonnegCtx, RecursiveCallSite};
use super::decreases_expr::{collect_scope_calls_expr, substitute_locals};
use super::decreases_scc::stmt_always_exits;

pub(super) fn collect_scope_calls(
    fn_idx_by_name: &BTreeMap<&str, usize>,
    stmts: &[Spanned<Stmt>],
    local_defs: &mut BTreeMap<String, Expr>,
    nonneg: &mut NonnegCtx,
    out: &mut Vec<RecursiveCallSite>,
) {
    for stmt in stmts {
        match &stmt.node {
            Stmt::Assign { pattern, value, .. } => {
                collect_scope_calls_expr(
                    fn_idx_by_name,
                    &value.node,
                    value.span,
                    local_defs,
                    nonneg,
                    out,
                );
                let resolved_val = substitute_locals(&value.node, local_defs, 4);
                match pattern {
                    Pattern::Ident(var) => {
                        local_defs.insert(var.clone(), resolved_val);
                        nonneg.invalidate(var);
                    }
                    other => {
                        let mut bound = Vec::new();
                        collect_pattern_idents(other, &mut bound);
                        for b in bound {
                            local_defs.remove(&b);
                            nonneg.invalidate(&b);
                        }
                    }
                }
            }
            Stmt::Sample { pattern, dist } => {
                collect_scope_calls_expr(
                    fn_idx_by_name,
                    &dist.node,
                    dist.span,
                    local_defs,
                    nonneg,
                    out,
                );
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                for b in bound {
                    local_defs.remove(&b);
                    nonneg.invalidate(&b);
                }
            }
            Stmt::Recv {
                pattern, source, ..
            } => {
                collect_scope_calls_expr(
                    fn_idx_by_name,
                    &source.node,
                    source.span,
                    local_defs,
                    nonneg,
                    out,
                );
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                for b in bound {
                    local_defs.remove(&b);
                    nonneg.invalidate(&b);
                }
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                collect_scope_calls_expr(
                    fn_idx_by_name,
                    &cond.node,
                    cond.span,
                    local_defs,
                    nonneg,
                    out,
                );
                nonneg.extract_cond(&cond.node, false);
            }
            Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => {
                collect_scope_calls_expr(
                    fn_idx_by_name,
                    &e.node,
                    e.span,
                    local_defs,
                    nonneg,
                    out,
                );
            }
            Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
                collect_scope_calls_expr(
                    fn_idx_by_name,
                    &msg.node,
                    msg.span,
                    local_defs,
                    nonneg,
                    out,
                );
            }
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
                collect_scope_calls_expr(
                    fn_idx_by_name,
                    &e.node,
                    e.span,
                    local_defs,
                    nonneg,
                    out,
                );
            }
            Stmt::Print(xs) | Stmt::Log(xs) => {
                for x in xs {
                    collect_scope_calls_expr(
                        fn_idx_by_name,
                        &x.node,
                        x.span,
                        local_defs,
                        nonneg,
                        out,
                    );
                }
            }
            Stmt::For { var, iter, body } => {
                collect_scope_calls_expr(
                    fn_idx_by_name,
                    &iter.node,
                    iter.span,
                    local_defs,
                    nonneg,
                    out,
                );
                let mut loop_defs = local_defs.clone();
                let mut loop_nonneg = nonneg.clone();
                let mut bound = Vec::new();
                collect_pattern_idents(var, &mut bound);
                for b in bound {
                    loop_defs.remove(&b);
                    loop_nonneg.invalidate(&b);
                }
                invalidate_mutated_locals(body, &mut loop_defs);
                invalidate_mutated_nonneg(body, &mut loop_nonneg);
                collect_scope_calls(fn_idx_by_name, body, &mut loop_defs, &mut loop_nonneg, out);
                invalidate_mutated_locals(body, local_defs);
                invalidate_mutated_nonneg(body, nonneg);
            }
            Stmt::While { cond, body, .. } => {
                invalidate_mutated_locals(body, local_defs);
                invalidate_mutated_nonneg(body, nonneg);
                collect_scope_calls_expr(
                    fn_idx_by_name,
                    &cond.node,
                    cond.span,
                    local_defs,
                    nonneg,
                    out,
                );
                let mut loop_defs = local_defs.clone();
                let mut loop_nonneg = nonneg.clone();
                loop_nonneg.extract_cond(&cond.node, false);
                collect_scope_calls(fn_idx_by_name, body, &mut loop_defs, &mut loop_nonneg, out);
                invalidate_mutated_locals(body, local_defs);
                invalidate_mutated_nonneg(body, nonneg);
            }
            Stmt::Loop { body } => {
                invalidate_mutated_locals(body, local_defs);
                invalidate_mutated_nonneg(body, nonneg);
                let mut loop_defs = local_defs.clone();
                let mut loop_nonneg = nonneg.clone();
                collect_scope_calls(fn_idx_by_name, body, &mut loop_defs, &mut loop_nonneg, out);
                invalidate_mutated_locals(body, local_defs);
                invalidate_mutated_nonneg(body, nonneg);
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                collect_scope_calls_expr(
                    fn_idx_by_name,
                    &cond.node,
                    cond.span,
                    local_defs,
                    nonneg,
                    out,
                );
                let mut then_defs = local_defs.clone();
                let mut then_nonneg = nonneg.clone();
                then_nonneg.extract_cond(&cond.node, false);
                collect_scope_calls(
                    fn_idx_by_name,
                    then_branch,
                    &mut then_defs,
                    &mut then_nonneg,
                    out,
                );
                let then_exits = stmt_always_exits(then_branch);
                if let Some(eb) = else_branch {
                    let mut else_defs = local_defs.clone();
                    let mut else_nonneg = nonneg.clone();
                    else_nonneg.extract_cond(&cond.node, true);
                    collect_scope_calls(fn_idx_by_name, eb, &mut else_defs, &mut else_nonneg, out);
                    let else_exits = stmt_always_exits(eb);
                    local_defs.retain(|k, v| {
                        then_defs.get(k) == Some(v) && else_defs.get(k) == Some(v)
                    });
                    if then_exits && !else_exits {
                        *nonneg = else_nonneg;
                    } else if else_exits && !then_exits {
                        *nonneg = then_nonneg;
                    } else {
                        invalidate_mutated_nonneg(then_branch, nonneg);
                        invalidate_mutated_nonneg(eb, nonneg);
                    }
                } else if then_exits {
                    nonneg.extract_cond(&cond.node, true);
                } else {
                    invalidate_mutated_locals(then_branch, local_defs);
                    invalidate_mutated_nonneg(then_branch, nonneg);
                }
            }
            Stmt::Match { scrutinee, arms } => {
                collect_scope_calls_expr(
                    fn_idx_by_name,
                    &scrutinee.node,
                    scrutinee.span,
                    local_defs,
                    nonneg,
                    out,
                );
                for (pat, arm_body) in arms {
                    let mut arm_defs = local_defs.clone();
                    let mut arm_nonneg = nonneg.clone();
                    let mut bound = Vec::new();
                    collect_pattern_idents(pat, &mut bound);
                    for b in bound {
                        arm_defs.remove(&b);
                        arm_nonneg.invalidate(&b);
                    }
                    collect_scope_calls(
                        fn_idx_by_name,
                        arm_body,
                        &mut arm_defs,
                        &mut arm_nonneg,
                        out,
                    );
                    invalidate_mutated_locals(arm_body, local_defs);
                    invalidate_mutated_nonneg(arm_body, nonneg);
                }
            }
            _ => {}
        }
    }
}

fn invalidate_mutated_nonneg(stmts: &[Spanned<Stmt>], nonneg: &mut NonnegCtx) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, .. }
            | Stmt::Sample { pattern, .. }
            | Stmt::Recv { pattern, .. } => {
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                for b in bound {
                    nonneg.invalidate(&b);
                }
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                invalidate_mutated_nonneg(body, nonneg);
            }
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                invalidate_mutated_nonneg(then_branch, nonneg);
                if let Some(eb) = else_branch {
                    invalidate_mutated_nonneg(eb, nonneg);
                }
            }
            Stmt::Match { arms, .. } => {
                for (_, b) in arms {
                    invalidate_mutated_nonneg(b, nonneg);
                }
            }
            _ => {}
        }
    }
}

fn invalidate_mutated_locals(stmts: &[Spanned<Stmt>], defs: &mut BTreeMap<String, Expr>) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, .. }
            | Stmt::Sample { pattern, .. }
            | Stmt::Recv { pattern, .. } => {
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                for b in bound {
                    defs.remove(&b);
                }
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                invalidate_mutated_locals(body, defs);
            }
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                invalidate_mutated_locals(then_branch, defs);
                if let Some(eb) = else_branch {
                    invalidate_mutated_locals(eb, defs);
                }
            }
            Stmt::Match { arms, .. } => {
                for (_, b) in arms {
                    invalidate_mutated_locals(b, defs);
                }
            }
            _ => {}
        }
    }
}


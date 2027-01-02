use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use crate::lower::collect_pattern_idents;

use super::decreases_check::{NonnegCtx, RecursiveCallSite};
use super::decreases_expr::{collect_scope_calls_expr, resolve_dec_callee_targets, substitute_locals};
use super::decreases_scc::stmt_always_exits;

pub(super) fn merge_alias_sets(
    dst: &mut BTreeMap<String, BTreeSet<usize>>,
    src: &BTreeMap<String, BTreeSet<usize>>,
) {
    for (k, vs) in src {
        dst.entry(k.clone()).or_default().extend(vs.iter().copied());
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn collect_scope_calls(
    fn_idx_by_qname: &BTreeMap<String, usize>,
    scope_path: &[String],
    param_calls_by_fn: &[BTreeSet<usize>],
    stmts: &[Spanned<Stmt>],
    local_defs: &mut BTreeMap<String, Expr>,
    fn_aliases: &mut BTreeMap<String, BTreeSet<usize>>,
    nonneg: &mut NonnegCtx,
    out: &mut Vec<RecursiveCallSite>,
) {
    for stmt in stmts {
        match &stmt.node {
            Stmt::Assign { pattern, value, .. } => {
                collect_scope_calls_expr(
                    fn_idx_by_qname, scope_path, param_calls_by_fn, &value.node, value.span,
                    local_defs, fn_aliases, nonneg, out,
                );
                let resolved_val = substitute_locals(&value.node, local_defs, 8);
                match pattern {
                    Pattern::Ident(var) => {
                        let mut targets = BTreeSet::new();
                        resolve_dec_callee_targets(&resolved_val, scope_path, fn_idx_by_qname, fn_aliases, &mut targets);
                        if targets.is_empty() {
                            fn_aliases.remove(var);
                        } else {
                            fn_aliases.insert(var.clone(), targets);
                        }
                        local_defs.insert(var.clone(), resolved_val);
                        nonneg.invalidate(var);
                    }
                    other => {
                        let mut bound = Vec::new();
                        collect_pattern_idents(other, &mut bound);
                        for b in bound {
                            local_defs.remove(&b);
                            fn_aliases.remove(&b);
                            nonneg.invalidate(&b);
                        }
                    }
                }
            }
            Stmt::Sample { pattern, dist, .. } => {
                collect_scope_calls_expr(
                    fn_idx_by_qname, scope_path, param_calls_by_fn, &dist.node, dist.span,
                    local_defs, fn_aliases, nonneg, out,
                );
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                for b in bound {
                    local_defs.remove(&b);
                    fn_aliases.remove(&b);
                    nonneg.invalidate(&b);
                }
            }
            Stmt::Recv { pattern, source, .. } => {
                collect_scope_calls_expr(
                    fn_idx_by_qname, scope_path, param_calls_by_fn, &source.node, source.span,
                    local_defs, fn_aliases, nonneg, out,
                );
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                for b in bound {
                    local_defs.remove(&b);
                    fn_aliases.remove(&b);
                    nonneg.invalidate(&b);
                }
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                collect_scope_calls_expr(
                    fn_idx_by_qname, scope_path, param_calls_by_fn, &cond.node, cond.span,
                    local_defs, fn_aliases, nonneg, out,
                );
                nonneg.extract_cond(&cond.node, false);
            }
            Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) | Stmt::Deliver { msg: e, .. } | Stmt::Send { msg: e, .. } => {
                collect_scope_calls_expr(
                    fn_idx_by_qname, scope_path, param_calls_by_fn, &e.node, e.span,
                    local_defs, fn_aliases, nonneg, out,
                );
            }
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
                collect_scope_calls_expr(
                    fn_idx_by_qname, scope_path, param_calls_by_fn, &e.node, e.span,
                    local_defs, fn_aliases, nonneg, out,
                );
            }
            Stmt::Print(xs) | Stmt::Log(xs) => {
                for x in xs {
                    collect_scope_calls_expr(
                        fn_idx_by_qname, scope_path, param_calls_by_fn, &x.node, x.span,
                        local_defs, fn_aliases, nonneg, out,
                    );
                }
            }
            Stmt::Leak(args) | Stmt::Plot { args } => {
                for a in args {
                    collect_scope_calls_expr(
                        fn_idx_by_qname, scope_path, param_calls_by_fn, &a.value.node, a.value.span,
                        local_defs, fn_aliases, nonneg, out,
                    );
                }
            }
            Stmt::StepRound { round } => {
                collect_scope_calls_expr(
                    fn_idx_by_qname, scope_path, param_calls_by_fn, &round.node, round.span,
                    local_defs, fn_aliases, nonneg, out,
                );
            }
            Stmt::Time { expr, iters, .. } => {
                collect_scope_calls_expr(
                    fn_idx_by_qname, scope_path, param_calls_by_fn, &expr.node, expr.span,
                    local_defs, fn_aliases, nonneg, out,
                );
                if let Some(it) = iters {
                    collect_scope_calls_expr(
                        fn_idx_by_qname, scope_path, param_calls_by_fn, &it.node, it.span,
                        local_defs, fn_aliases, nonneg, out,
                    );
                }
            }
            Stmt::BigO { target, vary } => {
                collect_scope_calls_expr(
                    fn_idx_by_qname, scope_path, param_calls_by_fn, &target.node, target.span,
                    local_defs, fn_aliases, nonneg, out,
                );
                for (_, v) in vary {
                    collect_scope_calls_expr(
                        fn_idx_by_qname, scope_path, param_calls_by_fn, &v.node, v.span,
                        local_defs, fn_aliases, nonneg, out,
                    );
                }
            }
            Stmt::For { var, iter, body } => {
                collect_scope_calls_expr(
                    fn_idx_by_qname, scope_path, param_calls_by_fn, &iter.node, iter.span,
                    local_defs, fn_aliases, nonneg, out,
                );
                let mut loop_defs = local_defs.clone();
                let mut loop_aliases = fn_aliases.clone();
                let mut loop_nonneg = nonneg.clone();
                let mut bound = Vec::new();
                collect_pattern_idents(var, &mut bound);
                for b in bound {
                    loop_defs.remove(&b);
                    loop_aliases.remove(&b);
                    loop_nonneg.invalidate(&b);
                }
                invalidate_mutated_locals(body, &mut loop_defs);
                invalidate_mutated_nonneg(body, &mut loop_nonneg);
                collect_scope_calls(
                    fn_idx_by_qname, scope_path, param_calls_by_fn, body,
                    &mut loop_defs, &mut loop_aliases, &mut loop_nonneg, out,
                );
                merge_alias_sets(fn_aliases, &loop_aliases);
                invalidate_mutated_locals(body, local_defs);
                invalidate_mutated_nonneg(body, nonneg);
            }
            Stmt::While { cond, expected_iters, body } => {
                invalidate_mutated_locals(body, local_defs);
                invalidate_mutated_nonneg(body, nonneg);
                collect_scope_calls_expr(
                    fn_idx_by_qname, scope_path, param_calls_by_fn, &cond.node, cond.span,
                    local_defs, fn_aliases, nonneg, out,
                );
                if let Some(ei) = expected_iters {
                    collect_scope_calls_expr(
                        fn_idx_by_qname, scope_path, param_calls_by_fn, &ei.node, ei.span,
                        local_defs, fn_aliases, nonneg, out,
                    );
                }
                let mut loop_defs = local_defs.clone();
                let mut loop_aliases = fn_aliases.clone();
                let mut loop_nonneg = nonneg.clone();
                loop_nonneg.extract_cond(&cond.node, false);
                collect_scope_calls(
                    fn_idx_by_qname, scope_path, param_calls_by_fn, body,
                    &mut loop_defs, &mut loop_aliases, &mut loop_nonneg, out,
                );
                merge_alias_sets(fn_aliases, &loop_aliases);
                invalidate_mutated_locals(body, local_defs);
                invalidate_mutated_nonneg(body, nonneg);
            }
            Stmt::Loop { body } => {
                invalidate_mutated_locals(body, local_defs);
                invalidate_mutated_nonneg(body, nonneg);
                let mut loop_defs = local_defs.clone();
                let mut loop_aliases = fn_aliases.clone();
                let mut loop_nonneg = nonneg.clone();
                collect_scope_calls(
                    fn_idx_by_qname, scope_path, param_calls_by_fn, body,
                    &mut loop_defs, &mut loop_aliases, &mut loop_nonneg, out,
                );
                merge_alias_sets(fn_aliases, &loop_aliases);
                invalidate_mutated_locals(body, local_defs);
                invalidate_mutated_nonneg(body, nonneg);
            }
            Stmt::If { cond, then_branch, else_branch } => {
                collect_scope_calls_expr(
                    fn_idx_by_qname, scope_path, param_calls_by_fn, &cond.node, cond.span,
                    local_defs, fn_aliases, nonneg, out,
                );
                let mut then_defs = local_defs.clone();
                let mut then_aliases = fn_aliases.clone();
                let mut then_nonneg = nonneg.clone();
                then_nonneg.extract_cond(&cond.node, false);
                collect_scope_calls(
                    fn_idx_by_qname, scope_path, param_calls_by_fn, then_branch,
                    &mut then_defs, &mut then_aliases, &mut then_nonneg, out,
                );
                let then_exits = stmt_always_exits(then_branch);
                if let Some(eb) = else_branch {
                    let mut else_defs = local_defs.clone();
                    let mut else_aliases = fn_aliases.clone();
                    let mut else_nonneg = nonneg.clone();
                    else_nonneg.extract_cond(&cond.node, true);
                    collect_scope_calls(
                        fn_idx_by_qname, scope_path, param_calls_by_fn, eb,
                        &mut else_defs, &mut else_aliases, &mut else_nonneg, out,
                    );
                    let else_exits = stmt_always_exits(eb);
                    merge_alias_sets(fn_aliases, &then_aliases);
                    merge_alias_sets(fn_aliases, &else_aliases);
                    local_defs.retain(|k, v| then_defs.get(k) == Some(v) && else_defs.get(k) == Some(v));
                    if then_exits && !else_exits {
                        *nonneg = else_nonneg;
                    } else if else_exits && !then_exits {
                        *nonneg = then_nonneg;
                    } else {
                        invalidate_mutated_nonneg(then_branch, nonneg);
                        invalidate_mutated_nonneg(eb, nonneg);
                    }
                } else if then_exits {
                    merge_alias_sets(fn_aliases, &then_aliases);
                    nonneg.extract_cond(&cond.node, true);
                } else {
                    merge_alias_sets(fn_aliases, &then_aliases);
                    invalidate_mutated_locals(then_branch, local_defs);
                    invalidate_mutated_nonneg(then_branch, nonneg);
                }
            }
            Stmt::Match { scrutinee, arms } => {
                collect_scope_calls_expr(
                    fn_idx_by_qname, scope_path, param_calls_by_fn, &scrutinee.node, scrutinee.span,
                    local_defs, fn_aliases, nonneg, out,
                );
                for (pat, arm_body) in arms {
                    let mut arm_defs = local_defs.clone();
                    let mut arm_aliases = fn_aliases.clone();
                    let mut arm_nonneg = nonneg.clone();
                    let mut bound = Vec::new();
                    collect_pattern_idents(pat, &mut bound);
                    for b in bound {
                        arm_defs.remove(&b);
                        arm_aliases.remove(&b);
                        arm_nonneg.invalidate(&b);
                    }
                    collect_scope_calls(
                        fn_idx_by_qname, scope_path, param_calls_by_fn, arm_body,
                        &mut arm_defs, &mut arm_aliases, &mut arm_nonneg, out,
                    );
                    merge_alias_sets(fn_aliases, &arm_aliases);
                    invalidate_mutated_locals(arm_body, local_defs);
                    invalidate_mutated_nonneg(arm_body, nonneg);
                }
            }
            Stmt::Return(None) | Stmt::Break(None) | Stmt::Continue | Stmt::Abort(_) => {}
        }
    }
}

fn invalidate_mutated_nonneg(stmts: &[Spanned<Stmt>], nonneg: &mut NonnegCtx) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, .. } | Stmt::Sample { pattern, .. } | Stmt::Recv { pattern, .. } => {
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                for b in bound { nonneg.invalidate(&b); }
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => invalidate_mutated_nonneg(body, nonneg),
            Stmt::If { then_branch, else_branch, .. } => {
                invalidate_mutated_nonneg(then_branch, nonneg);
                if let Some(eb) = else_branch { invalidate_mutated_nonneg(eb, nonneg); }
            }
            Stmt::Match { arms, .. } => {
                for (_, b) in arms { invalidate_mutated_nonneg(b, nonneg); }
            }
            _ => {}
        }
    }
}

fn invalidate_mutated_locals(stmts: &[Spanned<Stmt>], defs: &mut BTreeMap<String, Expr>) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, .. } | Stmt::Sample { pattern, .. } | Stmt::Recv { pattern, .. } => {
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                for b in bound { defs.remove(&b); }
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => invalidate_mutated_locals(body, defs),
            Stmt::If { then_branch, else_branch, .. } => {
                invalidate_mutated_locals(then_branch, defs);
                if let Some(eb) = else_branch { invalidate_mutated_locals(eb, defs); }
            }
            Stmt::Match { arms, .. } => {
                for (_, b) in arms { invalidate_mutated_locals(b, defs); }
            }
            _ => {}
        }
    }
}

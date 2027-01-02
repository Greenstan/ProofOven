use super::analysis_collect::{collect_mutated_vars_stmts, eval_const_i64};
use super::types::{PreparedFn, RustType, MAX_LUT_LOOP_ITERS, MAX_LUT_WHILE_BOUND};
use proofoven_syntax::{BinOp, Expr, Pattern, Spanned, Stmt};
use std::collections::{BTreeMap, BTreeSet};

fn has_loop_or_call_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Call { .. } => true,
        Expr::Unary { expr: e, .. } | Expr::Card(e) => has_loop_or_call_expr(&e.node),
        Expr::Binary { lhs, rhs, .. } => {
            has_loop_or_call_expr(&lhs.node) || has_loop_or_call_expr(&rhs.node)
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            has_loop_or_call_expr(&cond.node)
                || has_loop_or_call_expr(&then_expr.node)
                || has_loop_or_call_expr(&else_expr.node)
        }
        _ => false,
    }
}

fn has_loop_or_call_stmts(stmts: &[Spanned<Stmt>]) -> bool {
    for s in stmts {
        match &s.node {
            Stmt::For { .. } | Stmt::While { .. } | Stmt::Loop { .. } => return true,
            Stmt::Assign { value, .. } => {
                if has_loop_or_call_expr(&value.node) {
                    return true;
                }
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                if has_loop_or_call_expr(&cond.node)
                    || has_loop_or_call_stmts(then_branch)
                    || else_branch
                        .as_ref()
                        .is_some_and(|eb| has_loop_or_call_stmts(eb))
                {
                    return true;
                }
            }
            Stmt::Return(Some(e)) | Stmt::Expr(e) => {
                if has_loop_or_call_expr(&e.node) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn expr_is_pure_total(expr: &Expr, pure_fns: &BTreeSet<String>) -> bool {
    match expr {
        Expr::Int(_) | Expr::Bool(_) | Expr::Ident(_) => true,
        Expr::Unary { expr: e, .. } => expr_is_pure_total(&e.node, pure_fns),
        Expr::Binary { op, lhs, rhs } => {
            !matches!(op, BinOp::Div | BinOp::Mod | BinOp::Concat)
                && expr_is_pure_total(&lhs.node, pure_fns)
                && expr_is_pure_total(&rhs.node, pure_fns)
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            expr_is_pure_total(&cond.node, pure_fns)
                && expr_is_pure_total(&then_expr.node, pure_fns)
                && expr_is_pure_total(&else_expr.node, pure_fns)
        }
        Expr::Call { callee, using, args } => {
            if !using.is_empty() {
                return false;
            }
            match &callee.node {
                Expr::Ident(name) => {
                    pure_fns.contains(name)
                        && args.iter().all(|a| {
                            a.name.is_none() && expr_is_pure_total(&a.value.node, pure_fns)
                        })
                }
                _ => false,
            }
        }
        _ => false,
    }
}

fn stmts_contain_continue(stmts: &[Spanned<Stmt>]) -> bool {
    for s in stmts {
        match &s.node {
            Stmt::Continue => return true,
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                if stmts_contain_continue(then_branch)
                    || else_branch
                        .as_ref()
                        .is_some_and(|eb| stmts_contain_continue(eb))
                {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

/// Verifies a `while` loop has a strictly decreasing positive counter bounded by `MAX_LUT_WHILE_BOUND`.
fn while_terminates_bounded(
    cond: &Expr,
    body: &[Spanned<Stmt>],
    known_const_locals: &BTreeMap<String, i64>,
) -> bool {
    let (var_name, is_gt_zero) = match cond {
        Expr::Binary {
            op: BinOp::Gt,
            lhs,
            rhs,
        } if matches!(rhs.node, Expr::Int(0)) => match &lhs.node {
            Expr::Ident(v) => (v.as_str(), true),
            _ => return false,
        },
        Expr::Binary {
            op: BinOp::Ne,
            lhs,
            rhs,
        } if matches!(rhs.node, Expr::Int(0)) => match &lhs.node {
            Expr::Ident(v) => (v.as_str(), false),
            _ => return false,
        },
        _ => return false,
    };

    let Some(&init_val) = known_const_locals.get(var_name) else {
        return false;
    };
    if init_val < 0 || init_val > MAX_LUT_WHILE_BOUND {
        return false;
    }
    if stmts_contain_continue(body) {
        return false;
    }

    // Require exactly one top-level assignment to `var_name` that strictly decreases it,
    // and no nested assignments to `var_name` inside branches/loops.
    let mut found_decrease = false;
    for s in body {
        match &s.node {
            Stmt::Assign {
                pattern: Pattern::Ident(n),
                value,
                ..
            } if n == var_name => {
                if found_decrease {
                    return false;
                }
                let ok_update = match &value.node {
                    Expr::Binary {
                        op: BinOp::Shr,
                        lhs,
                        rhs,
                    } if matches!(&lhs.node, Expr::Ident(v) if v == var_name) => {
                        matches!(rhs.node, Expr::Int(k) if (1..64).contains(&k))
                    }
                    Expr::Binary {
                        op: BinOp::Sub,
                        lhs,
                        rhs,
                    } if is_gt_zero && matches!(&lhs.node, Expr::Ident(v) if v == var_name) => {
                        matches!(rhs.node, Expr::Int(k) if k >= 1)
                    }
                    _ => false,
                };
                if !ok_update {
                    return false;
                }
                found_decrease = true;
            }
            other => {
                let mut nested_mut = BTreeSet::new();
                collect_mutated_vars_stmts(&[Spanned::new(other.clone(), s.span)], &mut nested_mut);
                if nested_mut.contains(var_name) {
                    return false;
                }
            }
        }
    }
    found_decrease
}

fn stmts_are_pure_total(
    stmts: &[Spanned<Stmt>],
    pure_fns: &BTreeSet<String>,
    const_ints: &BTreeMap<String, i64>,
    known_const_locals: &mut BTreeMap<String, i64>,
) -> bool {
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, value, .. } => {
                if !expr_is_pure_total(&value.node, pure_fns) {
                    return false;
                }
                match pattern {
                    Pattern::Ident(n) => {
                        if let Some(c) = eval_const_i64(&value.node, const_ints) {
                            known_const_locals.insert(n.clone(), c);
                        } else {
                            known_const_locals.remove(n);
                        }
                    }
                    Pattern::Wildcard => {}
                    _ => return false,
                }
            }
            Stmt::For { var, iter, body } => {
                if !matches!(var, Pattern::Ident(_) | Pattern::Wildcard) {
                    return false;
                }
                let Expr::Range {
                    start,
                    end,
                    inclusive,
                } = &iter.node
                else {
                    return false;
                };
                let (Some(lo), Some(hi)) = (
                    eval_const_i64(&start.node, const_ints),
                    eval_const_i64(&end.node, const_ints),
                ) else {
                    return false;
                };
                let count = if *inclusive { hi - lo + 1 } else { hi - lo };
                if !(0..=MAX_LUT_LOOP_ITERS).contains(&count) {
                    return false;
                }
                let mut mutated = BTreeSet::new();
                collect_mutated_vars_stmts(body, &mut mutated);
                for m in &mutated {
                    known_const_locals.remove(m);
                }
                let mut inner_consts = known_const_locals.clone();
                if !stmts_are_pure_total(body, pure_fns, const_ints, &mut inner_consts) {
                    return false;
                }
            }
            Stmt::While { cond, body, .. } => {
                if !expr_is_pure_total(&cond.node, pure_fns) {
                    return false;
                }
                if !while_terminates_bounded(&cond.node, body, known_const_locals) {
                    return false;
                }
                let mut mutated = BTreeSet::new();
                collect_mutated_vars_stmts(body, &mut mutated);
                for m in &mutated {
                    known_const_locals.remove(m);
                }
                let mut inner_consts = known_const_locals.clone();
                if !stmts_are_pure_total(body, pure_fns, const_ints, &mut inner_consts) {
                    return false;
                }
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                if !expr_is_pure_total(&cond.node, pure_fns) {
                    return false;
                }
                let mut t_consts = known_const_locals.clone();
                if !stmts_are_pure_total(then_branch, pure_fns, const_ints, &mut t_consts) {
                    return false;
                }
                let mut mutated = BTreeSet::new();
                collect_mutated_vars_stmts(then_branch, &mut mutated);
                if let Some(eb) = else_branch {
                    let mut e_consts = known_const_locals.clone();
                    if !stmts_are_pure_total(eb, pure_fns, const_ints, &mut e_consts) {
                        return false;
                    }
                    collect_mutated_vars_stmts(eb, &mut mutated);
                }
                for m in &mutated {
                    known_const_locals.remove(m);
                }
            }
            Stmt::Return(Some(e)) | Stmt::Expr(e) => {
                if !expr_is_pure_total(&e.node, pure_fns) {
                    return false;
                }
            }
            Stmt::Return(None) | Stmt::Break(None) | Stmt::Continue => {}
            _ => return false,
        }
    }
    true
}

pub(super) fn compute_pure_total_fns(
    fns: &[PreparedFn],
    recursive_fns: &BTreeSet<String>,
    const_ints: &BTreeMap<String, i64>,
) -> BTreeSet<String> {
    let mut pure_fns = BTreeSet::new();
    loop {
        let mut changed = false;
        for f in fns {
            if f.is_constant_time
                || recursive_fns.contains(&f.name)
                || pure_fns.contains(&f.name)
            {
                continue;
            }
            let mut known_consts = BTreeMap::new();
            if stmts_are_pure_total(&f.body, &pure_fns, const_ints, &mut known_consts) {
                pure_fns.insert(f.name.clone());
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    pure_fns
}

pub(super) fn compute_lut_fns(
    fns: &[PreparedFn],
    pure_total: &BTreeSet<String>,
    byte_masked: &BTreeMap<String, Vec<bool>>,
) -> BTreeSet<String> {
    let mut luts = BTreeSet::new();
    for f in fns {
        if f.is_constant_time {
            continue;
        }
        if f.params.len() != 1 {
            continue;
        }
        if !pure_total.contains(&f.name) {
            continue;
        }
        if !matches!(f.declared_ret, RustType::U8 | RustType::I64 | RustType::Bool) {
            continue;
        }
        let is_param_byte_domain = byte_masked
            .get(&f.name)
            .and_then(|v| v.first())
            .copied()
            .unwrap_or(false);
        if is_param_byte_domain && has_loop_or_call_stmts(&f.body) {
            luts.insert(f.name.clone());
        }
    }
    luts
}

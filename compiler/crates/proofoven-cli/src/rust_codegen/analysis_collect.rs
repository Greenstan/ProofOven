use super::types::{PreparedFn, RustType};
use proofoven_syntax::{BinOp, Expr, Pattern, PlaceStep, Spanned, Stmt, UnaryOp};
use std::collections::{BTreeMap, BTreeSet};

fn collect_mutated_vars_pattern(pat: &Pattern, out: &mut BTreeSet<String>) {
    match pat {
        Pattern::Ident(n) => {
            out.insert(n.clone());
        }
        Pattern::Index { base, .. } | Pattern::Place { root: base, .. } => {
            out.insert(base.clone());
        }
        Pattern::Tuple(ps) => {
            for p in ps {
                collect_mutated_vars_pattern(p, out);
            }
        }
        _ => {}
    }
}

pub(super) fn collect_mutated_vars_stmts(stmts: &[Spanned<Stmt>], out: &mut BTreeSet<String>) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, .. } => collect_mutated_vars_pattern(pattern, out),
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                collect_mutated_vars_stmts(body, out);
            }
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                collect_mutated_vars_stmts(then_branch, out);
                if let Some(eb) = else_branch {
                    collect_mutated_vars_stmts(eb, out);
                }
            }
            _ => {}
        }
    }
}

fn collect_called_fns_expr(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Call { callee, args, .. } => {
            if let Expr::Ident(name) = &callee.node {
                out.insert(name.clone());
            }
            collect_called_fns_expr(&callee.node, out);
            for a in args {
                collect_called_fns_expr(&a.value.node, out);
            }
        }
        Expr::Unary { expr: e, .. } | Expr::Card(e) => collect_called_fns_expr(&e.node, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_called_fns_expr(&lhs.node, out);
            collect_called_fns_expr(&rhs.node, out);
        }
        Expr::Index { base, index } => {
            collect_called_fns_expr(&base.node, out);
            collect_called_fns_expr(&index.node, out);
        }
        Expr::Slice {
            base, start, end, ..
        } => {
            collect_called_fns_expr(&base.node, out);
            if let Some(s) = start {
                collect_called_fns_expr(&s.node, out);
            }
            if let Some(e) = end {
                collect_called_fns_expr(&e.node, out);
            }
        }
        Expr::Range { start, end, .. } => {
            collect_called_fns_expr(&start.node, out);
            collect_called_fns_expr(&end.node, out);
        }
        Expr::List(xs) | Expr::Tuple(xs) => {
            for x in xs {
                collect_called_fns_expr(&x.node, out);
            }
        }
        Expr::ListComp {
            elem, iter, filter, ..
        } => {
            collect_called_fns_expr(&elem.node, out);
            collect_called_fns_expr(&iter.node, out);
            if let Some(f) = filter {
                collect_called_fns_expr(&f.node, out);
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_called_fns_expr(&cond.node, out);
            collect_called_fns_expr(&then_expr.node, out);
            collect_called_fns_expr(&else_expr.node, out);
        }
        _ => {}
    }
}

fn collect_called_fns_stmts(stmts: &[Spanned<Stmt>], out: &mut BTreeSet<String>) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, value, .. } => {
                if let Pattern::Index { index, .. } = pattern {
                    collect_called_fns_expr(&index.node, out);
                } else if let Pattern::Place { steps, .. } = pattern {
                    for step in steps {
                        if let PlaceStep::Index(index) = step {
                            collect_called_fns_expr(&index.node, out);
                        }
                    }
                }
                collect_called_fns_expr(&value.node, out);
            }
            Stmt::For { iter, body, .. } => {
                collect_called_fns_expr(&iter.node, out);
                collect_called_fns_stmts(body, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_called_fns_expr(&cond.node, out);
                collect_called_fns_stmts(body, out);
            }
            Stmt::Loop { body } => collect_called_fns_stmts(body, out),
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                collect_called_fns_expr(&cond.node, out);
                collect_called_fns_stmts(then_branch, out);
                if let Some(eb) = else_branch {
                    collect_called_fns_stmts(eb, out);
                }
            }
            Stmt::Return(Some(e)) | Stmt::Expr(e) | Stmt::Assert { cond: e, .. } => {
                collect_called_fns_expr(&e.node, out);
            }
            Stmt::Print(args) => {
                for a in args {
                    collect_called_fns_expr(&a.node, out);
                }
            }
            _ => {}
        }
    }
}

pub(super) fn find_recursive_fns(fns: &[PreparedFn]) -> BTreeSet<String> {
    let mut graph: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for f in fns {
        let mut called = BTreeSet::new();
        collect_called_fns_stmts(&f.body, &mut called);
        graph.insert(f.name.clone(), called);
    }
    let mut recursive = BTreeSet::new();
    for f in fns {
        // BFS from f's callees to see if f is reachable again.
        let mut visited = BTreeSet::new();
        let mut stack: Vec<String> = graph
            .get(&f.name)
            .map(|s| s.iter().cloned().collect())
            .unwrap_or_default();
        while let Some(cur) = stack.pop() {
            if cur == f.name {
                recursive.insert(f.name.clone());
                break;
            }
            if visited.insert(cur.clone()) {
                if let Some(nexts) = graph.get(&cur) {
                    for n in nexts {
                        stack.push(n.clone());
                    }
                }
            }
        }
    }
    recursive
}

pub(super) fn eval_const_i64(expr: &Expr, const_ints: &BTreeMap<String, i64>) -> Option<i64> {
    match expr {
        Expr::Int(n) => i64::try_from(*n).ok(),
        Expr::Ident(name) => const_ints.get(name).copied(),
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => eval_const_i64(&inner.node, const_ints)?.checked_neg(),
        Expr::Binary { op, lhs, rhs } => {
            let l = eval_const_i64(&lhs.node, const_ints)?;
            let r = eval_const_i64(&rhs.node, const_ints)?;
            match op {
                BinOp::Add => l.checked_add(r),
                BinOp::Sub => l.checked_sub(r),
                BinOp::Mul => l.checked_mul(r),
                BinOp::BitAnd => Some(l & r),
                BinOp::BitOr => Some(l | r),
                BinOp::Xor => Some(l ^ r),
                _ => None,
            }
        }
        _ => None,
    }
}

pub(super) fn is_literal_or_const_pure(expr: &Expr, const_ints: &BTreeMap<String, i64>) -> bool {
    match expr {
        Expr::Int(_) | Expr::Bool(_) => true,
        Expr::Ident(name) => const_ints.contains_key(name),
        Expr::Unary { expr: e, .. } => is_literal_or_const_pure(&e.node, const_ints),
        Expr::Binary { op, lhs, rhs } => {
            !matches!(op, BinOp::Div | BinOp::Mod)
                && is_literal_or_const_pure(&lhs.node, const_ints)
                && is_literal_or_const_pure(&rhs.node, const_ints)
        }
        _ => false,
    }
}

/// Checks whether all references to `param_name` inside `expr` are strictly 8-bit masked
/// (`p & C` with `0 <= C <= 255` or passed directly to a known byte-masked callee parameter).
fn expr_uses_param_byte_masked(
    expr: &Expr,
    param_name: &str,
    masked_params: &BTreeMap<String, Vec<bool>>,
) -> bool {
    match expr {
        Expr::Ident(n) => n != param_name,
        Expr::Binary {
            op: BinOp::BitAnd,
            lhs,
            rhs,
        } => {
            if matches!(&lhs.node, Expr::Ident(n) if n == param_name) {
                if let Expr::Int(c) = rhs.node {
                    if (0..=255).contains(&c) {
                        return true;
                    }
                }
            }
            if matches!(&rhs.node, Expr::Ident(n) if n == param_name) {
                if let Expr::Int(c) = lhs.node {
                    if (0..=255).contains(&c) {
                        return true;
                    }
                }
            }
            expr_uses_param_byte_masked(&lhs.node, param_name, masked_params)
                && expr_uses_param_byte_masked(&rhs.node, param_name, masked_params)
        }
        Expr::Call { callee, args, .. } => {
            let callee_mask = match &callee.node {
                Expr::Ident(cname) => masked_params.get(cname),
                _ => None,
            };
            args.iter().enumerate().all(|(idx, a)| {
                if matches!(&a.value.node, Expr::Ident(n) if n == param_name) {
                    callee_mask.and_then(|m| m.get(idx)).copied().unwrap_or(false)
                } else {
                    expr_uses_param_byte_masked(&a.value.node, param_name, masked_params)
                }
            })
        }
        Expr::Unary { expr: e, .. } | Expr::Card(e) => {
            expr_uses_param_byte_masked(&e.node, param_name, masked_params)
        }
        Expr::Binary { lhs, rhs, .. } => {
            expr_uses_param_byte_masked(&lhs.node, param_name, masked_params)
                && expr_uses_param_byte_masked(&rhs.node, param_name, masked_params)
        }
        Expr::Index { base, index } => {
            expr_uses_param_byte_masked(&base.node, param_name, masked_params)
                && expr_uses_param_byte_masked(&index.node, param_name, masked_params)
        }
        Expr::Slice {
            base, start, end, ..
        } => {
            expr_uses_param_byte_masked(&base.node, param_name, masked_params)
                && start
                    .as_ref()
                    .is_none_or(|s| expr_uses_param_byte_masked(&s.node, param_name, masked_params))
                && end
                    .as_ref()
                    .is_none_or(|e| expr_uses_param_byte_masked(&e.node, param_name, masked_params))
        }
        Expr::Range { start, end, .. } => {
            expr_uses_param_byte_masked(&start.node, param_name, masked_params)
                && expr_uses_param_byte_masked(&end.node, param_name, masked_params)
        }
        Expr::List(xs) | Expr::Tuple(xs) => xs
            .iter()
            .all(|x| expr_uses_param_byte_masked(&x.node, param_name, masked_params)),
        Expr::ListComp {
            elem, iter, filter, ..
        } => {
            expr_uses_param_byte_masked(&elem.node, param_name, masked_params)
                && expr_uses_param_byte_masked(&iter.node, param_name, masked_params)
                && filter
                    .as_ref()
                    .is_none_or(|f| expr_uses_param_byte_masked(&f.node, param_name, masked_params))
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            expr_uses_param_byte_masked(&cond.node, param_name, masked_params)
                && expr_uses_param_byte_masked(&then_expr.node, param_name, masked_params)
                && expr_uses_param_byte_masked(&else_expr.node, param_name, masked_params)
        }
        _ => true,
    }
}

fn stmts_use_param_byte_masked(
    stmts: &[Spanned<Stmt>],
    param_name: &str,
    masked_params: &BTreeMap<String, Vec<bool>>,
) -> bool {
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, value, .. } => {
                if let Pattern::Index { index, .. } = pattern {
                    if !expr_uses_param_byte_masked(&index.node, param_name, masked_params) {
                        return false;
                    }
                } else if let Pattern::Place { steps, .. } = pattern {
                    for step in steps {
                        if let PlaceStep::Index(index) = step
                            && !expr_uses_param_byte_masked(&index.node, param_name, masked_params)
                        {
                            return false;
                        }
                    }
                }
                if !expr_uses_param_byte_masked(&value.node, param_name, masked_params) {
                    return false;
                }
            }
            Stmt::For { iter, body, .. } => {
                if !expr_uses_param_byte_masked(&iter.node, param_name, masked_params)
                    || !stmts_use_param_byte_masked(body, param_name, masked_params)
                {
                    return false;
                }
            }
            Stmt::While { cond, body, .. } => {
                if !expr_uses_param_byte_masked(&cond.node, param_name, masked_params)
                    || !stmts_use_param_byte_masked(body, param_name, masked_params)
                {
                    return false;
                }
            }
            Stmt::Loop { body } => {
                if !stmts_use_param_byte_masked(body, param_name, masked_params) {
                    return false;
                }
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                if !expr_uses_param_byte_masked(&cond.node, param_name, masked_params)
                    || !stmts_use_param_byte_masked(then_branch, param_name, masked_params)
                {
                    return false;
                }
                if let Some(eb) = else_branch {
                    if !stmts_use_param_byte_masked(eb, param_name, masked_params) {
                        return false;
                    }
                }
            }
            Stmt::Return(Some(e)) | Stmt::Expr(e) | Stmt::Assert { cond: e, .. } => {
                if !expr_uses_param_byte_masked(&e.node, param_name, masked_params) {
                    return false;
                }
            }
            Stmt::Print(args) => {
                if !args
                    .iter()
                    .all(|a| expr_uses_param_byte_masked(&a.node, param_name, masked_params))
                {
                    return false;
                }
            }
            _ => {}
        }
    }
    true
}

pub(super) fn compute_byte_masked_params(fns: &[PreparedFn]) -> BTreeMap<String, Vec<bool>> {
    let mut masked: BTreeMap<String, Vec<bool>> = BTreeMap::new();
    let mut mutated_map: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for f in fns {
        let mut m = BTreeSet::new();
        collect_mutated_vars_stmts(&f.body, &mut m);
        mutated_map.insert(f.name.clone(), m);
        let init: Vec<bool> = f
            .declared_params
            .iter()
            .map(|ty| *ty == RustType::U8)
            .collect();
        masked.insert(f.name.clone(), init);
    }

    loop {
        let mut changed = false;
        for f in fns {
            let mut_vars = &mutated_map[&f.name];
            let cur = masked[&f.name].clone();
            let mut next = cur.clone();
            for (idx, (p, ty)) in f.params.iter().zip(f.declared_params.iter()).enumerate() {
                if next[idx] {
                    continue;
                }
                if *ty == RustType::I64
                    && !mut_vars.contains(&p.name)
                    && stmts_use_param_byte_masked(&f.body, &p.name, &masked)
                {
                    next[idx] = true;
                    changed = true;
                }
            }
            masked.insert(f.name.clone(), next);
        }
        if !changed {
            break;
        }
    }
    masked
}

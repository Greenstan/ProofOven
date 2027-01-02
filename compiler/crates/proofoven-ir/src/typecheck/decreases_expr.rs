use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

use crate::lower::collect_pattern_idents;

use super::constant_time_summary::resolve_qualified_key;
use super::decreases_calls::{collect_scope_calls, merge_alias_sets};
use super::decreases_check::{NonnegCtx, RecursiveCallSite};
use super::decreases_measure::eval_const_i128;

pub(super) fn collect_param_calls(params: &[Param], body: &[Spanned<Stmt>]) -> BTreeSet<usize> {
    let mut aliases: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
    for (idx, p) in params.iter().enumerate() {
        aliases.entry(p.name.clone()).or_default().insert(idx);
    }
    let mut out = BTreeSet::new();
    collect_param_calls_stmts(body, &mut aliases, &mut out);
    out
}

fn collect_param_calls_stmts(
    stmts: &[Spanned<Stmt>],
    aliases: &mut BTreeMap<String, BTreeSet<usize>>,
    out: &mut BTreeSet<usize>,
) {
    for stmt in stmts {
        match &stmt.node {
            Stmt::Assign { pattern, value, .. } => {
                collect_param_calls_expr(&value.node, aliases, out);
                if let Pattern::Ident(var) = pattern {
                    let mut rhs_set = BTreeSet::new();
                    collect_param_target_set(&value.node, aliases, &mut rhs_set);
                    if rhs_set.is_empty() { aliases.remove(var); } else { aliases.insert(var.clone(), rhs_set); }
                } else {
                    let mut bound = Vec::new();
                    collect_pattern_idents(pattern, &mut bound);
                    for b in bound { aliases.remove(&b); }
                }
            }
            Stmt::If { cond, then_branch, else_branch } => {
                collect_param_calls_expr(&cond.node, aliases, out);
                let mut then_a = aliases.clone();
                collect_param_calls_stmts(then_branch, &mut then_a, out);
                merge_alias_sets(aliases, &then_a);
                if let Some(eb) = else_branch {
                    let mut else_a = aliases.clone();
                    collect_param_calls_stmts(eb, &mut else_a, out);
                    merge_alias_sets(aliases, &else_a);
                }
            }
            Stmt::While { cond, body, .. } => {
                collect_param_calls_expr(&cond.node, aliases, out);
                let mut inner = aliases.clone();
                collect_param_calls_stmts(body, &mut inner, out);
                merge_alias_sets(aliases, &inner);
            }
            Stmt::For { var, iter, body } => {
                collect_param_calls_expr(&iter.node, aliases, out);
                let mut inner = aliases.clone();
                let mut bound = Vec::new();
                collect_pattern_idents(var, &mut bound);
                for b in bound { inner.remove(&b); }
                collect_param_calls_stmts(body, &mut inner, out);
                merge_alias_sets(aliases, &inner);
            }
            Stmt::Loop { body } => {
                let mut inner = aliases.clone();
                collect_param_calls_stmts(body, &mut inner, out);
                merge_alias_sets(aliases, &inner);
            }
            Stmt::Match { scrutinee, arms } => {
                collect_param_calls_expr(&scrutinee.node, aliases, out);
                for (pat, body) in arms {
                    let mut inner = aliases.clone();
                    let mut bound = Vec::new();
                    collect_pattern_idents(pat, &mut bound);
                    for b in bound { inner.remove(&b); }
                    collect_param_calls_stmts(body, &mut inner, out);
                    merge_alias_sets(aliases, &inner);
                }
            }
            Stmt::Sample { pattern, dist, .. } => {
                collect_param_calls_expr(&dist.node, aliases, out);
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                for b in bound { aliases.remove(&b); }
            }
            Stmt::Recv { pattern, source, .. } => {
                collect_param_calls_expr(&source.node, aliases, out);
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                for b in bound { aliases.remove(&b); }
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => collect_param_calls_expr(&cond.node, aliases, out),
            Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) | Stmt::Deliver { msg: e, .. } | Stmt::Send { msg: e, .. } => collect_param_calls_expr(&e.node, aliases, out),
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => collect_param_calls_expr(&e.node, aliases, out),
            Stmt::Print(xs) | Stmt::Log(xs) => { for x in xs { collect_param_calls_expr(&x.node, aliases, out); } }
            Stmt::Leak(args) | Stmt::Plot { args } => { for a in args { collect_param_calls_expr(&a.value.node, aliases, out); } }
            _ => {}
        }
    }
}

fn collect_param_target_set(expr: &Expr, aliases: &BTreeMap<String, BTreeSet<usize>>, out: &mut BTreeSet<usize>) {
    match expr {
        Expr::Ident(n) => { if let Some(set) = aliases.get(n) { out.extend(set.iter().copied()); } }
        Expr::IfExpr { then_expr, else_expr, .. } => {
            collect_param_target_set(&then_expr.node, aliases, out);
            collect_param_target_set(&else_expr.node, aliases, out);
        }
        _ => {}
    }
}

fn collect_param_calls_expr(expr: &Expr, aliases: &BTreeMap<String, BTreeSet<usize>>, out: &mut BTreeSet<usize>) {
    match expr {
        Expr::Call { callee, using, args } => {
            collect_param_target_set(&callee.node, aliases, out);
            collect_param_calls_expr(&callee.node, aliases, out);
            for (_, e) in using { collect_param_calls_expr(&e.node, aliases, out); }
            for a in args { collect_param_calls_expr(&a.value.node, aliases, out); }
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_param_calls_expr(&lhs.node, aliases, out);
            collect_param_calls_expr(&rhs.node, aliases, out);
        }
        Expr::Unary { expr: inner, .. } | Expr::InlineSample(inner) | Expr::Card(inner) | Expr::Prob(inner) => collect_param_calls_expr(&inner.node, aliases, out),
        Expr::Field { base, .. } => collect_param_calls_expr(&base.node, aliases, out),
        Expr::Index { base, index } => {
            collect_param_calls_expr(&base.node, aliases, out);
            collect_param_calls_expr(&index.node, aliases, out);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => { for x in xs { collect_param_calls_expr(&x.node, aliases, out); } }
        Expr::Map(pairs) => { for (k, v) in pairs { collect_param_calls_expr(&k.node, aliases, out); collect_param_calls_expr(&v.node, aliases, out); } }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            collect_param_calls_expr(&cond.node, aliases, out);
            collect_param_calls_expr(&then_expr.node, aliases, out);
            collect_param_calls_expr(&else_expr.node, aliases, out);
        }
        Expr::Lambda { params, body } => {
            let mut inner = aliases.clone();
            for p in params { inner.remove(&p.name); }
            match body {
                LambdaBody::Expr(e) => collect_param_calls_expr(&e.node, &inner, out),
                LambdaBody::Block(stmts) => collect_param_calls_stmts(stmts, &mut inner, out),
            }
        }
        _ => {}
    }
}

pub(super) fn resolve_dec_callee_targets(
    expr: &Expr,
    scope_path: &[String],
    fn_idx_by_qname: &BTreeMap<String, usize>,
    fn_aliases: &BTreeMap<String, BTreeSet<usize>>,
    out: &mut BTreeSet<usize>,
) {
    match expr {
        Expr::Ident(name) => {
            if let Some(alias_set) = fn_aliases.get(name) {
                out.extend(alias_set.iter().copied());
            }
            if let Some(key) = resolve_qualified_key(expr, scope_path, fn_idx_by_qname) {
                if let Some(&idx) = fn_idx_by_qname.get(&key) {
                    out.insert(idx);
                }
            }
        }
        Expr::Field { base, field } => {
            if let Some(key) = resolve_qualified_key(expr, scope_path, fn_idx_by_qname) {
                if let Some(&idx) = fn_idx_by_qname.get(&key) {
                    out.insert(idx);
                    return;
                }
            }
            if let Expr::Tuple(xs) = &base.node {
                if let Ok(i) = field.parse::<usize>() {
                    if let Some(elem) = xs.get(i) {
                        resolve_dec_callee_targets(&elem.node, scope_path, fn_idx_by_qname, fn_aliases, out);
                    }
                }
            }
        }
        Expr::Index { base, index } => {
            if let (Expr::List(xs) | Expr::Tuple(xs), Some(k)) = (&base.node, eval_const_i128(&index.node)) {
                if k >= 0 {
                    if let Some(elem) = xs.get(k as usize) {
                        resolve_dec_callee_targets(&elem.node, scope_path, fn_idx_by_qname, fn_aliases, out);
                    }
                }
            }
        }
        Expr::IfExpr { then_expr, else_expr, .. } => {
            resolve_dec_callee_targets(&then_expr.node, scope_path, fn_idx_by_qname, fn_aliases, out);
            resolve_dec_callee_targets(&else_expr.node, scope_path, fn_idx_by_qname, fn_aliases, out);
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn collect_scope_calls_expr(
    fn_idx_by_qname: &BTreeMap<String, usize>,
    scope_path: &[String],
    param_calls_by_fn: &[BTreeSet<usize>],
    expr: &Expr,
    span: Span,
    local_defs: &BTreeMap<String, Expr>,
    fn_aliases: &BTreeMap<String, BTreeSet<usize>>,
    nonneg: &NonnegCtx,
    out: &mut Vec<RecursiveCallSite>,
) {
    match expr {
        Expr::Call { callee, using, args } => {
            let resolved_callee = substitute_locals(&callee.node, local_defs, 8);
            let mut callee_targets = BTreeSet::new();
            resolve_dec_callee_targets(&resolved_callee, scope_path, fn_idx_by_qname, fn_aliases, &mut callee_targets);
            let resolved_args: Vec<(Option<String>, Expr)> = args
                .iter()
                .map(|a| (a.name.clone(), substitute_locals(&a.value.node, local_defs, 8)))
                .collect();
            for &callee_idx in &callee_targets {
                out.push(RecursiveCallSite {
                    callee_idx,
                    span,
                    resolved_args: resolved_args.clone(),
                    nonneg_vars: nonneg.vars.clone(),
                    pos_vars: nonneg.pos_vars.clone(),
                    nonzero_vars: nonneg.nonzero_vars.clone(),
                    nonneg_diffs: nonneg.diffs.clone(),
                });
                if let Some(p_indices) = param_calls_by_fn.get(callee_idx) {
                    for &p_idx in p_indices {
                        if let Some((_, arg_expr)) = resolved_args.get(p_idx) {
                            let mut cb_targets = BTreeSet::new();
                            resolve_dec_callee_targets(arg_expr, scope_path, fn_idx_by_qname, fn_aliases, &mut cb_targets);
                            for cb_idx in cb_targets {
                                out.push(RecursiveCallSite {
                                    callee_idx: cb_idx,
                                    span,
                                    resolved_args: Vec::new(),
                                    nonneg_vars: nonneg.vars.clone(),
                                    pos_vars: nonneg.pos_vars.clone(),
                                    nonzero_vars: nonneg.nonzero_vars.clone(),
                                    nonneg_diffs: nonneg.diffs.clone(),
                                });
                            }
                        }
                    }
                }
            }
            collect_scope_calls_expr(
                fn_idx_by_qname, scope_path, param_calls_by_fn, &callee.node, callee.span,
                local_defs, fn_aliases, nonneg, out,
            );
            for (_, e) in using {
                collect_scope_calls_expr(
                    fn_idx_by_qname, scope_path, param_calls_by_fn, &e.node, e.span,
                    local_defs, fn_aliases, nonneg, out,
                );
            }
            for a in args {
                collect_scope_calls_expr(
                    fn_idx_by_qname, scope_path, param_calls_by_fn, &a.value.node, a.value.span,
                    local_defs, fn_aliases, nonneg, out,
                );
            }
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_scope_calls_expr(fn_idx_by_qname, scope_path, param_calls_by_fn, &lhs.node, lhs.span, local_defs, fn_aliases, nonneg, out);
            collect_scope_calls_expr(fn_idx_by_qname, scope_path, param_calls_by_fn, &rhs.node, rhs.span, local_defs, fn_aliases, nonneg, out);
        }
        Expr::Unary { expr: inner, .. } | Expr::InlineSample(inner) | Expr::Card(inner) | Expr::Prob(inner) => {
            collect_scope_calls_expr(fn_idx_by_qname, scope_path, param_calls_by_fn, &inner.node, inner.span, local_defs, fn_aliases, nonneg, out);
        }
        Expr::Field { base, .. } => {
            collect_scope_calls_expr(fn_idx_by_qname, scope_path, param_calls_by_fn, &base.node, base.span, local_defs, fn_aliases, nonneg, out);
        }
        Expr::Index { base, index } => {
            collect_scope_calls_expr(fn_idx_by_qname, scope_path, param_calls_by_fn, &base.node, base.span, local_defs, fn_aliases, nonneg, out);
            collect_scope_calls_expr(fn_idx_by_qname, scope_path, param_calls_by_fn, &index.node, index.span, local_defs, fn_aliases, nonneg, out);
        }
        Expr::Slice { base, start, end, .. } => {
            collect_scope_calls_expr(fn_idx_by_qname, scope_path, param_calls_by_fn, &base.node, base.span, local_defs, fn_aliases, nonneg, out);
            if let Some(s) = start {
                collect_scope_calls_expr(fn_idx_by_qname, scope_path, param_calls_by_fn, &s.node, s.span, local_defs, fn_aliases, nonneg, out);
            }
            if let Some(e) = end {
                collect_scope_calls_expr(fn_idx_by_qname, scope_path, param_calls_by_fn, &e.node, e.span, local_defs, fn_aliases, nonneg, out);
            }
        }
        Expr::Range { start, end, .. } => {
            collect_scope_calls_expr(fn_idx_by_qname, scope_path, param_calls_by_fn, &start.node, start.span, local_defs, fn_aliases, nonneg, out);
            collect_scope_calls_expr(fn_idx_by_qname, scope_path, param_calls_by_fn, &end.node, end.span, local_defs, fn_aliases, nonneg, out);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_scope_calls_expr(fn_idx_by_qname, scope_path, param_calls_by_fn, &x.node, x.span, local_defs, fn_aliases, nonneg, out);
            }
        }
        Expr::Map(pairs) => {
            for (k, v) in pairs {
                collect_scope_calls_expr(fn_idx_by_qname, scope_path, param_calls_by_fn, &k.node, k.span, local_defs, fn_aliases, nonneg, out);
                collect_scope_calls_expr(fn_idx_by_qname, scope_path, param_calls_by_fn, &v.node, v.span, local_defs, fn_aliases, nonneg, out);
            }
        }
        Expr::ListComp { elem, var, iter, filter } | Expr::SetComp { elem, var, iter, filter } => {
            collect_scope_calls_expr(fn_idx_by_qname, scope_path, param_calls_by_fn, &iter.node, iter.span, local_defs, fn_aliases, nonneg, out);
            let mut inner_defs = local_defs.clone();
            let mut inner_aliases = fn_aliases.clone();
            let mut inner_nonneg = nonneg.clone();
            let mut bound = Vec::new();
            collect_pattern_idents(var, &mut bound);
            for b in bound {
                inner_defs.remove(&b);
                inner_aliases.remove(&b);
                inner_nonneg.invalidate(&b);
            }
            if let Some(f) = filter {
                collect_scope_calls_expr(fn_idx_by_qname, scope_path, param_calls_by_fn, &f.node, f.span, &inner_defs, &inner_aliases, &inner_nonneg, out);
            }
            collect_scope_calls_expr(fn_idx_by_qname, scope_path, param_calls_by_fn, &elem.node, elem.span, &inner_defs, &inner_aliases, &inner_nonneg, out);
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            collect_scope_calls_expr(fn_idx_by_qname, scope_path, param_calls_by_fn, &cond.node, cond.span, local_defs, fn_aliases, nonneg, out);
            let mut then_nonneg = nonneg.clone();
            then_nonneg.extract_cond(&cond.node, false);
            collect_scope_calls_expr(fn_idx_by_qname, scope_path, param_calls_by_fn, &then_expr.node, then_expr.span, local_defs, fn_aliases, &then_nonneg, out);
            let mut else_nonneg = nonneg.clone();
            else_nonneg.extract_cond(&cond.node, true);
            collect_scope_calls_expr(fn_idx_by_qname, scope_path, param_calls_by_fn, &else_expr.node, else_expr.span, local_defs, fn_aliases, &else_nonneg, out);
        }
        Expr::Lambda { params, body } => {
            let mut inner_defs = local_defs.clone();
            let mut inner_aliases = fn_aliases.clone();
            let mut inner_nonneg = nonneg.clone();
            for p in params {
                inner_defs.remove(&p.name);
                inner_aliases.remove(&p.name);
                inner_nonneg.invalidate(&p.name);
            }
            match body {
                LambdaBody::Expr(e) => {
                    collect_scope_calls_expr(fn_idx_by_qname, scope_path, param_calls_by_fn, &e.node, e.span, &inner_defs, &inner_aliases, &inner_nonneg, out);
                }
                LambdaBody::Block(stmts) => {
                    collect_scope_calls(fn_idx_by_qname, scope_path, param_calls_by_fn, stmts, &mut inner_defs, &mut inner_aliases, &mut inner_nonneg, out);
                }
            }
        }
        Expr::Realizes { proto, func } => {
            collect_scope_calls_expr(fn_idx_by_qname, scope_path, param_calls_by_fn, &proto.node, proto.span, local_defs, fn_aliases, nonneg, out);
            collect_scope_calls_expr(fn_idx_by_qname, scope_path, param_calls_by_fn, &func.node, func.span, local_defs, fn_aliases, nonneg, out);
        }
        Expr::Indiff { construction, ideal, simulator } => {
            collect_scope_calls_expr(fn_idx_by_qname, scope_path, param_calls_by_fn, &construction.node, construction.span, local_defs, fn_aliases, nonneg, out);
            collect_scope_calls_expr(fn_idx_by_qname, scope_path, param_calls_by_fn, &ideal.node, ideal.span, local_defs, fn_aliases, nonneg, out);
            if let Some(sim) = simulator {
                collect_scope_calls_expr(fn_idx_by_qname, scope_path, param_calls_by_fn, &sim.node, sim.span, local_defs, fn_aliases, nonneg, out);
            }
        }
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_)
        | Expr::Ident(_) => {}
    }
}

pub(super) fn substitute_locals(expr: &Expr, defs: &BTreeMap<String, Expr>, depth: usize) -> Expr {
    if depth == 0 || defs.is_empty() {
        return expr.clone();
    }
    match expr {
        Expr::Ident(name) => match defs.get(name) {
            Some(bound) => substitute_locals(bound, defs, depth - 1),
            None => expr.clone(),
        },
        Expr::Unary { op, expr: inner } => Expr::Unary {
            op: *op,
            expr: Box::new(Spanned::new(substitute_locals(&inner.node, defs, depth), inner.span)),
        },
        Expr::Binary { op, lhs, rhs } => Expr::Binary {
            op: *op,
            lhs: Box::new(Spanned::new(substitute_locals(&lhs.node, defs, depth), lhs.span)),
            rhs: Box::new(Spanned::new(substitute_locals(&rhs.node, defs, depth), rhs.span)),
        },
        Expr::Call { callee, using, args } => Expr::Call {
            callee: Box::new(Spanned::new(substitute_locals(&callee.node, defs, depth), callee.span)),
            using: using.iter().map(|(k, e)| (k.clone(), Spanned::new(substitute_locals(&e.node, defs, depth), e.span))).collect(),
            args: args.iter().map(|a| CallArg { name: a.name.clone(), value: Spanned::new(substitute_locals(&a.value.node, defs, depth), a.value.span) }).collect(),
        },
        Expr::Slice { base, start, end, inclusive } => Expr::Slice {
            base: Box::new(Spanned::new(substitute_locals(&base.node, defs, depth), base.span)),
            start: start.as_ref().map(|s| Box::new(Spanned::new(substitute_locals(&s.node, defs, depth), s.span))),
            end: end.as_ref().map(|e| Box::new(Spanned::new(substitute_locals(&e.node, defs, depth), e.span))),
            inclusive: *inclusive,
        },
        Expr::Field { base, field } => Expr::Field {
            base: Box::new(Spanned::new(substitute_locals(&base.node, defs, depth), base.span)),
            field: field.clone(),
        },
        Expr::Tuple(xs) => Expr::Tuple(xs.iter().map(|x| Spanned::new(substitute_locals(&x.node, defs, depth), x.span)).collect()),
        Expr::List(xs) => Expr::List(xs.iter().map(|x| Spanned::new(substitute_locals(&x.node, defs, depth), x.span)).collect()),
        Expr::Index { base, index } => Expr::Index {
            base: Box::new(Spanned::new(substitute_locals(&base.node, defs, depth), base.span)),
            index: Box::new(Spanned::new(substitute_locals(&index.node, defs, depth), index.span)),
        },
        Expr::IfExpr { cond, then_expr, else_expr } => Expr::IfExpr {
            cond: Box::new(Spanned::new(substitute_locals(&cond.node, defs, depth), cond.span)),
            then_expr: Box::new(Spanned::new(substitute_locals(&then_expr.node, defs, depth), then_expr.span)),
            else_expr: Box::new(Spanned::new(substitute_locals(&else_expr.node, defs, depth), else_expr.span)),
        },
        other => other.clone(),
    }
}

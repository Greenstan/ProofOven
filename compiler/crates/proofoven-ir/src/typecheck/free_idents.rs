use proofoven_syntax::*;
use std::collections::BTreeSet;

use crate::lower::collect_pattern_idents;

pub(super) fn collect_lambda_free_idents(
    body: &LambdaBody,
    shadowed: &mut BTreeSet<String>,
    out: &mut Vec<(String, Span)>,
) {
    match body {
        LambdaBody::Expr(e) => collect_expr_free_idents(&e.node, e.span, shadowed, out),
        LambdaBody::Block(stmts) => collect_stmts_free_idents(stmts, shadowed, out),
    }
}

fn collect_stmts_free_idents(
    stmts: &[Spanned<Stmt>],
    shadowed: &mut BTreeSet<String>,
    out: &mut Vec<(String, Span)>,
) {
    let mut local_shadow = shadowed.clone();
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, value, .. } => {
                collect_expr_free_idents(&value.node, value.span, &local_shadow, out);
                collect_pattern_place_free_idents(pattern, s.span, &local_shadow, out);
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                local_shadow.extend(bound);
            }
            Stmt::Sample { pattern, dist, .. } => {
                collect_expr_free_idents(&dist.node, dist.span, &local_shadow, out);
                collect_pattern_place_free_idents(pattern, s.span, &local_shadow, out);
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                local_shadow.extend(bound);
            }
            Stmt::Recv { pattern, source, .. } => {
                collect_expr_free_idents(&source.node, source.span, &local_shadow, out);
                collect_pattern_place_free_idents(pattern, s.span, &local_shadow, out);
                let mut bound = Vec::new();
                collect_pattern_idents(pattern, &mut bound);
                local_shadow.extend(bound);
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                collect_expr_free_idents(&cond.node, cond.span, &local_shadow, out);
            }
            Stmt::Send { msg, .. }
            | Stmt::Deliver { msg, .. }
            | Stmt::Output(msg)
            | Stmt::Yield(msg)
            | Stmt::Expr(msg) => {
                collect_expr_free_idents(&msg.node, msg.span, &local_shadow, out);
            }
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
                collect_expr_free_idents(&e.node, e.span, &local_shadow, out);
            }
            Stmt::Print(es) | Stmt::Log(es) => {
                for e in es {
                    collect_expr_free_idents(&e.node, e.span, &local_shadow, out);
                }
            }
            Stmt::If { cond, then_branch, else_branch } => {
                collect_expr_free_idents(&cond.node, cond.span, &local_shadow, out);
                collect_stmts_free_idents(then_branch, &mut local_shadow, out);
                if let Some(eb) = else_branch {
                    collect_stmts_free_idents(eb, &mut local_shadow, out);
                }
            }
            Stmt::Match { scrutinee, arms } => {
                collect_expr_free_idents(&scrutinee.node, scrutinee.span, &local_shadow, out);
                for (pat, body) in arms {
                    let mut arm_shadow = local_shadow.clone();
                    let mut bound = Vec::new();
                    collect_pattern_idents(pat, &mut bound);
                    arm_shadow.extend(bound);
                    collect_stmts_free_idents(body, &mut arm_shadow, out);
                }
            }
            Stmt::For { var, iter, body, .. } => {
                collect_expr_free_idents(&iter.node, iter.span, &local_shadow, out);
                let mut loop_shadow = local_shadow.clone();
                let mut bound = Vec::new();
                collect_pattern_idents(var, &mut bound);
                loop_shadow.extend(bound);
                collect_stmts_free_idents(body, &mut loop_shadow, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_expr_free_idents(&cond.node, cond.span, &local_shadow, out);
                collect_stmts_free_idents(body, &mut local_shadow, out);
            }
            Stmt::Loop { body } => {
                collect_stmts_free_idents(body, &mut local_shadow, out);
            }
            _ => {}
        }
    }
}

fn collect_expr_free_idents(
    expr: &Expr,
    span: Span,
    shadowed: &BTreeSet<String>,
    out: &mut Vec<(String, Span)>,
) {
    match expr {
        Expr::Ident(name) => {
            if !shadowed.contains(name) {
                out.push((name.clone(), span));
            }
        }
        Expr::Call { callee, using, args } => {
            collect_expr_free_idents(&callee.node, callee.span, shadowed, out);
            for (_, e) in using {
                collect_expr_free_idents(&e.node, e.span, shadowed, out);
            }
            for a in args {
                collect_expr_free_idents(&a.value.node, a.value.span, shadowed, out);
            }
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_expr_free_idents(&lhs.node, lhs.span, shadowed, out);
            collect_expr_free_idents(&rhs.node, rhs.span, shadowed, out);
        }
        Expr::Unary { expr: inner, .. }
        | Expr::InlineSample(inner)
        | Expr::Card(inner)
        | Expr::Prob(inner) => {
            collect_expr_free_idents(&inner.node, inner.span, shadowed, out);
        }
        Expr::Field { base, .. } => {
            collect_expr_free_idents(&base.node, base.span, shadowed, out);
        }
        Expr::Index { base, index } => {
            collect_expr_free_idents(&base.node, base.span, shadowed, out);
            collect_expr_free_idents(&index.node, index.span, shadowed, out);
        }
        Expr::Slice { base, start, end, .. } => {
            collect_expr_free_idents(&base.node, base.span, shadowed, out);
            if let Some(s) = start {
                collect_expr_free_idents(&s.node, s.span, shadowed, out);
            }
            if let Some(e) = end {
                collect_expr_free_idents(&e.node, e.span, shadowed, out);
            }
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_expr_free_idents(&x.node, x.span, shadowed, out);
            }
        }
        Expr::Map(entries) => {
            for (k, v) in entries {
                collect_expr_free_idents(&k.node, k.span, shadowed, out);
                collect_expr_free_idents(&v.node, v.span, shadowed, out);
            }
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            collect_expr_free_idents(&cond.node, cond.span, shadowed, out);
            collect_expr_free_idents(&then_expr.node, then_expr.span, shadowed, out);
            collect_expr_free_idents(&else_expr.node, else_expr.span, shadowed, out);
        }
        Expr::Range { start, end, .. } => {
            collect_expr_free_idents(&start.node, start.span, shadowed, out);
            collect_expr_free_idents(&end.node, end.span, shadowed, out);
        }
        Expr::ListComp { elem, var, iter, filter }
        | Expr::SetComp { elem, var, iter, filter } => {
            collect_expr_free_idents(&iter.node, iter.span, shadowed, out);
            let mut inner_shadow = shadowed.clone();
            let mut bound = Vec::new();
            collect_pattern_idents(var, &mut bound);
            inner_shadow.extend(bound);
            collect_expr_free_idents(&elem.node, elem.span, &inner_shadow, out);
            if let Some(f) = filter {
                collect_expr_free_idents(&f.node, f.span, &inner_shadow, out);
            }
        }
        Expr::Lambda { params, body } => {
            let mut inner_shadow = shadowed.clone();
            for p in params {
                inner_shadow.insert(p.name.clone());
            }
            collect_lambda_free_idents(body, &mut inner_shadow, out);
        }
        _ => {}
    }
}

fn collect_pattern_place_free_idents(
    pattern: &Pattern,
    span: Span,
    shadowed: &BTreeSet<String>,
    out: &mut Vec<(String, Span)>,
) {
    match pattern {
        Pattern::Place { root, steps } => {
            if !shadowed.contains(root) {
                out.push((root.clone(), span));
            }
            for step in steps {
                if let PlaceStep::Index(index) = step {
                    collect_expr_free_idents(&index.node, index.span, shadowed, out);
                }
            }
        }
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            for p in ps {
                collect_pattern_place_free_idents(p, span, shadowed, out);
            }
        }
        _ => {}
    }
}

// ===========================================================================
// 11. Match Exhaustiveness on Enums & Non-Dropped verify* Checks
// ===========================================================================


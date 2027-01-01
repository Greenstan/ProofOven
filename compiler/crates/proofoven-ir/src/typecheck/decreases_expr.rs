use proofoven_syntax::*;
use std::collections::BTreeMap;

use super::decreases_calls::collect_scope_calls;
use super::decreases_check::{NonnegCtx, RecursiveCallSite};

pub(super) fn collect_scope_calls_expr(
    fn_idx_by_name: &BTreeMap<&str, usize>,
    expr: &Expr,
    span: Span,
    local_defs: &BTreeMap<String, Expr>,
    nonneg: &NonnegCtx,
    out: &mut Vec<RecursiveCallSite>,
) {
    match expr {
        Expr::Call {
            callee,
            using,
            args,
        } => {
            if let Expr::Ident(c) = &callee.node {
                if let Some(&callee_idx) = fn_idx_by_name.get(c.as_str()) {
                    let resolved_args = args
                        .iter()
                        .map(|a| {
                            (
                                a.name.clone(),
                                substitute_locals(&a.value.node, local_defs, 4),
                            )
                        })
                        .collect();
                    out.push(RecursiveCallSite {
                        callee_idx,
                        span,
                        resolved_args,
                        nonneg_vars: nonneg.vars.clone(),
                        nonneg_diffs: nonneg.diffs.clone(),
                    });
                }
            }
            collect_scope_calls_expr(
                fn_idx_by_name,
                &callee.node,
                callee.span,
                local_defs,
                nonneg,
                out,
            );
            for (_, e) in using {
                collect_scope_calls_expr(fn_idx_by_name, &e.node, e.span, local_defs, nonneg, out);
            }
            for a in args {
                collect_scope_calls_expr(
                    fn_idx_by_name,
                    &a.value.node,
                    a.value.span,
                    local_defs,
                    nonneg,
                    out,
                );
            }
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_scope_calls_expr(fn_idx_by_name, &lhs.node, lhs.span, local_defs, nonneg, out);
            collect_scope_calls_expr(fn_idx_by_name, &rhs.node, rhs.span, local_defs, nonneg, out);
        }
        Expr::Unary { expr: inner, .. }
        | Expr::InlineSample(inner)
        | Expr::Card(inner)
        | Expr::Prob(inner) => {
            collect_scope_calls_expr(
                fn_idx_by_name,
                &inner.node,
                inner.span,
                local_defs,
                nonneg,
                out,
            );
        }
        Expr::Field { base, .. } => {
            collect_scope_calls_expr(
                fn_idx_by_name,
                &base.node,
                base.span,
                local_defs,
                nonneg,
                out,
            );
        }
        Expr::Index { base, index } => {
            collect_scope_calls_expr(
                fn_idx_by_name,
                &base.node,
                base.span,
                local_defs,
                nonneg,
                out,
            );
            collect_scope_calls_expr(
                fn_idx_by_name,
                &index.node,
                index.span,
                local_defs,
                nonneg,
                out,
            );
        }
        Expr::Slice { base, start, end } => {
            collect_scope_calls_expr(
                fn_idx_by_name,
                &base.node,
                base.span,
                local_defs,
                nonneg,
                out,
            );
            if let Some(s) = start {
                collect_scope_calls_expr(fn_idx_by_name, &s.node, s.span, local_defs, nonneg, out);
            }
            if let Some(e) = end {
                collect_scope_calls_expr(fn_idx_by_name, &e.node, e.span, local_defs, nonneg, out);
            }
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_scope_calls_expr(fn_idx_by_name, &x.node, x.span, local_defs, nonneg, out);
            }
        }
        Expr::Map(pairs) => {
            for (k, v) in pairs {
                collect_scope_calls_expr(fn_idx_by_name, &k.node, k.span, local_defs, nonneg, out);
                collect_scope_calls_expr(fn_idx_by_name, &v.node, v.span, local_defs, nonneg, out);
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_scope_calls_expr(
                fn_idx_by_name,
                &cond.node,
                cond.span,
                local_defs,
                nonneg,
                out,
            );
            let mut then_nonneg = nonneg.clone();
            then_nonneg.extract_cond(&cond.node, false);
            collect_scope_calls_expr(
                fn_idx_by_name,
                &then_expr.node,
                then_expr.span,
                local_defs,
                &then_nonneg,
                out,
            );
            let mut else_nonneg = nonneg.clone();
            else_nonneg.extract_cond(&cond.node, true);
            collect_scope_calls_expr(
                fn_idx_by_name,
                &else_expr.node,
                else_expr.span,
                local_defs,
                &else_nonneg,
                out,
            );
        }
        Expr::Lambda { params, body } => {
            let mut inner_defs = local_defs.clone();
            let mut inner_nonneg = nonneg.clone();
            for p in params {
                inner_defs.remove(&p.name);
                inner_nonneg.invalidate(&p.name);
            }
            match body {
                LambdaBody::Expr(e) => {
                    collect_scope_calls_expr(
                        fn_idx_by_name,
                        &e.node,
                        e.span,
                        &inner_defs,
                        &inner_nonneg,
                        out,
                    );
                }
                LambdaBody::Block(stmts) => {
                    collect_scope_calls(
                        fn_idx_by_name,
                        stmts,
                        &mut inner_defs,
                        &mut inner_nonneg,
                        out,
                    );
                }
            }
        }
        _ => {}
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
            expr: Box::new(Spanned::new(
                substitute_locals(&inner.node, defs, depth),
                inner.span,
            )),
        },
        Expr::Binary { op, lhs, rhs } => Expr::Binary {
            op: *op,
            lhs: Box::new(Spanned::new(
                substitute_locals(&lhs.node, defs, depth),
                lhs.span,
            )),
            rhs: Box::new(Spanned::new(
                substitute_locals(&rhs.node, defs, depth),
                rhs.span,
            )),
        },
        Expr::Call { callee, using, args } => Expr::Call {
            callee: Box::new(Spanned::new(
                substitute_locals(&callee.node, defs, depth),
                callee.span,
            )),
            using: using
                .iter()
                .map(|(k, e)| (k.clone(), Spanned::new(substitute_locals(&e.node, defs, depth), e.span)))
                .collect(),
            args: args
                .iter()
                .map(|a| CallArg {
                    name: a.name.clone(),
                    value: Spanned::new(
                        substitute_locals(&a.value.node, defs, depth),
                        a.value.span,
                    ),
                })
                .collect(),
        },
        Expr::Slice { base, start, end } => Expr::Slice {
            base: Box::new(Spanned::new(
                substitute_locals(&base.node, defs, depth),
                base.span,
            )),
            start: start.as_ref().map(|s| {
                Box::new(Spanned::new(
                    substitute_locals(&s.node, defs, depth),
                    s.span,
                ))
            }),
            end: end.as_ref().map(|e| {
                Box::new(Spanned::new(
                    substitute_locals(&e.node, defs, depth),
                    e.span,
                ))
            }),
        },
        Expr::Field { base, field } => Expr::Field {
            base: Box::new(Spanned::new(
                substitute_locals(&base.node, defs, depth),
                base.span,
            )),
            field: field.clone(),
        },
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => Expr::IfExpr {
            cond: Box::new(Spanned::new(
                substitute_locals(&cond.node, defs, depth),
                cond.span,
            )),
            then_expr: Box::new(Spanned::new(
                substitute_locals(&then_expr.node, defs, depth),
                then_expr.span,
            )),
            else_expr: Box::new(Spanned::new(
                substitute_locals(&else_expr.node, defs, depth),
                else_expr.span,
            )),
        },
        other => other.clone(),
    }
}


use proofoven_syntax::{Expr, LambdaBody, Pattern, Spanned, Stmt};
use std::collections::BTreeSet;

use super::lower_expr::collect_pattern_bound_idents;

/// Exhaustive check for any residual unshadowed reference to `ident` (`DS:EXT-GW5-196`).
pub(super) fn stmts_have_free_ident(stmts: &[Spanned<Stmt>], ident: &str) -> bool {
    let mut bound = BTreeSet::new();
    stmts_have_free_ident_inner(stmts, ident, &mut bound)
}

fn stmts_have_free_ident_inner(
    stmts: &[Spanned<Stmt>],
    ident: &str,
    bound: &mut BTreeSet<String>,
) -> bool {
    for s in stmts {
        let hit = match &s.node {
            Stmt::Assign { pattern, value, .. } => {
                let h = pattern_has_free_ident(pattern, ident, bound)
                    || expr_has_free_ident(&value.node, ident, bound);
                let mut ids = Vec::new();
                collect_pattern_bound_idents(pattern, &mut ids);
                bound.extend(ids);
                h
            }
            Stmt::Sample { pattern, dist, .. } => {
                let h = pattern_has_free_ident(pattern, ident, bound)
                    || expr_has_free_ident(&dist.node, ident, bound);
                let mut ids = Vec::new();
                collect_pattern_bound_idents(pattern, &mut ids);
                bound.extend(ids);
                h
            }
            Stmt::Recv {
                pattern, source, ..
            } => {
                let h = pattern_has_free_ident(pattern, ident, bound)
                    || expr_has_free_ident(&source.node, ident, bound);
                let mut ids = Vec::new();
                collect_pattern_bound_idents(pattern, &mut ids);
                bound.extend(ids);
                h
            }
            Stmt::Return(Some(e))
            | Stmt::Output(e)
            | Stmt::Yield(e)
            | Stmt::Expr(e)
            | Stmt::Verify { cond: e, .. }
            | Stmt::Assert { cond: e, .. }
            | Stmt::Send { msg: e, .. }
            | Stmt::Deliver { msg: e, .. }
            | Stmt::Break(Some(e))
            | Stmt::StepRound { round: e } => expr_has_free_ident(&e.node, ident, bound),
            Stmt::Return(None) | Stmt::Abort(_) | Stmt::Break(None) | Stmt::Continue => false,
            Stmt::Leak(args) | Stmt::Plot { args } => args
                .iter()
                .any(|a| expr_has_free_ident(&a.value.node, ident, bound)),
            Stmt::Print(es) | Stmt::Log(es) => {
                es.iter().any(|e| expr_has_free_ident(&e.node, ident, bound))
            }
            Stmt::Time { expr, iters, .. } => {
                expr_has_free_ident(&expr.node, ident, bound)
                    || iters
                        .as_ref()
                        .is_some_and(|i| expr_has_free_ident(&i.node, ident, bound))
            }
            Stmt::BigO { target, vary } => {
                expr_has_free_ident(&target.node, ident, bound)
                    || vary
                        .iter()
                        .any(|(_, e)| expr_has_free_ident(&e.node, ident, bound))
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let mut tb = bound.clone();
                let mut eb = bound.clone();
                expr_has_free_ident(&cond.node, ident, bound)
                    || stmts_have_free_ident_inner(then_branch, ident, &mut tb)
                    || else_branch
                        .as_deref()
                        .is_some_and(|b| stmts_have_free_ident_inner(b, ident, &mut eb))
            }
            Stmt::For { var, iter, body } => {
                let mut lb = bound.clone();
                let mut ids = Vec::new();
                collect_pattern_bound_idents(var, &mut ids);
                lb.extend(ids);
                pattern_has_free_ident(var, ident, bound)
                    || expr_has_free_ident(&iter.node, ident, bound)
                    || stmts_have_free_ident_inner(body, ident, &mut lb)
            }
            Stmt::While {
                cond,
                expected_iters,
                body,
            } => {
                let mut lb = bound.clone();
                expr_has_free_ident(&cond.node, ident, bound)
                    || expected_iters
                        .as_ref()
                        .is_some_and(|e| expr_has_free_ident(&e.node, ident, bound))
                    || stmts_have_free_ident_inner(body, ident, &mut lb)
            }
            Stmt::Loop { body } => {
                let mut lb = bound.clone();
                stmts_have_free_ident_inner(body, ident, &mut lb)
            }
            Stmt::Match { scrutinee, arms } => {
                expr_has_free_ident(&scrutinee.node, ident, bound)
                    || arms.iter().any(|(pat, ab)| {
                        let mut ab_bound = bound.clone();
                        let mut ids = Vec::new();
                        collect_pattern_bound_idents(pat, &mut ids);
                        ab_bound.extend(ids);
                        pattern_has_free_ident(pat, ident, bound)
                            || stmts_have_free_ident_inner(ab, ident, &mut ab_bound)
                    })
            }
        };
        if hit {
            return true;
        }
    }
    false
}

fn pattern_has_free_ident(pat: &Pattern, ident: &str, bound: &BTreeSet<String>) -> bool {
    match pat {
        Pattern::Index { base, index } => {
            (base == ident && !bound.contains(ident))
                || expr_has_free_ident(&index.node, ident, bound)
        }
        Pattern::Field { base, .. } => base == ident && !bound.contains(ident),
        Pattern::Place { root, steps } => {
            (root == ident && !bound.contains(ident))
                || steps.iter().any(|step| match step {
                    proofoven_syntax::PlaceStep::Index(i) => {
                        expr_has_free_ident(&i.node, ident, bound)
                    }
                    proofoven_syntax::PlaceStep::Field(_) => false,
                })
        }
        Pattern::Literal(e) => expr_has_free_ident(&e.node, ident, bound),
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            ps.iter().any(|p| pattern_has_free_ident(p, ident, bound))
        }
        Pattern::Ident(_) | Pattern::Wildcard => false,
    }
}

fn expr_has_free_ident(expr: &Expr, ident: &str, bound: &BTreeSet<String>) -> bool {
    match expr {
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_) => false,
        Expr::Ident(s) => s == ident && !bound.contains(ident),
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => expr_has_free_ident(&expr.node, ident, bound),
        Expr::Binary { lhs, rhs, .. } => {
            expr_has_free_ident(&lhs.node, ident, bound)
                || expr_has_free_ident(&rhs.node, ident, bound)
        }
        Expr::Call {
            callee,
            using,
            args,
        } => {
            expr_has_free_ident(&callee.node, ident, bound)
                || using.iter().any(|(k, v)| {
                    (k == ident && !bound.contains(ident))
                        || expr_has_free_ident(&v.node, ident, bound)
                })
                || args
                    .iter()
                    .any(|a| expr_has_free_ident(&a.value.node, ident, bound))
        }
        Expr::Field { base, .. } => expr_has_free_ident(&base.node, ident, bound),
        Expr::Index { base, index } => {
            expr_has_free_ident(&base.node, ident, bound)
                || expr_has_free_ident(&index.node, ident, bound)
        }
        Expr::Slice { base, start, end, .. } => {
            expr_has_free_ident(&base.node, ident, bound)
                || start
                    .as_ref()
                    .is_some_and(|s| expr_has_free_ident(&s.node, ident, bound))
                || end
                    .as_ref()
                    .is_some_and(|e| expr_has_free_ident(&e.node, ident, bound))
        }
        Expr::Range { start, end, .. } => {
            expr_has_free_ident(&start.node, ident, bound)
                || expr_has_free_ident(&end.node, ident, bound)
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            xs.iter().any(|x| expr_has_free_ident(&x.node, ident, bound))
        }
        Expr::Map(entries) => entries.iter().any(|(k, v)| {
            expr_has_free_ident(&k.node, ident, bound) || expr_has_free_ident(&v.node, ident, bound)
        }),
        Expr::ListComp {
            elem,
            var,
            iter,
            filter,
        }
        | Expr::SetComp {
            elem,
            var,
            iter,
            filter,
        } => {
            let mut inner = bound.clone();
            let mut ids = Vec::new();
            collect_pattern_bound_idents(var, &mut ids);
            inner.extend(ids);
            pattern_has_free_ident(var, ident, bound)
                || expr_has_free_ident(&iter.node, ident, bound)
                || expr_has_free_ident(&elem.node, ident, &inner)
                || filter
                    .as_ref()
                    .is_some_and(|f| expr_has_free_ident(&f.node, ident, &inner))
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            expr_has_free_ident(&cond.node, ident, bound)
                || expr_has_free_ident(&then_expr.node, ident, bound)
                || expr_has_free_ident(&else_expr.node, ident, bound)
        }
        Expr::Lambda { params, body } => {
            let mut inner = bound.clone();
            for p in params {
                inner.insert(p.name.clone());
            }
            match body {
                LambdaBody::Expr(e) => expr_has_free_ident(&e.node, ident, &inner),
                LambdaBody::Block(bs) => stmts_have_free_ident_inner(bs, ident, &mut inner),
            }
        }
        Expr::Realizes { proto, func } => {
            expr_has_free_ident(&proto.node, ident, bound)
                || expr_has_free_ident(&func.node, ident, bound)
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            expr_has_free_ident(&construction.node, ident, bound)
                || expr_has_free_ident(&ideal.node, ident, bound)
                || simulator
                    .as_ref()
                    .is_some_and(|s| expr_has_free_ident(&s.node, ident, bound))
        }
    }
}


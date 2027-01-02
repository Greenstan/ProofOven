//! Span-free canonical AST equality for statement lists.

use super::ast_eq::{
    call_arg_eq_ignore_span, expr_eq_ignore_span, pattern_eq_ignore_span, type_expr_eq_ignore_span,
};
use proofoven_syntax::{Spanned, Stmt};

pub(crate) fn stmt_eq_ignore_span(a: &Stmt, b: &Stmt) -> bool {
    match (a, b) {
        (
            Stmt::Assign {
                pattern: p1,
                ty: t1,
                value: v1,
            },
            Stmt::Assign {
                pattern: p2,
                ty: t2,
                value: v2,
            },
        ) => {
            pattern_eq_ignore_span(p1, p2)
                && match (t1, t2) {
                    (Some(x), Some(y)) => type_expr_eq_ignore_span(x, y),
                    (None, None) => true,
                    _ => false,
                }
                && expr_eq_ignore_span(&v1.node, &v2.node)
        }
        (
            Stmt::Sample {
                pattern: p1,
                ty: t1,
                dist: d1,
            },
            Stmt::Sample {
                pattern: p2,
                ty: t2,
                dist: d2,
            },
        ) => {
            pattern_eq_ignore_span(p1, p2)
                && match (t1, t2) {
                    (Some(x), Some(y)) => type_expr_eq_ignore_span(x, y),
                    (None, None) => true,
                    _ => false,
                }
                && expr_eq_ignore_span(&d1.node, &d2.node)
        }
        (
            Stmt::Recv {
                pattern: p1,
                ty: t1,
                source: s1,
                from_recv: f1,
            },
            Stmt::Recv {
                pattern: p2,
                ty: t2,
                source: s2,
                from_recv: f2,
            },
        ) => {
            f1 == f2
                && pattern_eq_ignore_span(p1, p2)
                && match (t1, t2) {
                    (Some(x), Some(y)) => type_expr_eq_ignore_span(x, y),
                    (None, None) => true,
                    _ => false,
                }
                && expr_eq_ignore_span(&s1.node, &s2.node)
        }
        (
            Stmt::Verify {
                cond: c1,
                abort_msg: m1,
            },
            Stmt::Verify {
                cond: c2,
                abort_msg: m2,
            },
        ) => m1 == m2 && expr_eq_ignore_span(&c1.node, &c2.node),
        (
            Stmt::Assert { cond: c1, msg: m1 },
            Stmt::Assert { cond: c2, msg: m2 },
        ) => m1 == m2 && expr_eq_ignore_span(&c1.node, &c2.node),
        (Stmt::Print(xs), Stmt::Print(ys)) | (Stmt::Log(xs), Stmt::Log(ys)) => {
            xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(ys.iter())
                    .all(|(x, y)| expr_eq_ignore_span(&x.node, &y.node))
        }
        (Stmt::Output(e1), Stmt::Output(e2))
        | (Stmt::Yield(e1), Stmt::Yield(e2))
        | (Stmt::StepRound { round: e1 }, Stmt::StepRound { round: e2 })
        | (Stmt::Expr(e1), Stmt::Expr(e2)) => expr_eq_ignore_span(&e1.node, &e2.node),
        (
            Stmt::Deliver { party: p1, msg: m1 },
            Stmt::Deliver { party: p2, msg: m2 },
        ) => p1 == p2 && expr_eq_ignore_span(&m1.node, &m2.node),
        (Stmt::Leak(a1), Stmt::Leak(a2)) | (Stmt::Plot { args: a1 }, Stmt::Plot { args: a2 }) => {
            a1.len() == a2.len()
                && a1
                    .iter()
                    .zip(a2.iter())
                    .all(|(x, y)| call_arg_eq_ignore_span(x, y))
        }
        (
            Stmt::Send { msg: m1, to: t1 },
            Stmt::Send { msg: m2, to: t2 },
        ) => t1 == t2 && expr_eq_ignore_span(&m1.node, &m2.node),
        (Stmt::Return(e1), Stmt::Return(e2)) | (Stmt::Break(e1), Stmt::Break(e2)) => {
            match (e1, e2) {
                (Some(x), Some(y)) => expr_eq_ignore_span(&x.node, &y.node),
                (None, None) => true,
                _ => false,
            }
        }
        (Stmt::Abort(m1), Stmt::Abort(m2)) => m1 == m2,
        (Stmt::Continue, Stmt::Continue) => true,
        (
            Stmt::For {
                var: v1,
                iter: i1,
                body: b1,
            },
            Stmt::For {
                var: v2,
                iter: i2,
                body: b2,
            },
        ) => {
            pattern_eq_ignore_span(v1, v2)
                && expr_eq_ignore_span(&i1.node, &i2.node)
                && stmts_eq_ignore_span(b1, b2)
        }
        (
            Stmt::While {
                cond: c1,
                expected_iters: e1,
                body: b1,
            },
            Stmt::While {
                cond: c2,
                expected_iters: e2,
                body: b2,
            },
        ) => {
            expr_eq_ignore_span(&c1.node, &c2.node)
                && match (e1, e2) {
                    (Some(x), Some(y)) => expr_eq_ignore_span(&x.node, &y.node),
                    (None, None) => true,
                    _ => false,
                }
                && stmts_eq_ignore_span(b1, b2)
        }
        (Stmt::Loop { body: b1 }, Stmt::Loop { body: b2 }) => stmts_eq_ignore_span(b1, b2),
        (
            Stmt::If {
                cond: c1,
                then_branch: t1,
                else_branch: e1,
            },
            Stmt::If {
                cond: c2,
                then_branch: t2,
                else_branch: e2,
            },
        ) => {
            expr_eq_ignore_span(&c1.node, &c2.node)
                && stmts_eq_ignore_span(t1, t2)
                && match (e1, e2) {
                    (Some(x), Some(y)) => stmts_eq_ignore_span(x, y),
                    (None, None) => true,
                    _ => false,
                }
        }
        (
            Stmt::Match {
                scrutinee: s1,
                arms: a1,
            },
            Stmt::Match {
                scrutinee: s2,
                arms: a2,
            },
        ) => {
            expr_eq_ignore_span(&s1.node, &s2.node)
                && a1.len() == a2.len()
                && a1.iter().zip(a2.iter()).all(|((p1, b1), (p2, b2))| {
                    pattern_eq_ignore_span(p1, p2) && stmts_eq_ignore_span(b1, b2)
                })
        }
        (
            Stmt::Time {
                expr: e1,
                iters: i1,
                device: d1,
            },
            Stmt::Time {
                expr: e2,
                iters: i2,
                device: d2,
            },
        ) => {
            expr_eq_ignore_span(&e1.node, &e2.node)
                && match (i1, i2) {
                    (Some(x), Some(y)) => expr_eq_ignore_span(&x.node, &y.node),
                    (None, None) => true,
                    _ => false,
                }
                && d1 == d2
        }
        (
            Stmt::BigO {
                target: t1,
                vary: v1,
            },
            Stmt::BigO {
                target: t2,
                vary: v2,
            },
        ) => {
            expr_eq_ignore_span(&t1.node, &t2.node)
                && v1.len() == v2.len()
                && v1
                    .iter()
                    .zip(v2.iter())
                    .all(|((k1, e1), (k2, e2))| k1 == k2 && expr_eq_ignore_span(&e1.node, &e2.node))
        }
        _ => false,
    }
}

pub(crate) fn stmts_eq_ignore_span(a: &[Spanned<Stmt>], b: &[Spanned<Stmt>]) -> bool {
    a.len() == b.len()
        && a.iter()
            .zip(b.iter())
            .all(|(x, y)| stmt_eq_ignore_span(&x.node, &y.node))
}

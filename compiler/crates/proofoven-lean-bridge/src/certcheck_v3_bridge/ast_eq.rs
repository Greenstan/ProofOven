//! Span-free canonical AST equality for assumptions, types, patterns, and expressions.

use super::stmt_eq::stmts_eq_ignore_span;
use proofoven_syntax::{
    CallArg, Expr, LambdaBody, Param, Pattern, PlaceStep, Spanned, TypeArg, TypeExpr,
};

pub(crate) fn normalize_assumption_name(raw: &str) -> String {
    raw.split('(')
        .next()
        .unwrap_or(raw)
        .trim()
        .replace('-', "_")
        .to_ascii_uppercase()
}

pub(crate) fn type_arg_eq_ignore_span(a: &TypeArg, b: &TypeArg) -> bool {
    match (a, b) {
        (TypeArg::Type(t1), TypeArg::Type(t2)) => type_expr_eq_ignore_span(t1, t2),
        (TypeArg::Expr(e1), TypeArg::Expr(e2)) => expr_eq_ignore_span(&e1.node, &e2.node),
        (
            TypeArg::Named {
                name: n1,
                value: v1,
            },
            TypeArg::Named {
                name: n2,
                value: v2,
            },
        ) => n1 == n2 && type_arg_eq_ignore_span(v1, v2),
        (TypeArg::Star, TypeArg::Star) => true,
        _ => false,
    }
}

pub(crate) fn type_expr_eq_ignore_span(a: &TypeExpr, b: &TypeExpr) -> bool {
    match (a, b) {
        (
            TypeExpr::Named { path: p1, args: a1 },
            TypeExpr::Named { path: p2, args: a2 },
        ) => {
            p1 == p2
                && a1.len() == a2.len()
                && a1
                    .iter()
                    .zip(a2.iter())
                    .all(|(x, y)| type_arg_eq_ignore_span(x, y))
        }
        (TypeExpr::Bits(e1), TypeExpr::Bits(e2)) => match (e1, e2) {
            (Some(x), Some(y)) => expr_eq_ignore_span(&x.node, &y.node),
            (None, None) => true,
            _ => false,
        },
        (TypeExpr::Word(e1), TypeExpr::Word(e2)) => expr_eq_ignore_span(&e1.node, &e2.node),
        (
            TypeExpr::Array { elem: e1, len: l1 },
            TypeExpr::Array { elem: e2, len: l2 },
        ) => {
            type_expr_eq_ignore_span(e1, e2)
                && match (l1, l2) {
                    (Some(x), Some(y)) => expr_eq_ignore_span(&x.node, &y.node),
                    (None, None) => true,
                    _ => false,
                }
        }
        (TypeExpr::Tuple(t1), TypeExpr::Tuple(t2)) => {
            t1.len() == t2.len()
                && t1
                    .iter()
                    .zip(t2.iter())
                    .all(|(x, y)| type_expr_eq_ignore_span(x, y))
        }
        (
            TypeExpr::Fn {
                params: p1,
                ret: r1,
            },
            TypeExpr::Fn {
                params: p2,
                ret: r2,
            },
        ) => {
            p1.len() == p2.len()
                && p1
                    .iter()
                    .zip(p2.iter())
                    .all(|(x, y)| type_expr_eq_ignore_span(x, y))
                && type_expr_eq_ignore_span(r1, r2)
        }
        (
            TypeExpr::Circuit {
                input: i1,
                output: o1,
            },
            TypeExpr::Circuit {
                input: i2,
                output: o2,
            },
        ) => type_expr_eq_ignore_span(i1, i2) && type_expr_eq_ignore_span(o1, o2),
        (
            TypeExpr::Share {
                inner: i1,
                threshold: t1,
            },
            TypeExpr::Share {
                inner: i2,
                threshold: t2,
            },
        ) => type_expr_eq_ignore_span(i1, i2) && expr_eq_ignore_span(&t1.node, &t2.node),
        _ => false,
    }
}

pub(crate) fn param_eq_ignore_span(a: &Param, b: &Param) -> bool {
    a.name == b.name
        && a.is_secparam == b.is_secparam
        && a.is_const == b.is_const
        && match (&a.ty, &b.ty) {
            (Some(t1), Some(t2)) => type_expr_eq_ignore_span(t1, t2),
            (None, None) => true,
            _ => false,
        }
        && match (&a.default, &b.default) {
            (Some(d1), Some(d2)) => expr_eq_ignore_span(&d1.node, &d2.node),
            (None, None) => true,
            _ => false,
        }
}

pub(crate) fn pattern_eq_ignore_span(a: &Pattern, b: &Pattern) -> bool {
    match (a, b) {
        (Pattern::Ident(x), Pattern::Ident(y)) => x == y,
        (Pattern::Wildcard, Pattern::Wildcard) => true,
        (Pattern::Tuple(xs), Pattern::Tuple(ys)) => {
            xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(ys.iter())
                    .all(|(x, y)| pattern_eq_ignore_span(x, y))
        }
        (
            Pattern::Index {
                base: b1,
                index: i1,
            },
            Pattern::Index {
                base: b2,
                index: i2,
            },
        ) => b1 == b2 && expr_eq_ignore_span(&i1.node, &i2.node),
        (
            Pattern::Field {
                base: b1,
                field: f1,
            },
            Pattern::Field {
                base: b2,
                field: f2,
            },
        ) => b1 == b2 && f1 == f2,
        (
            Pattern::Place {
                root: r1,
                steps: s1,
            },
            Pattern::Place {
                root: r2,
                steps: s2,
            },
        ) => {
            r1 == r2
                && s1.len() == s2.len()
                && s1.iter().zip(s2.iter()).all(|(x, y)| match (x, y) {
                    (PlaceStep::Index(i1), PlaceStep::Index(i2)) => {
                        expr_eq_ignore_span(&i1.node, &i2.node)
                    }
                    (PlaceStep::Field(f1), PlaceStep::Field(f2)) => f1 == f2,
                    _ => false,
                })
        }
        (Pattern::Literal(e1), Pattern::Literal(e2)) => expr_eq_ignore_span(&e1.node, &e2.node),
        (
            Pattern::Constructor { name: n1, args: a1 },
            Pattern::Constructor { name: n2, args: a2 },
        ) => {
            n1 == n2
                && a1.len() == a2.len()
                && a1
                    .iter()
                    .zip(a2.iter())
                    .all(|(x, y)| pattern_eq_ignore_span(x, y))
        }
        _ => false,
    }
}

pub(crate) fn call_arg_eq_ignore_span(a: &CallArg, b: &CallArg) -> bool {
    a.name == b.name && expr_eq_ignore_span(&a.value.node, &b.value.node)
}

pub(crate) fn lambda_body_eq_ignore_span(a: &LambdaBody, b: &LambdaBody) -> bool {
    match (a, b) {
        (LambdaBody::Expr(e1), LambdaBody::Expr(e2)) => expr_eq_ignore_span(&e1.node, &e2.node),
        (LambdaBody::Block(s1), LambdaBody::Block(s2)) => stmts_eq_ignore_span(s1, s2),
        _ => false,
    }
}

fn opt_spanned_expr_eq(a: &Option<Box<Spanned<Expr>>>, b: &Option<Box<Spanned<Expr>>>) -> bool {
    match (a, b) {
        (Some(x), Some(y)) => expr_eq_ignore_span(&x.node, &y.node),
        (None, None) => true,
        _ => false,
    }
}

pub(crate) fn expr_eq_ignore_span(a: &Expr, b: &Expr) -> bool {
    match (a, b) {
        (Expr::Int(x), Expr::Int(y)) => x == y,
        (Expr::BigInt(x), Expr::BigInt(y)) => x == y,
        (Expr::Float(x), Expr::Float(y)) => x.to_bits() == y.to_bits(),
        (Expr::Bool(x), Expr::Bool(y)) => x == y,
        (Expr::Str(x), Expr::Str(y)) => x == y,
        (
            Expr::Bits {
                raw: r1,
                width: w1,
            },
            Expr::Bits {
                raw: r2,
                width: w2,
            },
        ) => r1 == r2 && w1 == w2,
        (Expr::HexBytes(x), Expr::HexBytes(y)) => x == y,
        (Expr::Ident(x), Expr::Ident(y)) => x == y,
        (
            Expr::Unary { op: o1, expr: e1 },
            Expr::Unary { op: o2, expr: e2 },
        ) => o1 == o2 && expr_eq_ignore_span(&e1.node, &e2.node),
        (
            Expr::Binary {
                op: o1,
                lhs: l1,
                rhs: r1,
            },
            Expr::Binary {
                op: o2,
                lhs: l2,
                rhs: r2,
            },
        ) => {
            o1 == o2
                && expr_eq_ignore_span(&l1.node, &l2.node)
                && expr_eq_ignore_span(&r1.node, &r2.node)
        }
        (
            Expr::Call {
                callee: c1,
                using: u1,
                args: a1,
            },
            Expr::Call {
                callee: c2,
                using: u2,
                args: a2,
            },
        ) => {
            expr_eq_ignore_span(&c1.node, &c2.node)
                && u1.len() == u2.len()
                && u1
                    .iter()
                    .zip(u2.iter())
                    .all(|((k1, v1), (k2, v2))| k1 == k2 && expr_eq_ignore_span(&v1.node, &v2.node))
                && a1.len() == a2.len()
                && a1
                    .iter()
                    .zip(a2.iter())
                    .all(|(x, y)| call_arg_eq_ignore_span(x, y))
        }
        (
            Expr::Field {
                base: b1,
                field: f1,
            },
            Expr::Field {
                base: b2,
                field: f2,
            },
        ) => f1 == f2 && expr_eq_ignore_span(&b1.node, &b2.node),
        (
            Expr::Index {
                base: b1,
                index: i1,
            },
            Expr::Index {
                base: b2,
                index: i2,
            },
        ) => expr_eq_ignore_span(&b1.node, &b2.node) && expr_eq_ignore_span(&i1.node, &i2.node),
        (
            Expr::Slice {
                base: b1,
                start: s1,
                end: e1,
                inclusive: i1,
            },
            Expr::Slice {
                base: b2,
                start: s2,
                end: e2,
                inclusive: i2,
            },
        ) => {
            i1 == i2
                && expr_eq_ignore_span(&b1.node, &b2.node)
                && opt_spanned_expr_eq(s1, s2)
                && opt_spanned_expr_eq(e1, e2)
        }
        (
            Expr::Range {
                start: s1,
                end: e1,
                inclusive: i1,
            },
            Expr::Range {
                start: s2,
                end: e2,
                inclusive: i2,
            },
        ) => {
            i1 == i2
                && expr_eq_ignore_span(&s1.node, &s2.node)
                && expr_eq_ignore_span(&e1.node, &e2.node)
        }
        (Expr::Tuple(xs), Expr::Tuple(ys))
        | (Expr::List(xs), Expr::List(ys))
        | (Expr::Set(xs), Expr::Set(ys)) => {
            xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(ys.iter())
                    .all(|(x, y)| expr_eq_ignore_span(&x.node, &y.node))
        }
        (Expr::Map(xs), Expr::Map(ys)) => {
            xs.len() == ys.len()
                && xs.iter().zip(ys.iter()).all(|((k1, v1), (k2, v2))| {
                    expr_eq_ignore_span(&k1.node, &k2.node)
                        && expr_eq_ignore_span(&v1.node, &v2.node)
                })
        }
        (
            Expr::ListComp {
                elem: e1,
                var: v1,
                iter: i1,
                filter: f1,
            },
            Expr::ListComp {
                elem: e2,
                var: v2,
                iter: i2,
                filter: f2,
            },
        )
        | (
            Expr::SetComp {
                elem: e1,
                var: v1,
                iter: i1,
                filter: f1,
            },
            Expr::SetComp {
                elem: e2,
                var: v2,
                iter: i2,
                filter: f2,
            },
        ) => {
            expr_eq_ignore_span(&e1.node, &e2.node)
                && pattern_eq_ignore_span(v1, v2)
                && expr_eq_ignore_span(&i1.node, &i2.node)
                && opt_spanned_expr_eq(f1, f2)
        }
        (
            Expr::Lambda {
                params: p1,
                body: b1,
            },
            Expr::Lambda {
                params: p2,
                body: b2,
            },
        ) => {
            p1.len() == p2.len()
                && p1
                    .iter()
                    .zip(p2.iter())
                    .all(|(x, y)| param_eq_ignore_span(x, y))
                && lambda_body_eq_ignore_span(b1, b2)
        }
        (Expr::InlineSample(e1), Expr::InlineSample(e2))
        | (Expr::Card(e1), Expr::Card(e2))
        | (Expr::Prob(e1), Expr::Prob(e2)) => expr_eq_ignore_span(&e1.node, &e2.node),
        (
            Expr::IfExpr {
                cond: c1,
                then_expr: t1,
                else_expr: e1,
            },
            Expr::IfExpr {
                cond: c2,
                then_expr: t2,
                else_expr: e2,
            },
        ) => {
            expr_eq_ignore_span(&c1.node, &c2.node)
                && expr_eq_ignore_span(&t1.node, &t2.node)
                && expr_eq_ignore_span(&e1.node, &e2.node)
        }
        (
            Expr::Realizes { proto: p1, func: f1 },
            Expr::Realizes { proto: p2, func: f2 },
        ) => expr_eq_ignore_span(&p1.node, &p2.node) && expr_eq_ignore_span(&f1.node, &f2.node),
        (
            Expr::Indiff {
                construction: c1,
                ideal: i1,
                simulator: s1,
            },
            Expr::Indiff {
                construction: c2,
                ideal: i2,
                simulator: s2,
            },
        ) => {
            expr_eq_ignore_span(&c1.node, &c2.node)
                && expr_eq_ignore_span(&i1.node, &i2.node)
                && opt_spanned_expr_eq(s1, s2)
        }
        _ => false,
    }
}

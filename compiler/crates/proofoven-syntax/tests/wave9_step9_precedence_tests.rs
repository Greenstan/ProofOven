use proofoven_syntax::ast::{BinOp, CallArg, Expr, Spanned, UnaryOp};
use proofoven_syntax::parse_expr;

fn expr(src: &str) -> Spanned<Expr> {
    parse_expr(src).unwrap_or_else(|e| panic!("parse failed for `{src}`: {e:#?}"))
}

fn is_ident(e: &Spanned<Expr>, want: &str) -> bool {
    matches!(&e.node, Expr::Ident(s) if s == want)
}

fn is_inv_of_ident(e: &Spanned<Expr>, want: &str) -> bool {
    matches!(
        &e.node,
        Expr::Unary {
            op: UnaryOp::Inv,
            expr
        } if is_ident(expr, want)
    )
}

#[test]
fn step9_postfix_inverse_golden_precedence() {
    // x^-1
    let e = expr("x^-1");
    assert!(is_inv_of_ident(&e, "x"), "x^-1 must be Inv(x): {e:#?}");

    // -x^-1 = -(x^-1)
    let e = expr("-x^-1");
    match &e.node {
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => assert!(
            is_inv_of_ident(inner, "x"),
            "-x^-1 must be Neg(Inv(x)): {e:#?}"
        ),
        other => panic!("-x^-1 must be Unary(Neg, ..), got {other:#?}"),
    }

    // encrypt^-1
    let e = expr("encrypt^-1");
    assert!(
        is_inv_of_ident(&e, "encrypt"),
        "encrypt^-1 must be Inv(encrypt): {e:#?}"
    );

    // f^-1(x) = (f^-1)(x) = Call { callee: Inv(f), args: [x] }
    let e = expr("f^-1(x)");
    match &e.node {
        Expr::Call { callee, args, .. } => {
            assert!(
                is_inv_of_ident(callee, "f"),
                "f^-1(x) callee must be Inv(f): {e:#?}"
            );
            assert_eq!(args.len(), 1);
            assert!(
                matches!(&args[0], CallArg { name: None, value } if is_ident(value, "x")),
                "f^-1(x) argument must be x: {e:#?}"
            );
        }
        other => panic!("f^-1(x) must be a Call, got {other:#?}"),
    }
    // Parenthesized inverse has the same call shape: (f^-1)(x).
    let e_paren = expr("(f^-1)(x)");
    match &e_paren.node {
        Expr::Call { callee, args, .. } => {
            assert!(
                is_inv_of_ident(callee, "f"),
                "(f^-1)(x) callee must be Inv(f): {e_paren:#?}"
            );
            assert_eq!(args.len(), 1);
            assert!(
                matches!(&args[0], CallArg { name: None, value } if is_ident(value, "x")),
                "(f^-1)(x) argument must be x: {e_paren:#?}"
            );
        }
        other => panic!("(f^-1)(x) must be a Call, got {other:#?}"),
    }

    // MyShift.encrypt^-1(ct, k)
    let e = expr("MyShift.encrypt^-1(ct, k)");
    match &e.node {
        Expr::Call { callee, args, .. } => {
            match &callee.node {
                Expr::Unary {
                    op: UnaryOp::Inv,
                    expr: target,
                } => match &target.node {
                    Expr::Field { base, field } => {
                        assert!(is_ident(base, "MyShift"));
                        assert_eq!(field, "encrypt");
                    }
                    other => panic!("expected Field(MyShift, encrypt), got {other:#?}"),
                },
                other => panic!("expected Inv(Field(..)), got {other:#?}"),
            }
            assert_eq!(args.len(), 2);
        }
        other => panic!("expected Call, got {other:#?}"),
    }
}

#[test]
fn step9_unary_minus_binds_looser_than_power_so_minus_two_squared_is_minus_four() {
    // -2^2 = -(2^2), i.e. -4 (not (-2)^2 = 4).
    let e = expr("-2^2");
    match &e.node {
        Expr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => match &inner.node {
            Expr::Binary {
                op: BinOp::Pow,
                lhs,
                rhs,
            } => {
                assert_eq!(lhs.node, Expr::Int(2));
                assert_eq!(rhs.node, Expr::Int(2));
            }
            other => panic!("-2^2 inner must be Pow(2, 2), got {other:#?}"),
        },
        other => panic!("-2^2 must be Neg(Pow(2, 2)), got {other:#?}"),
    }

    // (-2)^2 keeps the explicit grouping as Pow(Neg(2), 2).
    let e = expr("(-2)^2");
    assert!(matches!(
        &e.node,
        Expr::Binary {
            op: BinOp::Pow,
            lhs,
            ..
        } if matches!(
            &lhs.node,
            Expr::Unary {
                op: UnaryOp::Neg,
                ..
            }
        )
    ));

    // 2^-2 remains Pow(2, Neg(2)).
    let e = expr("2^-2");
    assert!(matches!(
        &e.node,
        Expr::Binary {
            op: BinOp::Pow,
            rhs,
            ..
        } if matches!(
            &rhs.node,
            Expr::Unary {
                op: UnaryOp::Neg,
                ..
            }
        )
    ));
}

#[test]
fn step9_not_binds_looser_than_comparison_and_tighter_than_and() {
    // not a == b => not (a == b)
    let e = expr("not a == b");
    match &e.node {
        Expr::Unary {
            op: UnaryOp::Not,
            expr: inner,
        } => match &inner.node {
            Expr::Binary {
                op: BinOp::Eq,
                lhs,
                rhs,
            } => {
                assert!(is_ident(lhs, "a"));
                assert!(is_ident(rhs, "b"));
            }
            other => panic!("not a == b inner must be Eq(a, b), got {other:#?}"),
        },
        other => panic!("not a == b must be Not(Eq(a, b)), got {other:#?}"),
    }

    // not a and b => (not a) and b
    let e = expr("not a and b");
    match &e.node {
        Expr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
        } => {
            assert!(
                matches!(
                    &lhs.node,
                    Expr::Unary {
                        op: UnaryOp::Not,
                        expr
                    } if is_ident(expr, "a")
                ),
                "not a and b lhs must be Not(a): {e:#?}"
            );
            assert!(is_ident(rhs, "b"));
        }
        other => panic!("not a and b must be And(Not(a), b), got {other:#?}"),
    }
}

#[test]
fn step9_pipe_binds_tighter_than_comparison() {
    // x |> f == y => (x |> f) == y => Eq(Call(f, [x]), y)
    let e = expr("x |> f == y");
    match &e.node {
        Expr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } => {
            match &lhs.node {
                Expr::Call { callee, args, .. } => {
                    assert!(is_ident(callee, "f"));
                    assert_eq!(args.len(), 1);
                    assert!(is_ident(&args[0].value, "x"));
                }
                other => panic!("pipe must bind before comparison, got lhs {other:#?}"),
            }
            assert!(is_ident(rhs, "y"));
        }
        other => panic!("x |> f == y must be Eq(Call(f, [x]), y), got {other:#?}"),
    }
}

#[test]
fn step9_comparisons_chain_left_associatively_and_inter_beats_union() {
    // a < b < c => (a < b) < c
    let e = expr("a < b < c");
    match &e.node {
        Expr::Binary {
            op: BinOp::Lt,
            lhs,
            rhs,
        } => {
            assert!(
                matches!(
                    &lhs.node,
                    Expr::Binary {
                        op: BinOp::Lt,
                        ..
                    }
                ),
                "chained comparison must be left-associative: {e:#?}"
            );
            assert!(is_ident(rhs, "c"));
        }
        other => panic!("expected Lt(Lt(a, b), c), got {other:#?}"),
    }

    // {1} union {2} inter {2} => Union(Set{1}, Inter(Set{2}, Set{2}))
    let e = expr("{1} union {2} inter {2}");
    match &e.node {
        Expr::Binary {
            op: BinOp::Union,
            rhs,
            ..
        } => assert!(
            matches!(
                &rhs.node,
                Expr::Binary {
                    op: BinOp::Inter,
                    ..
                }
            ),
            "inter must bind tighter than union: {e:#?}"
        ),
        other => panic!("expected Union(_, Inter(_, _)), got {other:#?}"),
    }
}

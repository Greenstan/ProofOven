use proofoven_syntax::{BinOp, Expr, Pattern, PlaceStep, Spanned, Stmt, UnaryOp};

const MAX_SIMPLIFY_DEPTH: usize = 64;

/// Returns `true` iff `expr` is syntactically pure and non-trapping (contains no
/// function calls, random sampling, lambdas, comprehensions, array indexing/slicing,
/// or division/modulo that could panic/trap or have side effects).
fn is_pure_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_)
        | Expr::Ident(_) => true,
        Expr::Unary { expr, .. } | Expr::Card(expr) => is_pure_expr(&expr.node),
        Expr::Binary { op, lhs, rhs } => {
            if matches!(op, BinOp::Div | BinOp::Mod) {
                return false;
            }
            is_pure_expr(&lhs.node) && is_pure_expr(&rhs.node)
        }
        Expr::Range {
            start: lhs,
            end: rhs,
            ..
        } => is_pure_expr(&lhs.node) && is_pure_expr(&rhs.node),
        Expr::Field { base, .. } => is_pure_expr(&base.node),
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            xs.iter().all(|x| is_pure_expr(&x.node))
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            is_pure_expr(&cond.node)
                && is_pure_expr(&then_expr.node)
                && is_pure_expr(&else_expr.node)
        }
        Expr::Index { .. }
        | Expr::Slice { .. }
        | Expr::Call { .. }
        | Expr::InlineSample(_)
        | Expr::Lambda { .. }
        | Expr::ListComp { .. }
        | Expr::SetComp { .. }
        | Expr::Map(_)
        | Expr::Prob(_)
        | Expr::Realizes { .. }
        | Expr::Indiff { .. } => false,
    }
}

/// Structural equality on pure AST expressions, ignoring source `Span`s.
fn expr_structurally_eq(a: &Expr, b: &Expr) -> bool {
    match (a, b) {
        (Expr::Int(x), Expr::Int(y)) => x == y,
        (Expr::Bool(x), Expr::Bool(y)) => x == y,
        (Expr::Str(x), Expr::Str(y)) => x == y,
        (Expr::HexBytes(x), Expr::HexBytes(y)) => x == y,
        (Expr::Ident(x), Expr::Ident(y)) => x == y,
        (
            Expr::Unary { op: op1, expr: e1 },
            Expr::Unary { op: op2, expr: e2 },
        ) => op1 == op2 && expr_structurally_eq(&e1.node, &e2.node),
        (
            Expr::Binary {
                op: op1,
                lhs: l1,
                rhs: r1,
            },
            Expr::Binary {
                op: op2,
                lhs: l2,
                rhs: r2,
            },
        ) => {
            op1 == op2
                && expr_structurally_eq(&l1.node, &l2.node)
                && expr_structurally_eq(&r1.node, &r2.node)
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
        ) => f1 == f2 && expr_structurally_eq(&b1.node, &b2.node),
        (
            Expr::Index {
                base: b1,
                index: i1,
            },
            Expr::Index {
                base: b2,
                index: i2,
            },
        ) => expr_structurally_eq(&b1.node, &b2.node) && expr_structurally_eq(&i1.node, &i2.node),
        (Expr::Card(x), Expr::Card(y)) => expr_structurally_eq(&x.node, &y.node),
        (Expr::Tuple(xs), Expr::Tuple(ys)) | (Expr::List(xs), Expr::List(ys)) => {
            xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(ys.iter())
                    .all(|(x, y)| expr_structurally_eq(&x.node, &y.node))
        }
        _ => false,
    }
}

/// Pure, bounded algebraic pre-codegen expression simplifier (`depth <= 64`).
///
/// Performs checked constant folding on integer/boolean literals and applies
/// verified algebraic identities only on pure (call-free, sample-free) operands.
pub(super) fn simplify_expr(expr: &Spanned<Expr>, depth: usize) -> Spanned<Expr> {
    if depth > MAX_SIMPLIFY_DEPTH {
        return expr.clone();
    }
    let span = expr.span;
    let next = depth + 1;
    match &expr.node {
        Expr::Unary { op, expr: inner } => {
            let s_inner = simplify_expr(inner, next);
            match (op, &s_inner.node) {
                (UnaryOp::Not, Expr::Bool(b)) => return Spanned::new(Expr::Bool(!*b), span),
                (UnaryOp::Not, Expr::Unary { op: UnaryOp::Not, expr: x })
                    if is_pure_expr(&x.node) =>
                {
                    return Spanned::new(x.node.clone(), span);
                }
                (UnaryOp::Neg, Expr::Int(n)) => {
                    if let Some(v) = i64::try_from(*n).ok().and_then(i64::checked_neg) {
                        return Spanned::new(Expr::Int(i128::from(v)), span);
                    }
                }
                (UnaryOp::BitNot, Expr::Int(n)) => {
                    if let Ok(v) = i64::try_from(*n) {
                        return Spanned::new(Expr::Int(i128::from(!v)), span);
                    }
                }
                _ => {}
            }
            Spanned::new(
                Expr::Unary {
                    op: *op,
                    expr: Box::new(s_inner),
                },
                span,
            )
        }
        Expr::Binary { op, lhs, rhs } => {
            let sl = simplify_expr(lhs, next);
            let sr = simplify_expr(rhs, next);

            // Constant folding on integer literals (checked i64 arithmetic so overflow never panics).
            if let (Expr::Int(a_raw), Expr::Int(b_raw)) = (&sl.node, &sr.node) {
                if let (Ok(a), Ok(b)) = (i64::try_from(*a_raw), i64::try_from(*b_raw)) {
                    let folded: Option<Expr> = match op {
                        BinOp::Add => a.checked_add(b).map(|v| Expr::Int(i128::from(v))),
                        BinOp::Sub => a.checked_sub(b).map(|v| Expr::Int(i128::from(v))),
                        BinOp::Mul => a.checked_mul(b).map(|v| Expr::Int(i128::from(v))),
                        BinOp::Xor => Some(Expr::Int(i128::from(a ^ b))),
                        BinOp::BitAnd => Some(Expr::Int(i128::from(a & b))),
                        BinOp::BitOr => Some(Expr::Int(i128::from(a | b))),
                        BinOp::Shl => {
                            if (0..64).contains(&b) {
                                a.checked_shl(b as u32).map(|v| Expr::Int(i128::from(v)))
                            } else {
                                None
                            }
                        }
                        BinOp::Shr => {
                            if (0..64).contains(&b) {
                                a.checked_shr(b as u32).map(|v| Expr::Int(i128::from(v)))
                            } else {
                                None
                            }
                        }
                        BinOp::Eq => Some(Expr::Bool(a == b)),
                        BinOp::Ne => Some(Expr::Bool(a != b)),
                        _ => None,
                    };
                    if let Some(node) = folded {
                        return Spanned::new(node, span);
                    }
                }
            }

            // Constant folding on boolean literals.
            if let (Expr::Bool(a), Expr::Bool(b)) = (&sl.node, &sr.node) {
                let folded: Option<Expr> = match op {
                    BinOp::Eq => Some(Expr::Bool(a == b)),
                    BinOp::Ne => Some(Expr::Bool(a != b)),
                    BinOp::And => Some(Expr::Bool(*a && *b)),
                    BinOp::Or => Some(Expr::Bool(*a || *b)),
                    _ => None,
                };
                if let Some(node) = folded {
                    return Spanned::new(node, span);
                }
            }

            // Verified algebraic identities (ONLY on pure, call-free / sample-free expressions).
            if is_pure_expr(&sl.node) && is_pure_expr(&sr.node) {
                match op {
                    BinOp::Xor => {
                        if matches!(sr.node, Expr::Int(0)) {
                            return Spanned::new(sl.node, span);
                        }
                        if matches!(sl.node, Expr::Int(0)) {
                            return Spanned::new(sr.node, span);
                        }
                        if expr_structurally_eq(&sl.node, &sr.node) {
                            return Spanned::new(Expr::Int(0), span);
                        }
                    }
                    BinOp::Add => {
                        if matches!(sr.node, Expr::Int(0)) {
                            return Spanned::new(sl.node, span);
                        }
                        if matches!(sl.node, Expr::Int(0)) {
                            return Spanned::new(sr.node, span);
                        }
                    }
                    BinOp::Sub => {
                        if matches!(sr.node, Expr::Int(0)) {
                            return Spanned::new(sl.node, span);
                        }
                        if expr_structurally_eq(&sl.node, &sr.node) {
                            return Spanned::new(Expr::Int(0), span);
                        }
                    }
                    BinOp::Mul => {
                        if matches!(sr.node, Expr::Int(1)) {
                            return Spanned::new(sl.node, span);
                        }
                        if matches!(sl.node, Expr::Int(1)) {
                            return Spanned::new(sr.node, span);
                        }
                        if matches!(sr.node, Expr::Int(0)) || matches!(sl.node, Expr::Int(0)) {
                            return Spanned::new(Expr::Int(0), span);
                        }
                    }
                    BinOp::BitAnd => {
                        if matches!(sr.node, Expr::Int(0)) || matches!(sl.node, Expr::Int(0)) {
                            return Spanned::new(Expr::Int(0), span);
                        }
                        if let Expr::Binary {
                            op: BinOp::BitAnd,
                            rhs: m1,
                            ..
                        } = &sl.node
                        {
                            if expr_structurally_eq(&m1.node, &sr.node) {
                                return Spanned::new(sl.node, span);
                            }
                        }
                    }
                    BinOp::BitOr => {
                        if matches!(sr.node, Expr::Int(0)) {
                            return Spanned::new(sl.node, span);
                        }
                        if matches!(sl.node, Expr::Int(0)) {
                            return Spanned::new(sr.node, span);
                        }
                        if let Expr::Binary {
                            op: BinOp::BitOr,
                            rhs: m1,
                            ..
                        } = &sl.node
                        {
                            if expr_structurally_eq(&m1.node, &sr.node) {
                                return Spanned::new(sl.node, span);
                            }
                        }
                    }
                    BinOp::Shl | BinOp::Shr => {
                        if matches!(sr.node, Expr::Int(0)) {
                            return Spanned::new(sl.node, span);
                        }
                    }
                    _ => {}
                }
            }

            Spanned::new(
                Expr::Binary {
                    op: *op,
                    lhs: Box::new(sl),
                    rhs: Box::new(sr),
                },
                span,
            )
        }
        Expr::Call {
            callee,
            using,
            args,
        } => Spanned::new(
            Expr::Call {
                callee: Box::new(simplify_expr(callee, next)),
                using: using
                    .iter()
                    .map(|(k, v)| (k.clone(), simplify_expr(v, next)))
                    .collect(),
                args: args
                    .iter()
                    .map(|a| proofoven_syntax::CallArg {
                        name: a.name.clone(),
                        value: simplify_expr(&a.value, next),
                    })
                    .collect(),
            },
            span,
        ),
        Expr::Field { base, field } => Spanned::new(
            Expr::Field {
                base: Box::new(simplify_expr(base, next)),
                field: field.clone(),
            },
            span,
        ),
        Expr::Index { base, index } => Spanned::new(
            Expr::Index {
                base: Box::new(simplify_expr(base, next)),
                index: Box::new(simplify_expr(index, next)),
            },
            span,
        ),
        Expr::Slice {
            base,
            start,
            end,
            inclusive,
        } => Spanned::new(
            Expr::Slice {
                base: Box::new(simplify_expr(base, next)),
                start: start.as_ref().map(|s| Box::new(simplify_expr(s, next))),
                end: end.as_ref().map(|e| Box::new(simplify_expr(e, next))),
                inclusive: *inclusive,
            },
            span,
        ),
        Expr::Range {
            start,
            end,
            inclusive,
        } => Spanned::new(
            Expr::Range {
                start: Box::new(simplify_expr(start, next)),
                end: Box::new(simplify_expr(end, next)),
                inclusive: *inclusive,
            },
            span,
        ),
        Expr::Tuple(items) => Spanned::new(
            Expr::Tuple(items.iter().map(|i| simplify_expr(i, next)).collect()),
            span,
        ),
        Expr::List(items) => Spanned::new(
            Expr::List(items.iter().map(|i| simplify_expr(i, next)).collect()),
            span,
        ),
        Expr::ListComp {
            elem,
            var,
            iter,
            filter,
        } => Spanned::new(
            Expr::ListComp {
                elem: Box::new(simplify_expr(elem, next)),
                var: var.clone(),
                iter: Box::new(simplify_expr(iter, next)),
                filter: filter.as_ref().map(|f| Box::new(simplify_expr(f, next))),
            },
            span,
        ),
        Expr::Card(inner) => Spanned::new(Expr::Card(Box::new(simplify_expr(inner, next))), span),
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => Spanned::new(
            Expr::IfExpr {
                cond: Box::new(simplify_expr(cond, next)),
                then_expr: Box::new(simplify_expr(then_expr, next)),
                else_expr: Box::new(simplify_expr(else_expr, next)),
            },
            span,
        ),
        _ => expr.clone(),
    }
}

fn simplify_pattern(pattern: &Pattern) -> Pattern {
    match pattern {
        Pattern::Index { base, index } => Pattern::Index {
            base: base.clone(),
            index: Box::new(simplify_expr(index, 0)),
        },
        Pattern::Place { root, steps } => Pattern::Place {
            root: root.clone(),
            steps: steps
                .iter()
                .map(|step| match step {
                    PlaceStep::Index(index) => PlaceStep::Index(Box::new(simplify_expr(index, 0))),
                    PlaceStep::Field(field) => PlaceStep::Field(field.clone()),
                })
                .collect(),
        },
        Pattern::Tuple(pats) => Pattern::Tuple(pats.iter().map(simplify_pattern).collect()),
        other => other.clone(),
    }
}

pub(super) fn simplify_stmt(stmt: &Spanned<Stmt>) -> Spanned<Stmt> {
    let span = stmt.span;
    let node = match &stmt.node {
        Stmt::Assign { pattern, ty, value } => Stmt::Assign {
            pattern: simplify_pattern(pattern),
            ty: ty.clone(),
            value: simplify_expr(value, 0),
        },
        Stmt::For { var, iter, body } => Stmt::For {
            var: simplify_pattern(var),
            iter: simplify_expr(iter, 0),
            body: simplify_stmts(body),
        },
        Stmt::While {
            cond,
            expected_iters,
            body,
        } => Stmt::While {
            cond: simplify_expr(cond, 0),
            expected_iters: expected_iters.as_ref().map(|e| simplify_expr(e, 0)),
            body: simplify_stmts(body),
        },
        Stmt::Loop { body } => Stmt::Loop {
            body: simplify_stmts(body),
        },
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => Stmt::If {
            cond: simplify_expr(cond, 0),
            then_branch: simplify_stmts(then_branch),
            else_branch: else_branch.as_ref().map(|b| simplify_stmts(b)),
        },
        Stmt::Return(expr_opt) => Stmt::Return(expr_opt.as_ref().map(|e| simplify_expr(e, 0))),
        Stmt::Assert { cond, msg } => Stmt::Assert {
            cond: simplify_expr(cond, 0),
            msg: msg.clone(),
        },
        Stmt::Print(args) => Stmt::Print(args.iter().map(|a| simplify_expr(a, 0)).collect()),
        Stmt::Expr(expr) => Stmt::Expr(simplify_expr(expr, 0)),
        other => other.clone(),
    };
    Spanned::new(node, span)
}

pub(super) fn simplify_stmts(stmts: &[Spanned<Stmt>]) -> Vec<Spanned<Stmt>> {
    stmts.iter().map(simplify_stmt).collect()
}

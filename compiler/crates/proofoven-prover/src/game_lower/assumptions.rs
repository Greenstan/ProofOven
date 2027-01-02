use proofoven_syntax::{BinOp, CallArg, Expr, LambdaBody, Pattern, Span, Spanned, Stmt, TopDecl};
use std::collections::BTreeSet;

// ============================================================================
// 5b. Verifiable `reduction` Blocks & Two-Endpoint Game Equivalence
// ============================================================================

pub(super) fn sp_expr(node: Expr) -> Spanned<Expr> {
    Spanned::new(node, Span::default())
}

pub(super) fn sp_stmt(node: Stmt) -> Spanned<Stmt> {
    Spanned::new(node, Span::default())
}

pub(super) fn ident_expr(s: &str) -> Spanned<Expr> {
    sp_expr(Expr::Ident(s.to_string()))
}

fn bin_expr(op: BinOp, lhs: Spanned<Expr>, rhs: Spanned<Expr>) -> Spanned<Expr> {
    sp_expr(Expr::Binary {
        op,
        lhs: Box::new(lhs),
        rhs: Box::new(rhs),
    })
}

pub(super) fn call_expr(callee: &str, args: Vec<Spanned<Expr>>) -> Spanned<Expr> {
    sp_expr(Expr::Call {
        callee: Box::new(ident_expr(callee)),
        using: Vec::new(),
        args: args
            .into_iter()
            .map(|value| CallArg { name: None, value })
            .collect(),
    })
}

/// Built-in canonical `(Real, Ideal)` game pairs for standard cryptographic assumptions
/// (`DDH`, `PRF`, `DLOG`). User-defined `assumption <Name>: game Real: ... game Ideal: ...`
/// declarations override these built-ins.
pub fn builtin_assumption_games(
    assump_base: &str,
) -> Option<(Vec<Spanned<Stmt>>, Vec<Spanned<Stmt>>)> {
    builtin_assumption_game_variants(assump_base)
        .into_iter()
        .next()
}

pub(super) fn builtin_assumption_game_variants(
    assump_base: &str,
) -> Vec<(Vec<Spanned<Stmt>>, Vec<Spanned<Stmt>>)> {
    let base = assump_base
        .split('(')
        .next()
        .unwrap_or(assump_base)
        .trim()
        .to_ascii_uppercase();
    match base.as_str() {
        "DDH" => {
            // Variant 1: Multiplicative group notation: (g^a, g^b, g^(a * b)) vs (g^a, g^b, g^c)
            let real_mul = vec![
                sp_stmt(Stmt::Sample {
                    pattern: Pattern::Ident("a".to_string()),
                    ty: None,
                    dist: ident_expr("Z_q"),
                }),
                sp_stmt(Stmt::Sample {
                    pattern: Pattern::Ident("b".to_string()),
                    ty: None,
                    dist: ident_expr("Z_q"),
                }),
                sp_stmt(Stmt::Return(Some(sp_expr(Expr::Tuple(vec![
                    bin_expr(BinOp::Pow, ident_expr("g"), ident_expr("a")),
                    bin_expr(BinOp::Pow, ident_expr("g"), ident_expr("b")),
                    bin_expr(
                        BinOp::Pow,
                        ident_expr("g"),
                        bin_expr(BinOp::Mul, ident_expr("a"), ident_expr("b")),
                    ),
                ]))))),
            ];
            let ideal_mul = vec![
                sp_stmt(Stmt::Sample {
                    pattern: Pattern::Ident("a".to_string()),
                    ty: None,
                    dist: ident_expr("Z_q"),
                }),
                sp_stmt(Stmt::Sample {
                    pattern: Pattern::Ident("b".to_string()),
                    ty: None,
                    dist: ident_expr("Z_q"),
                }),
                sp_stmt(Stmt::Sample {
                    pattern: Pattern::Ident("c".to_string()),
                    ty: None,
                    dist: ident_expr("Z_q"),
                }),
                sp_stmt(Stmt::Return(Some(sp_expr(Expr::Tuple(vec![
                    bin_expr(BinOp::Pow, ident_expr("g"), ident_expr("a")),
                    bin_expr(BinOp::Pow, ident_expr("g"), ident_expr("b")),
                    bin_expr(BinOp::Pow, ident_expr("g"), ident_expr("c")),
                ]))))),
            ];
            // Variant 2: Additive group notation: (a * G, b * G, (a * b) * G) vs (a * G, b * G, c * G)
            let real_add = vec![
                sp_stmt(Stmt::Sample {
                    pattern: Pattern::Ident("a".to_string()),
                    ty: None,
                    dist: ident_expr("Z_q"),
                }),
                sp_stmt(Stmt::Sample {
                    pattern: Pattern::Ident("b".to_string()),
                    ty: None,
                    dist: ident_expr("Z_q"),
                }),
                sp_stmt(Stmt::Return(Some(sp_expr(Expr::Tuple(vec![
                    bin_expr(BinOp::Mul, ident_expr("a"), ident_expr("G")),
                    bin_expr(BinOp::Mul, ident_expr("b"), ident_expr("G")),
                    bin_expr(
                        BinOp::Mul,
                        bin_expr(BinOp::Mul, ident_expr("a"), ident_expr("b")),
                        ident_expr("G"),
                    ),
                ]))))),
            ];
            let ideal_add = vec![
                sp_stmt(Stmt::Sample {
                    pattern: Pattern::Ident("a".to_string()),
                    ty: None,
                    dist: ident_expr("Z_q"),
                }),
                sp_stmt(Stmt::Sample {
                    pattern: Pattern::Ident("b".to_string()),
                    ty: None,
                    dist: ident_expr("Z_q"),
                }),
                sp_stmt(Stmt::Sample {
                    pattern: Pattern::Ident("c".to_string()),
                    ty: None,
                    dist: ident_expr("Z_q"),
                }),
                sp_stmt(Stmt::Return(Some(sp_expr(Expr::Tuple(vec![
                    bin_expr(BinOp::Mul, ident_expr("a"), ident_expr("G")),
                    bin_expr(BinOp::Mul, ident_expr("b"), ident_expr("G")),
                    bin_expr(BinOp::Mul, ident_expr("c"), ident_expr("G")),
                ]))))),
            ];
            vec![(real_mul, ideal_mul), (real_add, ideal_add)]
        }
        "PRF" => {
            let bits_lambda = call_expr("Bits", vec![ident_expr("lambda")]);
            let real = vec![
                sp_stmt(Stmt::Sample {
                    pattern: Pattern::Ident("k".to_string()),
                    ty: None,
                    dist: bits_lambda.clone(),
                }),
                sp_stmt(Stmt::Assign {
                    pattern: Pattern::Ident("y".to_string()),
                    ty: None,
                    value: call_expr("F", vec![ident_expr("k"), ident_expr("x")]),
                }),
                sp_stmt(Stmt::Return(Some(ident_expr("y")))),
            ];
            let ideal = vec![
                sp_stmt(Stmt::Sample {
                    pattern: Pattern::Ident("y".to_string()),
                    ty: None,
                    dist: bits_lambda,
                }),
                sp_stmt(Stmt::Return(Some(ident_expr("y")))),
            ];
            vec![(real, ideal)]
        }
        "DLOG" => {
            let real_mul = vec![
                sp_stmt(Stmt::Sample {
                    pattern: Pattern::Ident("x".to_string()),
                    ty: None,
                    dist: ident_expr("Z_q"),
                }),
                sp_stmt(Stmt::Return(Some(bin_expr(
                    BinOp::Pow,
                    ident_expr("g"),
                    ident_expr("x"),
                )))),
            ];
            let ideal_mul = vec![
                sp_stmt(Stmt::Sample {
                    pattern: Pattern::Ident("y".to_string()),
                    ty: None,
                    dist: ident_expr("G"),
                }),
                sp_stmt(Stmt::Return(Some(ident_expr("y")))),
            ];
            let real_add = vec![
                sp_stmt(Stmt::Sample {
                    pattern: Pattern::Ident("x".to_string()),
                    ty: None,
                    dist: ident_expr("Z_q"),
                }),
                sp_stmt(Stmt::Return(Some(bin_expr(
                    BinOp::Mul,
                    ident_expr("x"),
                    ident_expr("G"),
                )))),
            ];
            vec![(real_mul, ideal_mul.clone()), (real_add, ideal_mul)]
        }
        _ => Vec::new(),
    }
}

/// Extract user-defined `(Real, Ideal)` game bodies from `TopDecl::Assumption { games, .. }`.
pub fn extract_assumption_games(
    games: &[Spanned<TopDecl>],
) -> Option<(Vec<Spanned<Stmt>>, Vec<Spanned<Stmt>>)> {
    let mut real_body: Option<Vec<Spanned<Stmt>>> = None;
    let mut ideal_body: Option<Vec<Spanned<Stmt>>> = None;
    let mut ordered: Vec<Vec<Spanned<Stmt>>> = Vec::new();
    for g in games {
        if let TopDecl::Game { name, body, .. } = &g.node {
            let low = name.to_ascii_lowercase();
            if low == "real" || low.starts_with("real_") || low == "left" || low == "g0" {
                real_body = Some(body.clone());
            } else if low == "ideal" || low.starts_with("ideal_") || low == "right" || low == "g1" {
                ideal_body = Some(body.clone());
            }
            ordered.push(body.clone());
        }
    }
    match (real_body, ideal_body) {
        (Some(r), Some(i)) => Some((r, i)),
        _ if ordered.len() >= 2 => Some((ordered[0].clone(), ordered[1].clone())),
        _ => None,
    }
}

/// Collect all variable identifiers appearing in a statement slice (bound or free)
/// to guarantee collision-free fresh `__ch_` names during assumption inlining.
/// Exhaustive over `Stmt` (`DS:EXT-GW5-196`).
pub(super) fn collect_syntax_stmts_all_idents(stmts: &[Spanned<Stmt>], out: &mut BTreeSet<String>) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, value, .. } => {
                collect_syntax_pattern_idents(pattern, out);
                collect_syntax_expr_idents(&value.node, out);
            }
            Stmt::Sample { pattern, dist, .. } => {
                collect_syntax_pattern_idents(pattern, out);
                collect_syntax_expr_idents(&dist.node, out);
            }
            Stmt::Recv {
                pattern, source, ..
            } => {
                collect_syntax_pattern_idents(pattern, out);
                collect_syntax_expr_idents(&source.node, out);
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
            | Stmt::StepRound { round: e } => collect_syntax_expr_idents(&e.node, out),
            Stmt::Return(None) | Stmt::Abort(_) | Stmt::Break(None) | Stmt::Continue => {}
            Stmt::Print(es) | Stmt::Log(es) => {
                for e in es {
                    collect_syntax_expr_idents(&e.node, out);
                }
            }
            Stmt::Leak(args) | Stmt::Plot { args } => {
                for a in args {
                    collect_syntax_expr_idents(&a.value.node, out);
                }
            }
            Stmt::Time { expr, iters, .. } => {
                collect_syntax_expr_idents(&expr.node, out);
                if let Some(i) = iters {
                    collect_syntax_expr_idents(&i.node, out);
                }
            }
            Stmt::BigO { target, vary } => {
                collect_syntax_expr_idents(&target.node, out);
                for (name, e) in vary {
                    out.insert(name.clone());
                    collect_syntax_expr_idents(&e.node, out);
                }
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                collect_syntax_expr_idents(&cond.node, out);
                collect_syntax_stmts_all_idents(then_branch, out);
                if let Some(eb) = else_branch {
                    collect_syntax_stmts_all_idents(eb, out);
                }
            }
            Stmt::For { var, iter, body } => {
                collect_syntax_pattern_idents(var, out);
                collect_syntax_expr_idents(&iter.node, out);
                collect_syntax_stmts_all_idents(body, out);
            }
            Stmt::While {
                cond,
                expected_iters,
                body,
            } => {
                collect_syntax_expr_idents(&cond.node, out);
                if let Some(ei) = expected_iters {
                    collect_syntax_expr_idents(&ei.node, out);
                }
                collect_syntax_stmts_all_idents(body, out);
            }
            Stmt::Loop { body } => collect_syntax_stmts_all_idents(body, out),
            Stmt::Match { scrutinee, arms } => {
                collect_syntax_expr_idents(&scrutinee.node, out);
                for (pat, ab) in arms {
                    collect_syntax_pattern_idents(pat, out);
                    collect_syntax_stmts_all_idents(ab, out);
                }
            }
        }
    }
}

pub(super) fn collect_syntax_pattern_idents(pat: &Pattern, out: &mut BTreeSet<String>) {
    match pat {
        Pattern::Ident(s) => {
            out.insert(s.clone());
        }
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            for p in ps {
                collect_syntax_pattern_idents(p, out);
            }
        }
        Pattern::Index { base, index } => {
            out.insert(base.clone());
            collect_syntax_expr_idents(&index.node, out);
        }
        Pattern::Field { base, .. } => {
            out.insert(base.clone());
        }
        Pattern::Place { root, steps } => {
            out.insert(root.clone());
            for step in steps {
                if let proofoven_syntax::PlaceStep::Index(i) = step {
                    collect_syntax_expr_idents(&i.node, out);
                }
            }
        }
        Pattern::Literal(e) => collect_syntax_expr_idents(&e.node, out),
        Pattern::Wildcard => {}
    }
}

/// Exhaustive over `Expr` (`DS:EXT-GW5-196`).
pub(super) fn collect_syntax_expr_idents(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(s) => {
            out.insert(s.clone());
        }
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_) => {}
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => {
            collect_syntax_expr_idents(&expr.node, out);
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_syntax_expr_idents(&lhs.node, out);
            collect_syntax_expr_idents(&rhs.node, out);
        }
        Expr::Call {
            callee,
            using,
            args,
        } => {
            collect_syntax_expr_idents(&callee.node, out);
            for (k, v) in using {
                out.insert(k.clone());
                collect_syntax_expr_idents(&v.node, out);
            }
            for a in args {
                collect_syntax_expr_idents(&a.value.node, out);
            }
        }
        Expr::Field { base, .. } => collect_syntax_expr_idents(&base.node, out),
        Expr::Index { base, index } => {
            collect_syntax_expr_idents(&base.node, out);
            collect_syntax_expr_idents(&index.node, out);
        }
        Expr::Slice { base, start, end, .. } => {
            collect_syntax_expr_idents(&base.node, out);
            if let Some(s) = start {
                collect_syntax_expr_idents(&s.node, out);
            }
            if let Some(e) = end {
                collect_syntax_expr_idents(&e.node, out);
            }
        }
        Expr::Range { start, end, .. } => {
            collect_syntax_expr_idents(&start.node, out);
            collect_syntax_expr_idents(&end.node, out);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_syntax_expr_idents(&x.node, out);
            }
        }
        Expr::Map(entries) => {
            for (k, v) in entries {
                collect_syntax_expr_idents(&k.node, out);
                collect_syntax_expr_idents(&v.node, out);
            }
        }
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
            collect_syntax_pattern_idents(var, out);
            collect_syntax_expr_idents(&elem.node, out);
            collect_syntax_expr_idents(&iter.node, out);
            if let Some(f) = filter {
                collect_syntax_expr_idents(&f.node, out);
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_syntax_expr_idents(&cond.node, out);
            collect_syntax_expr_idents(&then_expr.node, out);
            collect_syntax_expr_idents(&else_expr.node, out);
        }
        Expr::Lambda { params, body } => {
            for p in params {
                out.insert(p.name.clone());
            }
            match body {
                LambdaBody::Expr(e) => collect_syntax_expr_idents(&e.node, out),
                LambdaBody::Block(bs) => collect_syntax_stmts_all_idents(bs, out),
            }
        }
        Expr::Realizes { proto, func } => {
            collect_syntax_expr_idents(&proto.node, out);
            collect_syntax_expr_idents(&func.node, out);
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            collect_syntax_expr_idents(&construction.node, out);
            collect_syntax_expr_idents(&ideal.node, out);
            if let Some(sim) = simulator {
                collect_syntax_expr_idents(&sim.node, out);
            }
        }
    }
}


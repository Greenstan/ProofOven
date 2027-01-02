use std::collections::BTreeSet;

use proofoven_syntax::*;

/// Flatten all `TopDecl`s recursively inside `Module`s.
pub(crate) fn collect_all_top_decls(decls: &[Spanned<TopDecl>]) -> Vec<&Spanned<TopDecl>> {
    let mut out = Vec::new();
    for d in decls {
        out.push(d);
        match &d.node {
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. } => {
                out.extend(collect_all_top_decls(body));
            }
            TopDecl::Impl { .. } => {
                // D1: do not descend into `impl` bodies so their methods are never lowered
                // into Big-O targets or global declarations.
            }
            TopDecl::Assumption { games, .. } => {
                out.extend(collect_all_top_decls(games));
            }
            TopDecl::Reduction { methods, .. } => {
                out.extend(collect_all_top_decls(methods));
            }
            _ => {}
        }
    }
    out
}

/// Collect identifiers referenced inside an expression.
pub(crate) fn collect_expr_idents(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(s) => {
            out.insert(s.clone());
        }
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => collect_expr_idents(&expr.node, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_expr_idents(&lhs.node, out);
            collect_expr_idents(&rhs.node, out);
        }
        Expr::Call { callee, using, args } => {
            collect_expr_idents(&callee.node, out);
            for (_, e) in using {
                collect_expr_idents(&e.node, out);
            }
            for a in args {
                collect_expr_idents(&a.value.node, out);
            }
        }
        Expr::Field { base, .. } => collect_expr_idents(&base.node, out),
        Expr::Index { base, index } => {
            collect_expr_idents(&base.node, out);
            collect_expr_idents(&index.node, out);
        }
        Expr::Slice { base, start, end, .. } => {
            collect_expr_idents(&base.node, out);
            if let Some(s) = start {
                collect_expr_idents(&s.node, out);
            }
            if let Some(e) = end {
                collect_expr_idents(&e.node, out);
            }
        }
        Expr::Range { start, end, .. } => {
            collect_expr_idents(&start.node, out);
            collect_expr_idents(&end.node, out);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_expr_idents(&x.node, out);
            }
        }
        Expr::Map(pairs) => {
            for (k, v) in pairs {
                collect_expr_idents(&k.node, out);
                collect_expr_idents(&v.node, out);
            }
        }
        Expr::ListComp { elem, iter, filter, .. }
        | Expr::SetComp { elem, iter, filter, .. } => {
            collect_expr_idents(&elem.node, out);
            collect_expr_idents(&iter.node, out);
            if let Some(f) = filter {
                collect_expr_idents(&f.node, out);
            }
        }
        Expr::Lambda { body: LambdaBody::Expr(e), .. } => collect_expr_idents(&e.node, out),
        Expr::Lambda { body: LambdaBody::Block(stmts), .. } => {
            collect_stmts_idents(stmts, out);
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            collect_expr_idents(&cond.node, out);
            collect_expr_idents(&then_expr.node, out);
            collect_expr_idents(&else_expr.node, out);
        }
        Expr::Realizes { proto, func } => {
            collect_expr_idents(&proto.node, out);
            collect_expr_idents(&func.node, out);
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            collect_expr_idents(&construction.node, out);
            collect_expr_idents(&ideal.node, out);
            if let Some(sim) = simulator {
                collect_expr_idents(&sim.node, out);
            }
        }
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_) => {}
    }
}

pub(crate) fn collect_stmts_idents(stmts: &[Spanned<Stmt>], out: &mut BTreeSet<String>) {
    for s in stmts {
        collect_stmt_idents(&s.node, out);
    }
}

pub(crate) fn collect_stmt_idents(stmt: &Stmt, out: &mut BTreeSet<String>) {
    match stmt {
        Stmt::Assign { value, .. } => collect_expr_idents(&value.node, out),
        Stmt::Sample { dist, .. } => collect_expr_idents(&dist.node, out),
        Stmt::Recv { source, .. } => collect_expr_idents(&source.node, out),
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => collect_expr_idents(&cond.node, out),
        Stmt::Print(xs) | Stmt::Log(xs) => {
            for x in xs {
                collect_expr_idents(&x.node, out);
            }
        }
        Stmt::Leak(args) | Stmt::Plot { args } => {
            for a in args {
                collect_expr_idents(&a.value.node, out);
            }
        }
        Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => collect_expr_idents(&e.node, out),
        Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => collect_expr_idents(&msg.node, out),
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => collect_expr_idents(&e.node, out),
        Stmt::For { iter, body, .. } => {
            collect_expr_idents(&iter.node, out);
            collect_stmts_idents(body, out);
        }
        Stmt::While { cond, expected_iters, body } => {
            collect_expr_idents(&cond.node, out);
            if let Some(e) = expected_iters {
                collect_expr_idents(&e.node, out);
            }
            collect_stmts_idents(body, out);
        }
        Stmt::Loop { body } => collect_stmts_idents(body, out),
        Stmt::If { cond, then_branch, else_branch } => {
            collect_expr_idents(&cond.node, out);
            collect_stmts_idents(then_branch, out);
            if let Some(eb) = else_branch {
                collect_stmts_idents(eb, out);
            }
        }
        Stmt::Match { scrutinee, arms } => {
            collect_expr_idents(&scrutinee.node, out);
            for (_, body) in arms {
                collect_stmts_idents(body, out);
            }
        }
        Stmt::StepRound { round } => collect_expr_idents(&round.node, out),
        Stmt::Time { expr, iters, .. } => {
            collect_expr_idents(&expr.node, out);
            if let Some(i) = iters {
                collect_expr_idents(&i.node, out);
            }
        }
        Stmt::BigO { target, vary } => {
            collect_expr_idents(&target.node, out);
            for (_, e) in vary {
                collect_expr_idents(&e.node, out);
            }
        }
        Stmt::Return(None) | Stmt::Break(None) | Stmt::Abort(_) | Stmt::Continue => {}
    }
}

pub(crate) fn collect_pattern_idents(pat: &Pattern, out: &mut Vec<String>) {
    match pat {
        Pattern::Ident(s) => out.push(s.clone()),
        Pattern::Tuple(xs) | Pattern::Constructor { args: xs, .. } => {
            for x in xs {
                collect_pattern_idents(x, out);
            }
        }
        Pattern::Field { base, .. }
        | Pattern::Index { base, .. }
        | Pattern::Place { root: base, .. } => out.push(base.clone()),
        Pattern::Wildcard | Pattern::Literal(_) => {}
    }
}

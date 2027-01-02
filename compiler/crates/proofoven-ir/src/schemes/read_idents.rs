use proofoven_syntax::{Expr, LambdaBody, Pattern, PlaceStep, Spanned, Stmt};
use std::collections::BTreeSet;

// ===========================================================================
// 6. Read-Identifier Collector (for `W_SCHEME_UNUSED_PARAM`)
// ===========================================================================

pub(super) fn collect_read_idents_in_stmts(stmts: &[Spanned<Stmt>]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for s in stmts {
        collect_read_idents_in_stmt(&s.node, &mut out);
    }
    out
}

fn collect_read_idents_in_pattern_lhs(pat: &Pattern, out: &mut BTreeSet<String>) {
    match pat {
        Pattern::Ident(_) | Pattern::Wildcard | Pattern::Literal(_) => {}
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            for p in ps {
                collect_read_idents_in_pattern_lhs(p, out);
            }
        }
        Pattern::Index { base, index } => {
            out.insert(base.clone());
            collect_read_idents_in_expr(&index.node, out);
        }
        Pattern::Field { base, .. } => {
            out.insert(base.clone());
        }
        Pattern::Place { root, steps } => {
            out.insert(root.clone());
            for step in steps {
                if let PlaceStep::Index(index) = step {
                    collect_read_idents_in_expr(&index.node, out);
                }
            }
        }
    }
}

fn collect_read_idents_in_stmt(stmt: &Stmt, out: &mut BTreeSet<String>) {
    match stmt {
        Stmt::Assign { pattern, value, .. } => {
            collect_read_idents_in_pattern_lhs(pattern, out);
            collect_read_idents_in_expr(&value.node, out);
        }
        Stmt::Sample { pattern, dist, .. } => {
            collect_read_idents_in_pattern_lhs(pattern, out);
            collect_read_idents_in_expr(&dist.node, out);
        }
        Stmt::Recv {
            pattern, source, ..
        } => {
            collect_read_idents_in_pattern_lhs(pattern, out);
            collect_read_idents_in_expr(&source.node, out);
        }
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            collect_read_idents_in_expr(&cond.node, out);
        }
        Stmt::Print(xs) | Stmt::Log(xs) => {
            for e in xs {
                collect_read_idents_in_expr(&e.node, out);
            }
        }
        Stmt::Output(e)
        | Stmt::Deliver { msg: e, .. }
        | Stmt::Send { msg: e, .. }
        | Stmt::Yield(e)
        | Stmt::StepRound { round: e }
        | Stmt::Expr(e) => collect_read_idents_in_expr(&e.node, out),
        Stmt::Leak(args) | Stmt::Plot { args } => {
            for a in args {
                collect_read_idents_in_expr(&a.value.node, out);
            }
        }
        Stmt::Return(opt) | Stmt::Break(opt) => {
            if let Some(e) = opt {
                collect_read_idents_in_expr(&e.node, out);
            }
        }
        Stmt::Abort(_) | Stmt::Continue => {}
        Stmt::For { iter, body, .. } => {
            collect_read_idents_in_expr(&iter.node, out);
            for s in body {
                collect_read_idents_in_stmt(&s.node, out);
            }
        }
        Stmt::While {
            cond,
            expected_iters,
            body,
        } => {
            collect_read_idents_in_expr(&cond.node, out);
            if let Some(e) = expected_iters {
                collect_read_idents_in_expr(&e.node, out);
            }
            for s in body {
                collect_read_idents_in_stmt(&s.node, out);
            }
        }
        Stmt::Loop { body } => {
            for s in body {
                collect_read_idents_in_stmt(&s.node, out);
            }
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_read_idents_in_expr(&cond.node, out);
            for s in then_branch {
                collect_read_idents_in_stmt(&s.node, out);
            }
            if let Some(eb) = else_branch {
                for s in eb {
                    collect_read_idents_in_stmt(&s.node, out);
                }
            }
        }
        Stmt::Match { scrutinee, arms } => {
            collect_read_idents_in_expr(&scrutinee.node, out);
            for (_, body) in arms {
                for s in body {
                    collect_read_idents_in_stmt(&s.node, out);
                }
            }
        }
        Stmt::Time { expr, iters, .. } => {
            collect_read_idents_in_expr(&expr.node, out);
            if let Some(e) = iters {
                collect_read_idents_in_expr(&e.node, out);
            }
        }
        Stmt::BigO { target, vary } => {
            collect_read_idents_in_expr(&target.node, out);
            for (_, e) in vary {
                collect_read_idents_in_expr(&e.node, out);
            }
        }
    }
}

fn collect_read_idents_in_expr(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(s) => {
            out.insert(s.clone());
        }
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => collect_read_idents_in_expr(&expr.node, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_read_idents_in_expr(&lhs.node, out);
            collect_read_idents_in_expr(&rhs.node, out);
        }
        Expr::Call {
            callee,
            using,
            args,
        } => {
            collect_read_idents_in_expr(&callee.node, out);
            for (_, e) in using {
                collect_read_idents_in_expr(&e.node, out);
            }
            for a in args {
                collect_read_idents_in_expr(&a.value.node, out);
            }
        }
        Expr::Field { base, .. } => collect_read_idents_in_expr(&base.node, out),
        Expr::Index { base, index } => {
            collect_read_idents_in_expr(&base.node, out);
            collect_read_idents_in_expr(&index.node, out);
        }
        Expr::Slice { base, start, end, .. } => {
            collect_read_idents_in_expr(&base.node, out);
            if let Some(s) = start {
                collect_read_idents_in_expr(&s.node, out);
            }
            if let Some(e) = end {
                collect_read_idents_in_expr(&e.node, out);
            }
        }
        Expr::Range { start, end, .. } => {
            collect_read_idents_in_expr(&start.node, out);
            collect_read_idents_in_expr(&end.node, out);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for e in xs {
                collect_read_idents_in_expr(&e.node, out);
            }
        }
        Expr::Map(entries) => {
            for (k, v) in entries {
                collect_read_idents_in_expr(&k.node, out);
                collect_read_idents_in_expr(&v.node, out);
            }
        }
        Expr::ListComp {
            elem, iter, filter, ..
        }
        | Expr::SetComp {
            elem, iter, filter, ..
        } => {
            collect_read_idents_in_expr(&elem.node, out);
            collect_read_idents_in_expr(&iter.node, out);
            if let Some(f) = filter {
                collect_read_idents_in_expr(&f.node, out);
            }
        }
        Expr::Lambda { body, .. } => match body {
            LambdaBody::Expr(e) => collect_read_idents_in_expr(&e.node, out),
            LambdaBody::Block(stmts) => {
                for s in stmts {
                    collect_read_idents_in_stmt(&s.node, out);
                }
            }
        },
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_read_idents_in_expr(&cond.node, out);
            collect_read_idents_in_expr(&then_expr.node, out);
            collect_read_idents_in_expr(&else_expr.node, out);
        }
        Expr::Realizes { proto, func } => {
            collect_read_idents_in_expr(&proto.node, out);
            collect_read_idents_in_expr(&func.node, out);
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            collect_read_idents_in_expr(&construction.node, out);
            collect_read_idents_in_expr(&ideal.node, out);
            if let Some(s) = simulator {
                collect_read_idents_in_expr(&s.node, out);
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

use proofoven_syntax::{Expr, LambdaBody, Pattern, Spanned, Stmt, TopDecl};
use std::collections::BTreeSet;

pub(super) fn collect_key_reuse_known_names(items: &[Spanned<TopDecl>], out: &mut BTreeSet<String>) {
    for item in items {
        match &item.node {
            TopDecl::Module {
                name, params, body, ..
            }
            | TopDecl::Scheme {
                name, params, body, ..
            }
            | TopDecl::Algebra {
                name, params, body, ..
            } => {
                out.insert(name.clone());
                for p in params {
                    out.insert(p.name.clone());
                }
                collect_key_reuse_known_names(body, out);
            }
            TopDecl::SecParam { name, .. }
            | TopDecl::Const { name, .. }
            | TopDecl::Struct { name, .. }
            | TopDecl::Enum { name, .. }
            | TopDecl::TypeAlias { name, .. }
            | TopDecl::Protocol { name, .. }
            | TopDecl::Functionality { name, .. }
            | TopDecl::Game { name, .. }
            | TopDecl::Fn { name, .. } => {
                out.insert(name.clone());
            }
            TopDecl::Assumption { name, games, .. } => {
                out.insert(name.clone());
                collect_key_reuse_known_names(games, out);
            }
            _ => {}
        }
    }
}

fn collect_key_reuse_pattern(pat: &Pattern, out: &mut BTreeSet<String>) {
    match pat {
        Pattern::Ident(s) => {
            if s != "_" {
                out.insert(s.clone());
            }
        }
        Pattern::Tuple(xs) | Pattern::Constructor { args: xs, .. } => {
            for x in xs {
                collect_key_reuse_pattern(x, out);
            }
        }
        Pattern::Index { base, .. }
        | Pattern::Field { base, .. }
        | Pattern::Place { root: base, .. } => {
            out.insert(base.clone());
        }
        Pattern::Wildcard | Pattern::Literal(_) => {}
    }
}

fn collect_key_reuse_free_expr(
    expr: &Expr,
    bound: &BTreeSet<String>,
    known: &BTreeSet<String>,
    out: &mut Vec<String>,
) {
    let mut add = |s: &str| {
        if s != "_"
            && s != "true"
            && s != "false"
            && s != "None"
            && s != "Some"
            && !bound.contains(s)
            && !known.contains(s)
            && !out.iter().any(|x| x == s)
        {
            out.push(s.to_string());
        }
    };
    match expr {
        Expr::Ident(s) => add(s),
        Expr::Unary { expr, .. }
        | Expr::Field { base: expr, .. }
        | Expr::Card(expr)
        | Expr::Prob(expr)
        | Expr::InlineSample(expr) => {
            collect_key_reuse_free_expr(&expr.node, bound, known, out);
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_key_reuse_free_expr(&lhs.node, bound, known, out);
            collect_key_reuse_free_expr(&rhs.node, bound, known, out);
        }
        Expr::Call { args, using, .. } => {
            for (_, e) in using {
                collect_key_reuse_free_expr(&e.node, bound, known, out);
            }
            for a in args {
                collect_key_reuse_free_expr(&a.value.node, bound, known, out);
            }
        }
        Expr::Index { base, index } => {
            collect_key_reuse_free_expr(&base.node, bound, known, out);
            collect_key_reuse_free_expr(&index.node, bound, known, out);
        }
        Expr::Slice {
            base, start, end, ..
        } => {
            collect_key_reuse_free_expr(&base.node, bound, known, out);
            if let Some(s) = start {
                collect_key_reuse_free_expr(&s.node, bound, known, out);
            }
            if let Some(e) = end {
                collect_key_reuse_free_expr(&e.node, bound, known, out);
            }
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_key_reuse_free_expr(&x.node, bound, known, out);
            }
        }
        Expr::Map(entries) => {
            for (k, v) in entries {
                collect_key_reuse_free_expr(&k.node, bound, known, out);
                collect_key_reuse_free_expr(&v.node, bound, known, out);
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
            collect_key_reuse_free_expr(&iter.node, bound, known, out);
            let mut inner = bound.clone();
            collect_key_reuse_pattern(var, &mut inner);
            collect_key_reuse_free_expr(&elem.node, &inner, known, out);
            if let Some(f) = filter {
                collect_key_reuse_free_expr(&f.node, &inner, known, out);
            }
        }
        Expr::Lambda { params, body } => {
            let mut inner = bound.clone();
            for p in params {
                inner.insert(p.name.clone());
            }
            match body {
                LambdaBody::Expr(e) => {
                    collect_key_reuse_free_expr(&e.node, &inner, known, out);
                }
                LambdaBody::Block(stmts) => {
                    collect_key_reuse_free_stmts(stmts, &inner, known, out);
                }
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_key_reuse_free_expr(&cond.node, bound, known, out);
            collect_key_reuse_free_expr(&then_expr.node, bound, known, out);
            collect_key_reuse_free_expr(&else_expr.node, bound, known, out);
        }
        Expr::Range { start, end, .. } => {
            collect_key_reuse_free_expr(&start.node, bound, known, out);
            collect_key_reuse_free_expr(&end.node, bound, known, out);
        }
        Expr::Realizes { proto, func } => {
            collect_key_reuse_free_expr(&proto.node, bound, known, out);
            collect_key_reuse_free_expr(&func.node, bound, known, out);
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            collect_key_reuse_free_expr(&construction.node, bound, known, out);
            collect_key_reuse_free_expr(&ideal.node, bound, known, out);
            if let Some(s) = simulator {
                collect_key_reuse_free_expr(&s.node, bound, known, out);
            }
        }
        _ => {}
    }
}

pub(super) fn collect_key_reuse_free_stmts(
    stmts: &[Spanned<Stmt>],
    bound: &BTreeSet<String>,
    known: &BTreeSet<String>,
    out: &mut Vec<String>,
) {
    let mut local = bound.clone();
    for s in stmts {
        match &s.node {
            Stmt::Assign { pattern, value, .. } => {
                collect_key_reuse_free_expr(&value.node, &local, known, out);
                collect_key_reuse_pattern(pattern, &mut local);
            }
            Stmt::Sample { pattern, dist, .. } => {
                collect_key_reuse_free_expr(&dist.node, &local, known, out);
                collect_key_reuse_pattern(pattern, &mut local);
            }
            Stmt::Recv { pattern, source, .. } => {
                collect_key_reuse_free_expr(&source.node, &local, known, out);
                collect_key_reuse_pattern(pattern, &mut local);
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                collect_key_reuse_free_expr(&cond.node, &local, known, out);
            }
            Stmt::Print(xs) | Stmt::Log(xs) => {
                for x in xs {
                    collect_key_reuse_free_expr(&x.node, &local, known, out);
                }
            }
            Stmt::Output(e) | Stmt::Yield(e) => {
                collect_key_reuse_free_expr(&e.node, &local, known, out);
            }
            Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
                collect_key_reuse_free_expr(&msg.node, &local, known, out);
            }
            Stmt::Leak(args) => {
                for a in args {
                    collect_key_reuse_free_expr(&a.value.node, &local, known, out);
                }
            }
            Stmt::Return(Some(e)) => {
                collect_key_reuse_free_expr(&e.node, &local, known, out);
            }
            Stmt::For { var, iter, body } => {
                collect_key_reuse_free_expr(&iter.node, &local, known, out);
                let mut inner = local.clone();
                collect_key_reuse_pattern(var, &mut inner);
                collect_key_reuse_free_stmts(body, &inner, known, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_key_reuse_free_expr(&cond.node, &local, known, out);
                collect_key_reuse_free_stmts(body, &local, known, out);
            }
            Stmt::Loop { body } => {
                collect_key_reuse_free_stmts(body, &local, known, out);
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                collect_key_reuse_free_expr(&cond.node, &local, known, out);
                collect_key_reuse_free_stmts(then_branch, &local, known, out);
                if let Some(eb) = else_branch {
                    collect_key_reuse_free_stmts(eb, &local, known, out);
                }
            }
            Stmt::Match { scrutinee, arms } => {
                collect_key_reuse_free_expr(&scrutinee.node, &local, known, out);
                for (pat, body) in arms {
                    let mut inner = local.clone();
                    collect_key_reuse_pattern(pat, &mut inner);
                    collect_key_reuse_free_stmts(body, &inner, known, out);
                }
            }
            _ => {}
        }
    }
}


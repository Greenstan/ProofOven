use std::collections::BTreeSet;

use proofoven_syntax::{Expr, Stmt, TopDecl};

pub(super) fn flatten_top_decls_ref<'a>(
    items: &'a [proofoven_syntax::Spanned<TopDecl>],
    out: &mut Vec<&'a proofoven_syntax::Spanned<TopDecl>>,
) {
    for item in items {
        out.push(item);
        if let TopDecl::Module { body, .. } = &item.node {
            flatten_top_decls_ref(body, out);
        }
    }
}

pub(super) fn build_assumption_numeric_env(
    decls: &[&proofoven_syntax::Spanned<TopDecl>],
    lambda_override: Option<f64>,
) -> crate::keyspace::NumericEnv {
    let mut env = crate::keyspace::NumericEnv::new();
    for decl in decls {
        match &decl.node {
            TopDecl::Module { params, .. } => {
                for p in params {
                    if let Some(def) = &p.default {
                        if let Some(v) = crate::keyspace::eval_expr_numeric(&def.node, &env) {
                            env.entry(p.name.clone()).or_insert(v);
                        }
                    }
                }
            }
            TopDecl::SecParam { name, default } => {
                if let Some(def) = default {
                    if let Some(v) = crate::keyspace::eval_expr_numeric(&def.node, &env) {
                        env.entry(name.clone()).or_insert(v);
                    }
                }
            }
            TopDecl::Const { name, value, .. } => {
                if let Some(v) = crate::keyspace::eval_expr_numeric(&value.node, &env) {
                    env.insert(name.clone(), v);
                }
            }
            _ => {}
        }
    }
    if let Some(lam) = lambda_override {
        env.insert("lambda".to_string(), lam);
    } else {
        env.entry("lambda".to_string()).or_insert(128.0);
    }
    env
}

fn collect_if_cond_idents_expr(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_cond_vars_expr(&cond.node, out);
            collect_if_cond_idents_expr(&cond.node, out);
            collect_if_cond_idents_expr(&then_expr.node, out);
            collect_if_cond_idents_expr(&else_expr.node, out);
        }
        Expr::Unary { expr, .. } | Expr::InlineSample(expr) | Expr::Card(expr) | Expr::Prob(expr) => {
            collect_if_cond_idents_expr(&expr.node, out);
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_if_cond_idents_expr(&lhs.node, out);
            collect_if_cond_idents_expr(&rhs.node, out);
        }
        Expr::Call { callee, args, using } => {
            collect_if_cond_idents_expr(&callee.node, out);
            for a in args {
                collect_if_cond_idents_expr(&a.value.node, out);
            }
            for (_, e) in using {
                collect_if_cond_idents_expr(&e.node, out);
            }
        }
        Expr::Field { base, .. } => collect_if_cond_idents_expr(&base.node, out),
        Expr::Index { base, index } => {
            collect_if_cond_idents_expr(&base.node, out);
            collect_if_cond_idents_expr(&index.node, out);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_if_cond_idents_expr(&x.node, out);
            }
        }
        _ => {}
    }
}

fn collect_cond_vars_expr(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(id) => {
            out.insert(id.clone());
        }
        Expr::Unary { expr, .. } => collect_cond_vars_expr(&expr.node, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_cond_vars_expr(&lhs.node, out);
            collect_cond_vars_expr(&rhs.node, out);
        }
        _ => {}
    }
}

pub(super) fn collect_if_cond_idents_stmts(
    stmts: &[proofoven_syntax::Spanned<Stmt>],
    out: &mut BTreeSet<String>,
) {
    for s in stmts {
        match &s.node {
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                collect_cond_vars_expr(&cond.node, out);
                collect_if_cond_idents_expr(&cond.node, out);
                collect_if_cond_idents_stmts(then_branch, out);
                if let Some(eb) = else_branch {
                    collect_if_cond_idents_stmts(eb, out);
                }
            }
            Stmt::Assign { value, .. } => collect_if_cond_idents_expr(&value.node, out),
            Stmt::Recv { source, .. } => collect_if_cond_idents_expr(&source.node, out),
            Stmt::Return(Some(e)) | Stmt::Output(e) | Stmt::Yield(e) => {
                collect_if_cond_idents_expr(&e.node, out);
            }
            Stmt::Expr(e) => collect_if_cond_idents_expr(&e.node, out),
            Stmt::For { iter, body, .. } => {
                collect_if_cond_idents_expr(&iter.node, out);
                collect_if_cond_idents_stmts(body, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_if_cond_idents_expr(&cond.node, out);
                collect_if_cond_idents_stmts(body, out);
            }
            Stmt::Loop { body } => collect_if_cond_idents_stmts(body, out),
            Stmt::Match { arms, .. } => {
                for (_, body) in arms {
                    collect_if_cond_idents_stmts(body, out);
                }
            }
            _ => {}
        }
    }
}

pub(super) fn pattern_idents(pat: &proofoven_syntax::Pattern, out: &mut Vec<String>) {
    match pat {
        proofoven_syntax::Pattern::Ident(s) => out.push(s.clone()),
        proofoven_syntax::Pattern::Tuple(ps) => {
            for p in ps {
                pattern_idents(p, out);
            }
        }
        _ => {}
    }
}


fn collect_expr_idents_all(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(n) => {
            out.insert(n.clone());
        }
        Expr::Unary { expr, .. }
        | Expr::Card(expr)
        | Expr::Prob(expr)
        | Expr::InlineSample(expr) => collect_expr_idents_all(&expr.node, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_expr_idents_all(&lhs.node, out);
            collect_expr_idents_all(&rhs.node, out);
        }
        Expr::Call { callee, args, using } => {
            collect_expr_idents_all(&callee.node, out);
            for a in args {
                collect_expr_idents_all(&a.value.node, out);
            }
            for (_, e) in using {
                collect_expr_idents_all(&e.node, out);
            }
        }
        Expr::Field { base, .. } => collect_expr_idents_all(&base.node, out),
        Expr::Index { base, index } => {
            collect_expr_idents_all(&base.node, out);
            collect_expr_idents_all(&index.node, out);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_expr_idents_all(&x.node, out);
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_expr_idents_all(&cond.node, out);
            collect_expr_idents_all(&then_expr.node, out);
            collect_expr_idents_all(&else_expr.node, out);
        }
        _ => {}
    }
}

/// Collect identifiers passed into any computation (call/op/index/field/branch/assignment),
/// excluding variables returned bare (or as bare tuple elements) in `return`/`output`/`yield`.
fn collect_return_computed_idents(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(_) => {}
        Expr::Tuple(xs) | Expr::List(xs) => {
            for x in xs {
                collect_return_computed_idents(&x.node, out);
            }
        }
        other => collect_expr_idents_all(other, out),
    }
}

pub(super) fn collect_computed_idents_stmts(
    stmts: &[proofoven_syntax::Spanned<Stmt>],
    out: &mut BTreeSet<String>,
) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { value, .. } => collect_expr_idents_all(&value.node, out),
            Stmt::Recv { source, .. } => collect_expr_idents_all(&source.node, out),
            Stmt::Return(Some(e)) | Stmt::Output(e) | Stmt::Yield(e) => {
                collect_return_computed_idents(&e.node, out);
            }
            Stmt::Expr(e) => collect_expr_idents_all(&e.node, out),
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                collect_expr_idents_all(&cond.node, out);
                collect_computed_idents_stmts(then_branch, out);
                if let Some(eb) = else_branch {
                    collect_computed_idents_stmts(eb, out);
                }
            }
            Stmt::For { iter, body, .. } => {
                collect_expr_idents_all(&iter.node, out);
                collect_computed_idents_stmts(body, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_expr_idents_all(&cond.node, out);
                collect_computed_idents_stmts(body, out);
            }
            Stmt::Loop { body } => collect_computed_idents_stmts(body, out),
            Stmt::Match { scrutinee, arms } => {
                collect_expr_idents_all(&scrutinee.node, out);
                for (_, body) in arms {
                    collect_computed_idents_stmts(body, out);
                }
            }
            _ => {}
        }
    }
}

pub(super) fn pattern_any_in(pat: &proofoven_syntax::Pattern, set: &BTreeSet<String>) -> bool {
    match pat {
        proofoven_syntax::Pattern::Ident(n) => set.contains(n),
        proofoven_syntax::Pattern::Tuple(xs) => xs.iter().any(|p| pattern_any_in(p, set)),
        _ => false,
    }
}


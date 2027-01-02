//! Transitive helper-function reachability from `.oven` protocol bodies.

use crate::legacy_expr::bake_expr_dotted_path;
use crate::legacy_flow::find_protocol_body;
use proofoven_syntax::{Expr, LambdaBody, ProtoStmt, SourceFile, Spanned, Stmt, TopDecl};
use std::collections::{BTreeMap, BTreeSet};

fn collect_called_fn_names_stmt(stmt: &Stmt, out: &mut BTreeSet<String>) {
    match stmt {
        Stmt::Assign { value, .. } => collect_called_fn_names_expr(&value.node, out),
        Stmt::Sample { dist, .. } => collect_called_fn_names_expr(&dist.node, out),
        Stmt::Recv { source, .. } => collect_called_fn_names_expr(&source.node, out),
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            collect_called_fn_names_expr(&cond.node, out)
        }
        Stmt::Print(xs) | Stmt::Log(xs) => {
            for e in xs {
                collect_called_fn_names_expr(&e.node, out);
            }
        }
        Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) | Stmt::StepRound { round: e } => {
            collect_called_fn_names_expr(&e.node, out)
        }
        Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
            collect_called_fn_names_expr(&msg.node, out)
        }
        Stmt::Leak(args) | Stmt::Plot { args } => {
            for a in args {
                collect_called_fn_names_expr(&a.value.node, out);
            }
        }
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
            collect_called_fn_names_expr(&e.node, out)
        }
        Stmt::For { iter, body, .. } => {
            collect_called_fn_names_expr(&iter.node, out);
            for s in body {
                collect_called_fn_names_stmt(&s.node, out);
            }
        }
        Stmt::While { cond, body, .. } => {
            collect_called_fn_names_expr(&cond.node, out);
            for s in body {
                collect_called_fn_names_stmt(&s.node, out);
            }
        }
        Stmt::Loop { body } => {
            for s in body {
                collect_called_fn_names_stmt(&s.node, out);
            }
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_called_fn_names_expr(&cond.node, out);
            for s in then_branch {
                collect_called_fn_names_stmt(&s.node, out);
            }
            if let Some(eb) = else_branch {
                for s in eb {
                    collect_called_fn_names_stmt(&s.node, out);
                }
            }
        }
        Stmt::Match { scrutinee, arms } => {
            collect_called_fn_names_expr(&scrutinee.node, out);
            for (_, body) in arms {
                for s in body {
                    collect_called_fn_names_stmt(&s.node, out);
                }
            }
        }
        _ => {}
    }
}

pub(crate) fn collect_called_fn_names_expr(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Call {
            callee,
            using,
            args,
        } => {
            if let Some(path) = bake_expr_dotted_path(&callee.node) {
                if let Some(last) = path.last() {
                    out.insert(last.clone());
                }
                out.insert(path.join("."));
            }
            collect_called_fn_names_expr(&callee.node, out);
            for (_, e) in using {
                collect_called_fn_names_expr(&e.node, out);
            }
            for a in args {
                collect_called_fn_names_expr(&a.value.node, out);
            }
        }
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => collect_called_fn_names_expr(&expr.node, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_called_fn_names_expr(&lhs.node, out);
            collect_called_fn_names_expr(&rhs.node, out);
        }
        Expr::Field { base, .. } => collect_called_fn_names_expr(&base.node, out),
        Expr::Index { base, index } => {
            collect_called_fn_names_expr(&base.node, out);
            collect_called_fn_names_expr(&index.node, out);
        }
        Expr::Slice {
            base, start, end, ..
        } => {
            collect_called_fn_names_expr(&base.node, out);
            if let Some(s) = start {
                collect_called_fn_names_expr(&s.node, out);
            }
            if let Some(e) = end {
                collect_called_fn_names_expr(&e.node, out);
            }
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_called_fn_names_expr(&x.node, out);
            }
        }
        Expr::Map(pairs) => {
            for (k, v) in pairs {
                collect_called_fn_names_expr(&k.node, out);
                collect_called_fn_names_expr(&v.node, out);
            }
        }
        Expr::ListComp {
            elem, iter, filter, ..
        }
        | Expr::SetComp {
            elem, iter, filter, ..
        } => {
            collect_called_fn_names_expr(&elem.node, out);
            collect_called_fn_names_expr(&iter.node, out);
            if let Some(f) = filter {
                collect_called_fn_names_expr(&f.node, out);
            }
        }
        Expr::Lambda {
            body: LambdaBody::Expr(e),
            ..
        } => collect_called_fn_names_expr(&e.node, out),
        Expr::Lambda {
            body: LambdaBody::Block(stmts),
            ..
        } => {
            for s in stmts {
                collect_called_fn_names_stmt(&s.node, out);
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_called_fn_names_expr(&cond.node, out);
            collect_called_fn_names_expr(&then_expr.node, out);
            collect_called_fn_names_expr(&else_expr.node, out);
        }
        _ => {}
    }
}

pub(crate) fn collect_fn_bodies<'a>(
    items: &'a [Spanned<TopDecl>],
    out: &mut BTreeMap<String, &'a [Spanned<Stmt>]>,
) {
    for item in items {
        match &item.node {
            TopDecl::Fn { name, body, .. } => {
                out.insert(name.clone(), body.as_slice());
            }
            TopDecl::Module { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Algebra { body, .. } => collect_fn_bodies(body, out),
            TopDecl::Impl { body, .. } => collect_fn_bodies(body, out),
            _ => {}
        }
    }
}

fn collect_proto_callees(stmts: &[Spanned<ProtoStmt>], out: &mut BTreeSet<String>) {
    for item in stmts {
        match &item.node {
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => collect_proto_callees(body, out),
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                for s in body {
                    collect_called_fn_names_stmt(&s.node, out);
                }
            }
            ProtoStmt::SendArrow { msg, .. } => collect_called_fn_names_expr(&msg.node, out),
            ProtoStmt::Stmt(s) => collect_called_fn_names_stmt(s, out),
            ProtoStmt::State(fields) => {
                for (_, e) in fields {
                    collect_called_fn_names_expr(&e.node, out);
                }
            }
        }
    }
}

pub(crate) fn reachable_helpers_for_protocol(ast: &SourceFile, proto_name: &str) -> BTreeSet<String> {
    let Some(proto_body) = find_protocol_body(&ast.items, proto_name) else {
        return BTreeSet::new();
    };
    let mut fn_bodies = BTreeMap::new();
    collect_fn_bodies(&ast.items, &mut fn_bodies);
    let mut seen = BTreeSet::new();
    let mut queue = BTreeSet::new();
    collect_proto_callees(proto_body, &mut queue);
    while let Some(name) = queue.pop_first() {
        let key = if fn_bodies.contains_key(&name) {
            name
        } else {
            let leaf = name.rsplit('.').next().unwrap_or(&name).to_string();
            if fn_bodies.contains_key(&leaf) {
                leaf
            } else {
                continue;
            }
        };
        if !seen.insert(key.clone()) {
            continue;
        }
        if let Some(body) = fn_bodies.get(&key) {
            for s in *body {
                collect_called_fn_names_stmt(&s.node, &mut queue);
            }
        }
    }
    seen
}

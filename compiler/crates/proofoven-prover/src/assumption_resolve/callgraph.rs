//! Call-reference extraction over statements/expressions and transitive
//! stdlib primitive dependency traversal.

use std::collections::BTreeSet;

use proofoven_syntax::{Expr, LambdaBody, Spanned, Stmt};

use crate::estimator::{lookup_stdlib_primitive, normalize_ident_key};

use super::index::UserIndex;

fn callee_full_path(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Ident(id) => Some(id.clone()),
        Expr::Field { base, field } => {
            let mut s = callee_full_path(&base.node)?;
            s.push('.');
            s.push_str(field);
            Some(s)
        }
        _ => None,
    }
}

fn insert_path_refs(path: &str, out: &mut BTreeSet<String>) {
    if path.is_empty() {
        return;
    }
    out.insert(path.to_string());
    if let Some((parent, _)) = path.rsplit_once('.') {
        out.insert(parent.to_string());
    }
    for seg in path.split('.') {
        if lookup_stdlib_primitive(seg).is_some() {
            out.insert(seg.to_string());
        }
    }
}

pub(super) fn collect_refs_stmts(stmts: &[Spanned<Stmt>], out: &mut BTreeSet<String>) {
    for s in stmts {
        match &s.node {
            Stmt::Assign { value, .. } => collect_refs_expr(&value.node, out),
            Stmt::Sample { dist, .. } => collect_refs_expr(&dist.node, out),
            Stmt::Recv { source, .. } => collect_refs_expr(&source.node, out),
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                collect_refs_expr(&cond.node, out)
            }
            Stmt::Print(xs) | Stmt::Log(xs) => {
                for x in xs {
                    collect_refs_expr(&x.node, out);
                }
            }
            Stmt::Output(e) | Stmt::Yield(e) | Stmt::Send { msg: e, .. } | Stmt::Deliver { msg: e, .. } => {
                collect_refs_expr(&e.node, out)
            }
            Stmt::Leak(args) | Stmt::Plot { args } => {
                for a in args {
                    collect_refs_expr(&a.value.node, out);
                }
            }
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => collect_refs_expr(&e.node, out),
            Stmt::Return(None) | Stmt::Abort(_) | Stmt::Break(None) | Stmt::Continue => {}
            Stmt::For { iter, body, .. } => {
                collect_refs_expr(&iter.node, out);
                collect_refs_stmts(body, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_refs_expr(&cond.node, out);
                collect_refs_stmts(body, out);
            }
            Stmt::Loop { body } => collect_refs_stmts(body, out),
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                collect_refs_expr(&cond.node, out);
                collect_refs_stmts(then_branch, out);
                if let Some(eb) = else_branch {
                    collect_refs_stmts(eb, out);
                }
            }
            Stmt::Match { scrutinee, arms } => {
                collect_refs_expr(&scrutinee.node, out);
                for (_, body) in arms {
                    collect_refs_stmts(body, out);
                }
            }
            Stmt::StepRound { round } => collect_refs_expr(&round.node, out),
            Stmt::Time { expr, iters, .. } => {
                collect_refs_expr(&expr.node, out);
                if let Some(it) = iters {
                    collect_refs_expr(&it.node, out);
                }
            }
            Stmt::BigO { target, vary } => {
                collect_refs_expr(&target.node, out);
                for (_, e) in vary {
                    collect_refs_expr(&e.node, out);
                }
            }
            Stmt::Expr(e) => collect_refs_expr(&e.node, out),
        }
    }
}

fn collect_refs_expr(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(_) => {}
        Expr::Call {
            callee,
            using,
            args,
        } => {
            if let Some(path) = callee_full_path(&callee.node) {
                insert_path_refs(&path, out);
            }
            for (_, e) in using {
                collect_refs_expr(&e.node, out);
            }
            for a in args {
                collect_refs_expr(&a.value.node, out);
            }
            collect_refs_expr(&callee.node, out);
        }
        Expr::Field { base, .. } => {
            if let Some(path) = callee_full_path(expr) {
                insert_path_refs(&path, out);
            }
            collect_refs_expr(&base.node, out);
        }
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => collect_refs_expr(&expr.node, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_refs_expr(&lhs.node, out);
            collect_refs_expr(&rhs.node, out);
        }
        Expr::Index { base, index } => {
            collect_refs_expr(&base.node, out);
            collect_refs_expr(&index.node, out);
        }
        Expr::Slice {
            base, start, end, ..
        } => {
            collect_refs_expr(&base.node, out);
            if let Some(s) = start {
                collect_refs_expr(&s.node, out);
            }
            if let Some(e) = end {
                collect_refs_expr(&e.node, out);
            }
        }
        Expr::Range { start, end, .. } => {
            collect_refs_expr(&start.node, out);
            collect_refs_expr(&end.node, out);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_refs_expr(&x.node, out);
            }
        }
        Expr::Map(xs) => {
            for (k, v) in xs {
                collect_refs_expr(&k.node, out);
                collect_refs_expr(&v.node, out);
            }
        }
        Expr::ListComp {
            elem, iter, filter, ..
        }
        | Expr::SetComp {
            elem, iter, filter, ..
        } => {
            collect_refs_expr(&elem.node, out);
            collect_refs_expr(&iter.node, out);
            if let Some(f) = filter {
                collect_refs_expr(&f.node, out);
            }
        }
        Expr::Lambda { body, .. } => match body {
            LambdaBody::Expr(e) => collect_refs_expr(&e.node, out),
            LambdaBody::Block(stmts) => collect_refs_stmts(stmts, out),
        },
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_refs_expr(&cond.node, out);
            collect_refs_expr(&then_expr.node, out);
            collect_refs_expr(&else_expr.node, out);
        }
        Expr::Realizes { proto, func } => {
            collect_refs_expr(&proto.node, out);
            collect_refs_expr(&func.node, out);
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            collect_refs_expr(&construction.node, out);
            collect_refs_expr(&ideal.node, out);
            if let Some(s) = simulator {
                collect_refs_expr(&s.node, out);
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

pub(super) fn transitive_deps(direct_refs: &BTreeSet<String>, idx: &UserIndex) -> Vec<&'static str> {
    let mut queue: Vec<String> = direct_refs.iter().cloned().collect();
    let mut visited = BTreeSet::new();
    let mut deps: BTreeSet<&'static str> = BTreeSet::new();
    while let Some(name) = queue.pop() {
        if let Some(key) = idx.lookup_entity_key(&name) {
            let norm = normalize_ident_key(&key);
            if visited.insert(norm)
                && let Some(entity) = idx.entities.get(&key)
            {
                queue.extend(entity.direct_refs.iter().cloned());
            }
            continue;
        }
        if let Some(scheme) = idx.lookup_scheme(&name) {
            let norm = format!("scheme:{}", normalize_ident_key(&name));
            if visited.insert(norm) {
                queue.extend(scheme.direct_refs.iter().cloned());
            }
            continue;
        }
        if let Some(p) = lookup_stdlib_primitive(&name) {
            deps.insert(p.name);
        }
    }
    deps.into_iter().collect()
}

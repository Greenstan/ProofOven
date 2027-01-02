//! Transitive helper-function reachability from `.oven` protocol bodies for exotic scoring.

use proofoven_syntax::{Expr, LambdaBody, ProtoStmt, SourceFile, Span, Spanned, Stmt, TopDecl};
use std::collections::{BTreeMap, BTreeSet};

fn expr_dotted_path(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Ident(id) => Some(id.clone()),
        Expr::Field { base, field } => {
            Some(format!("{}.{field}", expr_dotted_path(&base.node)?))
        }
        _ => None,
    }
}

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

fn collect_called_fn_names_expr(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Call {
            callee,
            using,
            args,
        } => {
            if let Some(path) = expr_dotted_path(&callee.node) {
                out.insert(path);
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

struct FnDeclEntry<'a> {
    scope_prefix: String,
    span: Span,
    body: &'a [Spanned<Stmt>],
}

fn collect_fn_and_proto_entries<'a>(
    items: &'a [Spanned<TopDecl>],
    mod_prefix: &str,
    fns: &mut BTreeMap<String, FnDeclEntry<'a>>,
    by_leaf: &mut BTreeMap<String, Vec<String>>,
    initial_queue: &mut Vec<(String, String)>,
) {
    for item in items {
        match &item.node {
            TopDecl::Fn { name, body, .. } => {
                let qname = if mod_prefix.is_empty() {
                    name.clone()
                } else {
                    format!("{mod_prefix}.{name}")
                };
                fns.insert(
                    qname.clone(),
                    FnDeclEntry {
                        scope_prefix: mod_prefix.to_string(),
                        span: item.span,
                        body: body.as_slice(),
                    },
                );
                by_leaf.entry(name.clone()).or_default().push(qname);
            }
            TopDecl::Protocol { body, .. } => {
                let mut callees = BTreeSet::new();
                collect_proto_callees(body, &mut callees);
                for callee in callees {
                    initial_queue.push((mod_prefix.to_string(), callee));
                }
            }
            TopDecl::Module { name, body, .. } => {
                let next = if mod_prefix.is_empty() {
                    name.clone()
                } else {
                    format!("{mod_prefix}.{name}")
                };
                collect_fn_and_proto_entries(body, &next, fns, by_leaf, initial_queue);
            }
            TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => {
                collect_fn_and_proto_entries(body, mod_prefix, fns, by_leaf, initial_queue);
            }
            _ => {}
        }
    }
}

fn resolve_callee_keys(
    caller_scope: &str,
    callee: &str,
    fns: &BTreeMap<String, FnDeclEntry<'_>>,
    by_leaf: &BTreeMap<String, Vec<String>>,
) -> Vec<String> {
    if fns.contains_key(callee) {
        return vec![callee.to_string()];
    }
    if !caller_scope.is_empty() {
        let mut prefix = caller_scope;
        loop {
            let scoped = format!("{prefix}.{callee}");
            if fns.contains_key(&scoped) {
                return vec![scoped];
            }
            match prefix.rsplit_once('.') {
                Some((parent, _)) => prefix = parent,
                None => break,
            }
        }
    }
    let leaf = callee.rsplit('.').next().unwrap_or(callee);
    by_leaf.get(leaf).cloned().unwrap_or_default()
}

/// Return the source spans of all helper `fn` declarations transitively reachable
/// from any `protocol` body in `ast`.
pub(crate) fn reachable_helper_spans_from_protocols(ast: &SourceFile) -> Vec<Span> {
    let mut fns = BTreeMap::new();
    let mut by_leaf = BTreeMap::new();
    let mut queue = Vec::new();
    collect_fn_and_proto_entries(&ast.items, "", &mut fns, &mut by_leaf, &mut queue);

    let mut seen = BTreeSet::new();
    let mut spans = Vec::new();
    while let Some((caller_scope, callee)) = queue.pop() {
        for key in resolve_callee_keys(&caller_scope, &callee, &fns, &by_leaf) {
            if !seen.insert(key.clone()) {
                continue;
            }
            if let Some(entry) = fns.get(&key) {
                spans.push(entry.span);
                let mut next_callees = BTreeSet::new();
                for s in entry.body {
                    collect_called_fn_names_stmt(&s.node, &mut next_callees);
                }
                for next in next_callees {
                    queue.push((entry.scope_prefix.clone(), next));
                }
            }
        }
    }
    spans
}

pub(crate) fn span_within_any(span: Span, containers: &[Span]) -> bool {
    containers
        .iter()
        .any(|c| span.start >= c.start && span.end <= c.end)
}

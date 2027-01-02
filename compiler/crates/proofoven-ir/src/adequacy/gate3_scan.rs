use std::collections::{BTreeMap, BTreeSet};

use proofoven_syntax::*;

use crate::lower::{callee_base_name, collect_expr_idents};

use super::qualify_name;

pub(super) struct ExtractCtx<'a> {
    pub(super) fns: &'a BTreeMap<String, (&'a [String], &'a [Spanned<Stmt>])>,
    pub(super) reductions: &'a BTreeMap<String, (&'a [String], &'a [Spanned<Stmt>])>,
}

fn resolve_scoped<'a>(
    map: &'a BTreeMap<String, (&'a [String], &'a [Spanned<Stmt>])>,
    scope: &[String],
    name: &str,
) -> Option<(String, &'a [String], &'a [Spanned<Stmt>])> {
    if name.contains('.') {
        return map
            .get(name)
            .map(|&(s, b)| (name.to_string(), s, b));
    }
    for len in (0..=scope.len()).rev() {
        let key = qualify_name(&scope[..len], name);
        if let Some(&(s, b)) = map.get(&key) {
            return Some((key, s, b));
        }
    }
    None
}

fn dotted_callee_name(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Ident(s) => Some(s.clone()),
        Expr::Field { base, field } => {
            dotted_callee_name(&base.node).map(|p| format!("{p}.{field}"))
        }
        _ => None,
    }
}

pub(super) fn find_extract_in_stmts_transitive(
    stmts: &[Spanned<Stmt>],
    scope: &[String],
    ctx: &ExtractCtx<'_>,
    visited: &mut BTreeSet<String>,
) -> Option<Span> {
    for s in stmts {
        if let Some(sp) = find_extract_in_stmt_transitive(&s.node, s.span, scope, ctx, visited) {
            return Some(sp);
        }
    }
    None
}

pub(super) fn find_extract_in_stmt_transitive(
    stmt: &Stmt,
    span: Span,
    scope: &[String],
    ctx: &ExtractCtx<'_>,
    visited: &mut BTreeSet<String>,
) -> Option<Span> {
    match stmt {
        Stmt::Assign { value, .. } => {
            find_extract_in_expr_transitive(&value.node, value.span, scope, ctx, visited)
        }
        Stmt::Sample { dist, .. } => {
            find_extract_in_expr_transitive(&dist.node, dist.span, scope, ctx, visited)
        }
        Stmt::Recv { source, .. } => {
            find_extract_in_expr_transitive(&source.node, source.span, scope, ctx, visited)
        }
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            find_extract_in_expr_transitive(&cond.node, cond.span, scope, ctx, visited)
        }
        Stmt::Print(xs) | Stmt::Log(xs) => xs
            .iter()
            .find_map(|x| find_extract_in_expr_transitive(&x.node, x.span, scope, ctx, visited)),
        Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => {
            find_extract_in_expr_transitive(&e.node, e.span, scope, ctx, visited)
        }
        Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
            find_extract_in_expr_transitive(&msg.node, msg.span, scope, ctx, visited)
        }
        Stmt::Leak(args) | Stmt::Plot { args } => args.iter().find_map(|a| {
            find_extract_in_expr_transitive(&a.value.node, a.value.span, scope, ctx, visited)
        }),
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
            find_extract_in_expr_transitive(&e.node, e.span, scope, ctx, visited)
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => find_extract_in_expr_transitive(&cond.node, cond.span, scope, ctx, visited)
            .or_else(|| find_extract_in_stmts_transitive(then_branch, scope, ctx, visited))
            .or_else(|| {
                else_branch
                    .as_deref()
                    .and_then(|eb| find_extract_in_stmts_transitive(eb, scope, ctx, visited))
            }),
        Stmt::For { iter, body, .. } => {
            find_extract_in_expr_transitive(&iter.node, iter.span, scope, ctx, visited)
                .or_else(|| find_extract_in_stmts_transitive(body, scope, ctx, visited))
        }
        Stmt::While { cond, body, .. } => {
            find_extract_in_expr_transitive(&cond.node, cond.span, scope, ctx, visited)
                .or_else(|| find_extract_in_stmts_transitive(body, scope, ctx, visited))
        }
        Stmt::Loop { body } => find_extract_in_stmts_transitive(body, scope, ctx, visited),
        Stmt::Match { scrutinee, arms } => {
            find_extract_in_expr_transitive(&scrutinee.node, scrutinee.span, scope, ctx, visited)
                .or_else(|| {
                    arms.iter()
                        .find_map(|(_, b)| find_extract_in_stmts_transitive(b, scope, ctx, visited))
                })
        }
        _ => {
            let _ = span;
            None
        }
    }
}

pub(super) fn find_extract_in_expr_transitive(
    expr: &Expr,
    span: Span,
    scope: &[String],
    ctx: &ExtractCtx<'_>,
    visited: &mut BTreeSet<String>,
) -> Option<Span> {
    match expr {
        Expr::Call {
            callee,
            using,
            args,
        } => {
            if let Some(base_name) = callee_base_name(&callee.node) {
                if base_name == "extract" {
                    return Some(span);
                }
            }
            let lookup_name = dotted_callee_name(&callee.node);
            if let Some(ref name) = lookup_name {
                if let Some((qkey, fn_scope, helper_body)) =
                    resolve_scoped(ctx.fns, scope, name)
                {
                    if visited.insert(format!("fn:{qkey}")) {
                        if let Some(hit) =
                            find_extract_in_stmts_transitive(helper_body, fn_scope, ctx, visited)
                        {
                            return Some(hit);
                        }
                    }
                }
            }
            for (_, e) in using {
                if let Some(sp) =
                    find_extract_in_expr_transitive(&e.node, e.span, scope, ctx, visited)
                {
                    return Some(sp);
                }
            }
            for a in args {
                if let Some(sp) = find_extract_in_expr_transitive(
                    &a.value.node,
                    a.value.span,
                    scope,
                    ctx,
                    visited,
                ) {
                    return Some(sp);
                }
            }
            find_extract_in_expr_transitive(&callee.node, callee.span, scope, ctx, visited)
        }
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => {
            find_extract_in_expr_transitive(&expr.node, expr.span, scope, ctx, visited)
        }
        Expr::Binary { lhs, rhs, .. } => {
            find_extract_in_expr_transitive(&lhs.node, lhs.span, scope, ctx, visited)
                .or_else(|| find_extract_in_expr_transitive(&rhs.node, rhs.span, scope, ctx, visited))
        }
        Expr::Field { base, .. } => {
            find_extract_in_expr_transitive(&base.node, base.span, scope, ctx, visited)
        }
        Expr::Index { base, index } => {
            find_extract_in_expr_transitive(&base.node, base.span, scope, ctx, visited)
                .or_else(|| {
                    find_extract_in_expr_transitive(&index.node, index.span, scope, ctx, visited)
                })
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => xs
            .iter()
            .find_map(|x| find_extract_in_expr_transitive(&x.node, x.span, scope, ctx, visited)),
        Expr::Map(entries) => entries.iter().find_map(|(k, v)| {
            find_extract_in_expr_transitive(&k.node, k.span, scope, ctx, visited)
                .or_else(|| find_extract_in_expr_transitive(&v.node, v.span, scope, ctx, visited))
        }),
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => find_extract_in_expr_transitive(&cond.node, cond.span, scope, ctx, visited)
            .or_else(|| {
                find_extract_in_expr_transitive(&then_expr.node, then_expr.span, scope, ctx, visited)
            })
            .or_else(|| {
                find_extract_in_expr_transitive(&else_expr.node, else_expr.span, scope, ctx, visited)
            }),
        Expr::Lambda {
            body: LambdaBody::Expr(e),
            ..
        } => find_extract_in_expr_transitive(&e.node, e.span, scope, ctx, visited),
        Expr::Lambda {
            body: LambdaBody::Block(stmts),
            ..
        } => find_extract_in_stmts_transitive(stmts, scope, ctx, visited),
        _ => None,
    }
}

pub(super) fn find_extract_or_ks_in_proof(
    proof: &[Spanned<ProofItem>],
    scope: &[String],
    ctx: &ExtractCtx<'_>,
) -> Option<Span> {
    let mut visited = BTreeSet::new();
    find_extract_or_ks_in_proof_inner(proof, scope, ctx, &mut visited)
}

fn find_extract_or_ks_in_strategy(
    strat: &HopStrategy,
    span: Span,
    scope: &[String],
    ctx: &ExtractCtx<'_>,
    visited: &mut BTreeSet<String>,
) -> Option<Span> {
    if strat.kind == "reduce" && strat.detail.to_lowercase().contains("knowledgesoundness") {
        return Some(span);
    }
    let mut ref_names = BTreeSet::new();
    for tok in strat
        .detail
        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_' && c != '.')
        .filter(|s| !s.is_empty())
    {
        ref_names.insert(tok.to_string());
    }
    for a in &strat.args {
        if let Some(dname) = dotted_callee_name(&a.node) {
            ref_names.insert(dname);
        }
        collect_expr_idents(&a.node, &mut ref_names);
    }
    for rname in ref_names {
        if let Some((qkey, red_scope, red_body)) = resolve_scoped(ctx.reductions, scope, &rname) {
            if visited.insert(format!("red:{qkey}")) {
                if let Some(sp) =
                    find_extract_in_stmts_transitive(red_body, red_scope, ctx, visited)
                {
                    return Some(sp);
                }
            }
        }
        if let Some((qkey, fn_scope, fn_body)) = resolve_scoped(ctx.fns, scope, &rname) {
            if visited.insert(format!("fn:{qkey}")) {
                if let Some(sp) = find_extract_in_stmts_transitive(fn_body, fn_scope, ctx, visited)
                {
                    return Some(sp);
                }
            }
        }
    }
    None
}

fn find_extract_or_ks_in_proof_inner(
    proof: &[Spanned<ProofItem>],
    scope: &[String],
    ctx: &ExtractCtx<'_>,
    visited: &mut BTreeSet<String>,
) -> Option<Span> {
    for item in proof {
        match &item.node {
            ProofItem::Case { body, .. } => {
                if let Some(sp) = find_extract_or_ks_in_proof_inner(body, scope, ctx, visited) {
                    return Some(sp);
                }
            }
            ProofItem::Game { patches, body, .. } => {
                for p in patches {
                    match &p.node {
                        GamePatch::OnHandler { body, .. } => {
                            if let Some(sp) =
                                find_extract_in_stmts_transitive(body, scope, ctx, visited)
                            {
                                return Some(sp);
                            }
                        }
                        GamePatch::Stmt(s) => {
                            if let Some(sp) =
                                find_extract_in_stmt_transitive(s, p.span, scope, ctx, visited)
                            {
                                return Some(sp);
                            }
                        }
                        GamePatch::Replace { replacement, .. } => {
                            if let Some(sp) = find_extract_in_expr_transitive(
                                &replacement.node,
                                replacement.span,
                                scope,
                                ctx,
                                visited,
                            ) {
                                return Some(sp);
                            }
                        }
                    }
                }
                if let Some(sp) = find_extract_in_stmts_transitive(body, scope, ctx, visited) {
                    return Some(sp);
                }
            }
            ProofItem::HopChain { hops, .. } => {
                for h in hops {
                    if let Some(sp) =
                        find_extract_or_ks_in_strategy(&h.strategy, item.span, scope, ctx, visited)
                    {
                        return Some(sp);
                    }
                }
            }
            ProofItem::ByStrategy(strat) => {
                if let Some(sp) =
                    find_extract_or_ks_in_strategy(strat, item.span, scope, ctx, visited)
                {
                    return Some(sp);
                }
            }
            ProofItem::Stmt(s) => {
                if let Some(sp) =
                    find_extract_in_stmt_transitive(s, item.span, scope, ctx, visited)
                {
                    return Some(sp);
                }
            }
            ProofItem::CheckBound { .. } => {}
        }
    }
    None
}

use std::collections::{BTreeMap, BTreeSet};

use proofoven_syntax::{BinOp, Expr, Param, Pattern, Spanned, Stmt, TopDecl, UnaryOp};

use crate::bound_algebra::format_expr_compact;
use crate::game_lower::{collect_resolved_games, ResolvedGame};
use crate::types::{HopStatus, HopVerification};

pub(super) fn collect_decls_with_scope<'a>(
    items: &'a [Spanned<TopDecl>],
    scope: &[String],
    out: &mut Vec<&'a Spanned<TopDecl>>,
    scopes: &mut Vec<String>,
) {
    let scope_str = scope.join(".");
    for item in items {
        out.push(item);
        scopes.push(scope_str.clone());
        match &item.node {
            TopDecl::Module { name, body, .. } => {
                let mut next = scope.to_vec();
                next.push(name.clone());
                collect_decls_with_scope(body, &next, out, scopes);
            }
            TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => {
                collect_decls_with_scope(body, scope, out, scopes);
            }
            _ => {}
        }
    }
}

pub(super) fn collect_qualified_games(
    items: &[Spanned<TopDecl>],
    scope: &[String],
    out: &mut BTreeMap<String, ResolvedGame>,
) {
    for item in items {
        if let TopDecl::Module { name, body, .. } = &item.node {
            let mut next = scope.to_vec();
            next.push(name.clone());
            let mut mod_decls = Vec::new();
            collect_decls(body, &mut mod_decls);
            let resolved = collect_resolved_games(&mod_decls);
            let prefix = next.join(".");
            for (gname, rg) in resolved {
                out.insert(format!("{prefix}.{gname}"), rg);
            }
            collect_qualified_games(body, &next, out);
        }
    }
}

pub(super) fn collect_consts_from_decls(decls: &[&Spanned<TopDecl>]) -> BTreeMap<String, Expr> {
    let mut out = BTreeMap::new();
    for d in decls {
        if let TopDecl::Const { name, value, .. } = &d.node {
            out.insert(name.clone(), value.node.clone());
        }
    }
    out
}

pub(super) fn scoped_key(scope: &str, name: &str) -> String {
    if scope.is_empty() {
        name.to_string()
    } else {
        format!("{scope}::{name}")
    }
}

pub(super) fn endpoint_model_name(expr: &Expr) -> String {
    let s = format_expr_compact(expr);
    s.split('(').next().unwrap_or(&s).trim().to_string()
}

pub(super) fn is_egraph_saturation_without_refutation(reason: &str) -> bool {
    let low = reason.to_ascii_lowercase();
    !low.contains("side-condition rejected")
        && !low.contains("counterexample")
        && !low.contains("replay failed")
        && ((low.contains("e-graph saturated") && low.contains("without proving equivalence"))
            || low.contains("rewrite budget exhausted"))
}

pub(super) fn is_trivial_const_expr(expr: &Expr, const_vars: &BTreeSet<String>) -> bool {
    match expr {
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Bits { .. }
        | Expr::Str(_)
        | Expr::HexBytes(_) => true,
        Expr::Ident(id) => const_vars.contains(id),
        Expr::Unary { expr: inner, .. } => is_trivial_const_expr(&inner.node, const_vars),
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            xs.iter().all(|x| is_trivial_const_expr(&x.node, const_vars))
        }
        _ => false,
    }
}

pub(super) fn stmts_are_non_trivial(stmts: &[Spanned<Stmt>]) -> bool {
    let mut const_vars = BTreeSet::new();
    for st in stmts {
        match &st.node {
            Stmt::Return(None) => {}
            Stmt::Return(Some(e)) => {
                if !is_trivial_const_expr(&e.node, &const_vars) {
                    return true;
                }
            }
            Stmt::Assign {
                pattern: Pattern::Ident(v),
                value,
                ..
            } => {
                if is_trivial_const_expr(&value.node, &const_vars) {
                    const_vars.insert(v.clone());
                } else {
                    return true;
                }
            }
            Stmt::Expr(e) => {
                if !is_trivial_const_expr(&e.node, &const_vars) {
                    return true;
                }
            }
            _ => return true,
        }
    }
    false
}

pub(super) fn extract_primary_reduction_method<'a>(
    methods: &'a [Spanned<TopDecl>],
) -> Option<(&'a [Param], &'a [Spanned<Stmt>])> {
    let mut fn_methods: Vec<(&'a str, &'a [Param], &'a [Spanned<Stmt>])> = Vec::new();
    for m in methods {
        if let TopDecl::Fn {
            name, params, body, ..
        } = &m.node
        {
            if body.is_empty() {
                continue;
            }
            fn_methods.push((name.as_str(), params.as_slice(), body.as_slice()));
        }
    }
    if let Some((_, params, body)) = fn_methods
        .iter()
        .find(|(n, _, _)| matches!(*n, "distinguish" | "identify" | "solve" | "run"))
    {
        return Some((*params, *body));
    }
    // Only fall back to an arbitrarily named method when it is the sole reduction method;
    // multi-method forwarding reductions (`choose()` + `guess(c)`) are NOT single-body games.
    if fn_methods.len() == 1 {
        let (_, params, body) = fn_methods[0];
        return Some((params, body));
    }
    None
}

pub(super) fn collect_claim_conjuncts<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let Expr::Binary {
        op: BinOp::And,
        lhs,
        rhs,
    } = expr
    {
        collect_claim_conjuncts(&lhs.node, out);
        collect_claim_conjuncts(&rhs.node, out);
    } else {
        out.push(expr);
    }
}

pub(super) fn hops_connect_endpoints(
    hops: &[HopVerification],
    hop_is_synthetic: &[bool],
    lhs: &str,
    rhs: &str,
) -> bool {
    let explicit: Vec<&HopVerification> = hops
        .iter()
        .enumerate()
        .filter(|(i, _)| {
            !hop_is_synthetic.get(*i).copied().unwrap_or(false)
                && matches!(hops[*i].status, HopStatus::Verified | HopStatus::Inconclusive)
        })
        .map(|(_, h)| h)
        .collect();
    if explicit.is_empty() {
        return false;
    }
    // Check reachability across explicit non-failed hops (both directions for symmetric indistinguishability).
    let mut visited = BTreeSet::new();
    let mut stack = vec![lhs.to_string()];
    while let Some(cur) = stack.pop() {
        if cur == rhs {
            return true;
        }
        if !visited.insert(cur.clone()) {
            continue;
        }
        for h in &explicit {
            if h.from_game == cur && !visited.contains(&h.to_game) {
                stack.push(h.to_game.clone());
            } else if h.to_game == cur && !visited.contains(&h.from_game) {
                stack.push(h.from_game.clone());
            }
        }
    }
    false
}

pub(super) fn collect_decls<'a>(items: &'a [Spanned<TopDecl>], out: &mut Vec<&'a Spanned<TopDecl>>) {
    for item in items {
        out.push(item);
        match &item.node {
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. } => {
                collect_decls(body, out);
            }
            _ => {}
        }
    }
}

pub(super) fn is_const_zero(expr: &Expr) -> bool {
    match expr {
        Expr::Int(0) => true,
        Expr::BigInt(s) => s.trim() == "0",
        Expr::Float(x) => *x == 0.0,
        Expr::Unary {
            op: UnaryOp::Neg,
            expr,
        } => is_const_zero(&expr.node),
        _ => false,
    }
}


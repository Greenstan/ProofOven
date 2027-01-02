use proofoven_syntax::{Expr, LambdaBody, SourceFile, Spanned, Stmt, TopDecl};
use std::collections::BTreeSet;

use crate::primitives::{lookup_primitive_or_alias, ViewTrait};

// ===========================================================================
// 3. Shared Randomness Detector (Spec 14 J.7-8)
// ===========================================================================

const PROBABILISTIC_BUILTINS: &[&str] = &[
    "uniform",
    "bernoulli",
    "cbd",
    "discrete_gauss",
    "discrete_gaussian",
    "sample_gaussian",
    "laplace",
    "choose",
    "__l0_rand_bytes",
    "random_bytes",
    "rand_bytes",
    "rand_int",
    "rand_bits",
    "rand_scalar",
    "rand_range",
    "random",
    "sample",
    "coin",
    "flip",
];

/// Returns `true` if `expr` performs random sampling or invokes any probabilistic builtin,
/// probabilistic stdlib method, or function listed in `probabilistic_fns` (`J.7-8`).
pub fn is_expr_probabilistic(expr: &Expr, probabilistic_fns: &BTreeSet<String>) -> bool {
    match expr {
        Expr::InlineSample(_) => true,
        Expr::Call {
            callee,
            using,
            args,
        } => {
            if is_callee_probabilistic(&callee.node, probabilistic_fns) {
                return true;
            }
            if is_expr_probabilistic(&callee.node, probabilistic_fns) {
                return true;
            }
            if using
                .iter()
                .any(|(_, e)| is_expr_probabilistic(&e.node, probabilistic_fns))
            {
                return true;
            }
            args.iter()
                .any(|a| is_expr_probabilistic(&a.value.node, probabilistic_fns))
        }
        Expr::Unary { expr, .. } | Expr::Card(expr) | Expr::Prob(expr) => {
            is_expr_probabilistic(&expr.node, probabilistic_fns)
        }
        Expr::Binary { lhs, rhs, .. } => {
            is_expr_probabilistic(&lhs.node, probabilistic_fns)
                || is_expr_probabilistic(&rhs.node, probabilistic_fns)
        }
        Expr::Field { base, .. } => is_expr_probabilistic(&base.node, probabilistic_fns),
        Expr::Index { base, index } => {
            is_expr_probabilistic(&base.node, probabilistic_fns)
                || is_expr_probabilistic(&index.node, probabilistic_fns)
        }
        Expr::Slice { base, start, end, .. } => {
            is_expr_probabilistic(&base.node, probabilistic_fns)
                || start
                    .as_ref()
                    .is_some_and(|e| is_expr_probabilistic(&e.node, probabilistic_fns))
                || end
                    .as_ref()
                    .is_some_and(|e| is_expr_probabilistic(&e.node, probabilistic_fns))
        }
        Expr::Range { start, end, .. } => {
            is_expr_probabilistic(&start.node, probabilistic_fns)
                || is_expr_probabilistic(&end.node, probabilistic_fns)
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => xs
            .iter()
            .any(|e| is_expr_probabilistic(&e.node, probabilistic_fns)),
        Expr::Map(entries) => entries.iter().any(|(k, v)| {
            is_expr_probabilistic(&k.node, probabilistic_fns)
                || is_expr_probabilistic(&v.node, probabilistic_fns)
        }),
        Expr::ListComp {
            elem, iter, filter, ..
        }
        | Expr::SetComp {
            elem, iter, filter, ..
        } => {
            is_expr_probabilistic(&elem.node, probabilistic_fns)
                || is_expr_probabilistic(&iter.node, probabilistic_fns)
                || filter
                    .as_ref()
                    .is_some_and(|f| is_expr_probabilistic(&f.node, probabilistic_fns))
        }
        Expr::Lambda { body, .. } => match body {
            LambdaBody::Expr(e) => is_expr_probabilistic(&e.node, probabilistic_fns),
            LambdaBody::Block(stmts) => is_stmts_probabilistic(stmts, probabilistic_fns),
        },
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            is_expr_probabilistic(&cond.node, probabilistic_fns)
                || is_expr_probabilistic(&then_expr.node, probabilistic_fns)
                || is_expr_probabilistic(&else_expr.node, probabilistic_fns)
        }
        Expr::Realizes { proto, func } => {
            is_expr_probabilistic(&proto.node, probabilistic_fns)
                || is_expr_probabilistic(&func.node, probabilistic_fns)
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            is_expr_probabilistic(&construction.node, probabilistic_fns)
                || is_expr_probabilistic(&ideal.node, probabilistic_fns)
                || simulator
                    .as_ref()
                    .is_some_and(|s| is_expr_probabilistic(&s.node, probabilistic_fns))
        }
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_)
        | Expr::Ident(_) => false,
    }
}

/// Returns `true` if any statement in `stmts` samples randomness (`<-$`) or evaluates a
/// probabilistic expression/call (`J.7-8`).
pub fn is_stmts_probabilistic(
    stmts: &[Spanned<Stmt>],
    probabilistic_fns: &BTreeSet<String>,
) -> bool {
    stmts
        .iter()
        .any(|s| is_stmt_probabilistic(&s.node, probabilistic_fns))
}

fn is_stmt_probabilistic(stmt: &Stmt, probabilistic_fns: &BTreeSet<String>) -> bool {
    match stmt {
        Stmt::Sample { .. } => true,
        Stmt::Assign { value, .. }
        | Stmt::Recv { source: value, .. }
        | Stmt::Output(value)
        | Stmt::Deliver { msg: value, .. }
        | Stmt::Send { msg: value, .. }
        | Stmt::Yield(value)
        | Stmt::StepRound { round: value }
        | Stmt::Expr(value) => is_expr_probabilistic(&value.node, probabilistic_fns),
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            is_expr_probabilistic(&cond.node, probabilistic_fns)
        }
        Stmt::Print(xs) | Stmt::Log(xs) => xs
            .iter()
            .any(|e| is_expr_probabilistic(&e.node, probabilistic_fns)),
        Stmt::Leak(args) | Stmt::Plot { args } => args
            .iter()
            .any(|a| is_expr_probabilistic(&a.value.node, probabilistic_fns)),
        Stmt::Return(opt) | Stmt::Break(opt) => opt
            .as_ref()
            .is_some_and(|e| is_expr_probabilistic(&e.node, probabilistic_fns)),
        Stmt::Abort(_) | Stmt::Continue => false,
        Stmt::For { iter, body, .. } => {
            is_expr_probabilistic(&iter.node, probabilistic_fns)
                || is_stmts_probabilistic(body, probabilistic_fns)
        }
        Stmt::While {
            cond,
            expected_iters,
            body,
        } => {
            is_expr_probabilistic(&cond.node, probabilistic_fns)
                || expected_iters
                    .as_ref()
                    .is_some_and(|e| is_expr_probabilistic(&e.node, probabilistic_fns))
                || is_stmts_probabilistic(body, probabilistic_fns)
        }
        Stmt::Loop { body } => is_stmts_probabilistic(body, probabilistic_fns),
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            is_expr_probabilistic(&cond.node, probabilistic_fns)
                || is_stmts_probabilistic(then_branch, probabilistic_fns)
                || else_branch
                    .as_ref()
                    .is_some_and(|b| is_stmts_probabilistic(b, probabilistic_fns))
        }
        Stmt::Match { scrutinee, arms } => {
            is_expr_probabilistic(&scrutinee.node, probabilistic_fns)
                || arms
                    .iter()
                    .any(|(_, body)| is_stmts_probabilistic(body, probabilistic_fns))
        }
        Stmt::Time { expr, iters, .. } => {
            is_expr_probabilistic(&expr.node, probabilistic_fns)
                || iters
                    .as_ref()
                    .is_some_and(|e| is_expr_probabilistic(&e.node, probabilistic_fns))
        }
        Stmt::BigO { target, vary } => {
            is_expr_probabilistic(&target.node, probabilistic_fns)
                || vary
                    .iter()
                    .any(|(_, e)| is_expr_probabilistic(&e.node, probabilistic_fns))
        }
    }
}

fn expr_dotted_path(expr: &Expr) -> Option<Vec<&str>> {
    match expr {
        Expr::Ident(s) => Some(vec![s.as_str()]),
        Expr::Field { base, field } => {
            let mut parts = expr_dotted_path(&base.node)?;
            parts.push(field.as_str());
            Some(parts)
        }
        _ => None,
    }
}

fn is_callee_probabilistic(callee: &Expr, probabilistic_fns: &BTreeSet<String>) -> bool {
    match callee {
        Expr::Ident(name) => {
            PROBABILISTIC_BUILTINS.contains(&name.as_str()) || probabilistic_fns.contains(name)
        }
        Expr::Field { field, .. } => {
            if let Some(parts) = expr_dotted_path(callee) {
                let full = parts.join(".");
                if probabilistic_fns.contains(&full) {
                    return true;
                }
                if parts.len() >= 2 {
                    let owner_last = parts[parts.len() - 2];
                    // Distribution namespace builtins only (`std.dist.uniform`, `rand.cbd`, ...).
                    if matches!(owner_last, "rand" | "random" | "prob" | "dist" | "bayes")
                        && PROBABILISTIC_BUILTINS.contains(&field.as_str())
                    {
                        return true;
                    }
                    // Resolve the dotted owner path through the single primitive registry;
                    // randomness is a catalog field (`ViewTrait::RandomizedApi`), never a
                    // method-name fallback. `Util.sample` is therefore not probabilistic.
                    if let Some(info) = lookup_primitive_or_alias(&parts[..parts.len() - 1].join(".")) {
                        if info.views.contains(&ViewTrait::RandomizedApi) {
                            return true;
                        }
                    }
                    // Local dotted callable from the transitive closure.
                    let two_seg = format!("{owner_last}.{}", field.as_str());
                    if probabilistic_fns.contains(&two_seg) {
                        return true;
                    }
                }
            }
            false
        }
        _ => false,
    }
}

struct FnEntry<'a> {
    /// Qualified key: `"f"`, `"Mod.f"`, `"Scheme.m"`, `"Mod.Scheme.m"`.
    qualified: String,
    /// Scope prefix (e.g. `""`, `"Mod"`, `"Scheme"`, `"Mod.Scheme"`).
    scope: String,
    /// Bare function name inside its scope.
    bare: String,
    body: &'a [Spanned<Stmt>],
}

fn collect_all_fns<'a>(
    items: &'a [Spanned<TopDecl>],
    prefix: &[String],
    out: &mut Vec<FnEntry<'a>>,
) {
    let scope = prefix.join(".");
    for item in items {
        match &item.node {
            TopDecl::Fn { name, body, .. } => {
                let qualified = if scope.is_empty() {
                    name.clone()
                } else {
                    format!("{scope}.{name}")
                };
                out.push(FnEntry {
                    qualified,
                    scope: scope.clone(),
                    bare: name.clone(),
                    body,
                });
            }
            TopDecl::Module { name, body, .. } | TopDecl::Scheme { name, body, .. } => {
                let mut child = prefix.to_vec();
                child.push(name.clone());
                collect_all_fns(body, &child, out);
            }
            _ => {}
        }
    }
}

/// Compute the transitive set of probabilistic functions across the entire `SourceFile`.
pub(super) fn compute_probabilistic_fn_closure(ast: &SourceFile) -> BTreeSet<String> {
    let mut fns = Vec::new();
    collect_all_fns(&ast.items, &[], &mut fns);

    let mut prob_qualified: BTreeSet<String> = BTreeSet::new();
    let mut changed = true;
    while changed {
        changed = false;
        for entry in &fns {
            if prob_qualified.contains(&entry.qualified) {
                continue;
            }
            let visible = build_visible_prob_set(&prob_qualified, &entry.scope);
            if is_stmts_probabilistic(entry.body, &visible) {
                prob_qualified.insert(entry.qualified.clone());
                if entry.scope.is_empty() {
                    prob_qualified.insert(entry.bare.clone());
                }
                changed = true;
            }
        }
    }

    prob_qualified
}

/// Build the set of probabilistic function identifiers visible inside `scope`
/// (including unqualified sibling names from `scope` and any enclosing module scopes).
pub(super) fn build_visible_prob_set(prob_qualified: &BTreeSet<String>, scope: &str) -> BTreeSet<String> {
    let mut visible = prob_qualified.clone();
    if scope.is_empty() {
        return visible;
    }
    // Walk `scope` and its ancestor module prefixes so unqualified calls to sibling
    // scheme methods or enclosing module helpers resolve properly.
    let mut cur = scope;
    loop {
        let prefix = format!("{cur}.");
        for q in prob_qualified {
            if let Some(rest) = q.strip_prefix(&prefix) {
                visible.insert(rest.to_string());
            }
        }
        match cur.rfind('.') {
            Some(idx) => cur = &cur[..idx],
            None => break,
        }
    }
    visible
}

use proofoven_syntax::*;
use std::collections::BTreeSet;

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};

use super::imports_and_scope::collect_pattern_bound_names;
use super::schemes_calls_collect::CallCheckScope;
use super::schemes_calls_expr::check_calls_in_expr;

pub(super) fn check_calls_in_proof(
    items: &[Spanned<ProofItem>],
    scope: &CallCheckScope,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for item in items {
        match &item.node {
            ProofItem::Case { body, .. } => check_calls_in_proof(body, scope, diags),
            ProofItem::Game { patches, body, .. } => {
                let mut locals = BTreeSet::new();
                for p in patches {
                    match &p.node {
                        GamePatch::Replace { target, replacement } => {
                            check_calls_in_expr(&target.node, target.span, scope, &locals, diags);
                            check_calls_in_expr(
                                &replacement.node,
                                replacement.span,
                                scope,
                                &locals,
                                diags,
                            );
                        }
                        GamePatch::OnHandler { guard, body, .. } => {
                            let mut hlocals = locals.clone();
                            if let Some(g) = guard {
                                check_calls_in_expr(&g.node, g.span, scope, &hlocals, diags);
                            }
                            check_calls_in_stmts(body, scope, &mut hlocals, diags);
                        }
                        GamePatch::Stmt(s) => {
                            check_calls_in_stmt(s, p.span, scope, &mut locals, diags);
                        }
                    }
                }
                check_calls_in_stmts(body, scope, &mut locals, diags);
            }
            ProofItem::Stmt(s) => {
                let mut locals = BTreeSet::new();
                check_calls_in_stmt(s, item.span, scope, &mut locals, diags);
            }
            _ => {}
        }
    }
}

pub(super) fn check_calls_in_proto_stmts(
    stmts: &[Spanned<ProtoStmt>],
    scope: &CallCheckScope,
    locals: &mut BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for item in stmts {
        match &item.node {
            ProtoStmt::State(fields) => {
                for (fname, e) in fields {
                    check_calls_in_expr(&e.node, e.span, scope, locals, diags);
                    locals.insert(fname.clone());
                }
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                check_calls_in_proto_stmts(body, scope, locals, diags);
            }
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                let mut inner = locals.clone();
                check_calls_in_stmts(body, scope, &mut inner, diags);
            }
            ProtoStmt::SendArrow { msg, .. } => {
                check_calls_in_expr(&msg.node, msg.span, scope, locals, diags);
            }
            ProtoStmt::Stmt(s) => check_calls_in_stmt(s, item.span, scope, locals, diags),
        }
    }
}

pub(super) fn check_calls_in_stmts(
    stmts: &[Spanned<Stmt>],
    scope: &CallCheckScope,
    locals: &mut BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for s in stmts {
        check_calls_in_stmt(&s.node, s.span, scope, locals, diags);
    }
}

pub(super) fn check_calls_in_stmt(
    stmt: &Stmt,
    _span: Span,
    scope: &CallCheckScope,
    locals: &mut BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match stmt {
        Stmt::Assign { pattern, value, .. } => {
            check_calls_in_expr(&value.node, value.span, scope, locals, diags);
            collect_pattern_bound_names(pattern, locals);
        }
        Stmt::Sample { pattern, dist, .. } => {
            check_calls_in_expr(&dist.node, dist.span, scope, locals, diags);
            collect_pattern_bound_names(pattern, locals);
        }
        Stmt::Recv { pattern, source, .. } => {
            check_calls_in_expr(&source.node, source.span, scope, locals, diags);
            collect_pattern_bound_names(pattern, locals);
        }
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            check_calls_in_expr(&cond.node, cond.span, scope, locals, diags);
        }
        Stmt::Print(xs) | Stmt::Log(xs) => {
            for x in xs {
                check_calls_in_expr(&x.node, x.span, scope, locals, diags);
            }
        }
        Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => {
            check_calls_in_expr(&e.node, e.span, scope, locals, diags);
        }
        Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
            check_calls_in_expr(&msg.node, msg.span, scope, locals, diags);
        }
        Stmt::Leak(args) | Stmt::Plot { args } => {
            for a in args {
                check_calls_in_expr(&a.value.node, a.value.span, scope, locals, diags);
            }
        }
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
            check_calls_in_expr(&e.node, e.span, scope, locals, diags);
        }
        Stmt::For { var, iter, body } => {
            check_calls_in_expr(&iter.node, iter.span, scope, locals, diags);
            let mut inner = locals.clone();
            collect_pattern_bound_names(var, &mut inner);
            check_calls_in_stmts(body, scope, &mut inner, diags);
        }
        Stmt::While { cond, expected_iters, body } => {
            check_calls_in_expr(&cond.node, cond.span, scope, locals, diags);
            if let Some(ei) = expected_iters {
                check_calls_in_expr(&ei.node, ei.span, scope, locals, diags);
            }
            let mut inner = locals.clone();
            check_calls_in_stmts(body, scope, &mut inner, diags);
        }
        Stmt::Loop { body } => {
            let mut inner = locals.clone();
            check_calls_in_stmts(body, scope, &mut inner, diags);
        }
        Stmt::If { cond, then_branch, else_branch } => {
            check_calls_in_expr(&cond.node, cond.span, scope, locals, diags);
            let mut then_locals = locals.clone();
            check_calls_in_stmts(then_branch, scope, &mut then_locals, diags);
            if let Some(eb) = else_branch {
                let mut else_locals = locals.clone();
                check_calls_in_stmts(eb, scope, &mut else_locals, diags);
            }
        }
        Stmt::Match { scrutinee, arms } => {
            check_calls_in_expr(&scrutinee.node, scrutinee.span, scope, locals, diags);
            for (pat, body) in arms {
                let mut arm_locals = locals.clone();
                collect_pattern_bound_names(pat, &mut arm_locals);
                check_calls_in_stmts(body, scope, &mut arm_locals, diags);
            }
        }
        Stmt::StepRound { round } => {
            check_calls_in_expr(&round.node, round.span, scope, locals, diags);
        }
        Stmt::Time { expr, iters, .. } => {
            check_calls_in_expr(&expr.node, expr.span, scope, locals, diags);
            if let Some(it) = iters {
                check_calls_in_expr(&it.node, it.span, scope, locals, diags);
            }
        }
        Stmt::BigO { target, vary } => {
            check_calls_in_expr(&target.node, target.span, scope, locals, diags);
            for (_, v) in vary {
                check_calls_in_expr(&v.node, v.span, scope, locals, diags);
            }
        }
        Stmt::Return(None) | Stmt::Break(None) | Stmt::Continue | Stmt::Abort(_) => {}
    }
}

fn stdlib_callee_path(callee: &Expr) -> Option<Vec<String>> {
    match callee {
        Expr::Ident(name) => Some(vec![name.clone()]),
        Expr::Field { base, field } => {
            let mut path = stdlib_callee_path(&base.node)?;
            path.push(field.clone());
            Some(path)
        }
        _ => None,
    }
}

fn lookup_stdlib_arg_order_for_path(
    path: &[String],
) -> Option<&'static crate::stdlib_api::StdlibArgOrderSpec> {
    if path.is_empty() {
        return None;
    }
    let full = path.join(".");
    if let Some(spec) = crate::stdlib_api::lookup_arg_order(&full) {
        return Some(spec);
    }
    if path.len() >= 2 {
        let last_two = format!("{}.{}", path[path.len() - 2], path[path.len() - 1]);
        if let Some(spec) = crate::stdlib_api::lookup_arg_order(&last_two) {
            return Some(spec);
        }
    }
    if path.len() == 1 {
        if let Some(spec) = crate::stdlib_api::lookup_arg_order(&path[0]) {
            return Some(spec);
        }
    }
    if let Some(alias) = crate::stdlib_api::lookup_deprecated_alias_path(&full) {
        if let Some(spec) = crate::stdlib_api::lookup_arg_order(alias.canonical) {
            return Some(spec);
        }
    }
    None
}

fn check_stdlib_named_arity(
    spec: &crate::stdlib_api::StdlibArgOrderSpec,
    args: &[CallArg],
    span: Span,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let mut pos_count = 0usize;
    let mut bound: BTreeSet<&'static str> = BTreeSet::new();
    for a in args {
        if let Some(name) = &a.name {
            let Some(canonical) = crate::stdlib_api::canonical_named_param(spec, name) else {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_ARITY_MISMATCH",
                        OvenVerdict::Raw,
                        a.value.span,
                        format!(
                            "call to `{}` passes unknown named argument `{name}` (expected parameters: [{}])",
                            spec.canonical,
                            spec.params.join(", ")
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!(
                        "Use one of the canonical named arguments for `{}`: [{}].",
                        spec.canonical,
                        spec.params.join(", ")
                    )),
                );
                return;
            };
            if !bound.insert(canonical) {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_ARITY_MISMATCH",
                        OvenVerdict::Raw,
                        a.value.span,
                        format!(
                            "call to `{}` passes a duplicate argument for parameter `{canonical}`",
                            spec.canonical
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!(
                        "Pass `{canonical}` only once to `{}`.",
                        spec.canonical
                    )),
                );
                return;
            }
        } else {
            if pos_count >= spec.params.len() {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_ARITY_MISMATCH",
                        OvenVerdict::Raw,
                        span,
                        format!(
                            "call to `{}` supplies too many positional arguments (expected at most {})",
                            spec.canonical,
                            spec.params.len()
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!(
                        "Pass at most {} argument(s) to `{}`.",
                        spec.params.len(),
                        spec.canonical
                    )),
                );
                return;
            }
            let p = spec.params[pos_count];
            if !bound.insert(p) {
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_TYPE_ARITY_MISMATCH",
                        OvenVerdict::Raw,
                        span,
                        format!(
                            "call to `{}` passes parameter `{p}` both positionally and by name",
                            spec.canonical
                        ),
                    )
                    .with_cause(BurnCause::SyntaxOrTypeError)
                    .with_repair(format!(
                        "Pass `{p}` only once to `{}`.",
                        spec.canonical
                    )),
                );
                return;
            }
            pos_count += 1;
        }
    }
    let missing: Vec<&str> = spec
        .params
        .iter()
        .copied()
        .filter(|p| !bound.contains(p))
        .collect();
    if !missing.is_empty() {
        diags.push(
            DiagnosticEnvelope::error(
                "E_TYPE_ARITY_MISMATCH",
                OvenVerdict::Raw,
                span,
                format!(
                    "call to `{}` is missing required argument(s) [{}]",
                    spec.canonical,
                    missing.join(", ")
                ),
            )
            .with_cause(BurnCause::SyntaxOrTypeError)
            .with_repair(format!(
                "Supply the missing argument(s) [{}] when calling `{}`.",
                missing.join(", "),
                spec.canonical
            )),
        );
    }
}

fn stdlib_callee_is_shadowed(
    path: &[String],
    scope: &CallCheckScope,
    locals: &BTreeSet<String>,
) -> bool {
    if path.is_empty() {
        return false;
    }
    if path.len() == 1 {
        return locals.contains(&path[0]);
    }
    let root = &path[0];
    if scope.containers.contains_key(root) || locals.contains(root) {
        return true;
    }
    if path.len() >= 3
        && scope
            .module_members
            .get(root)
            .is_some_and(|members| members.contains_key(&path[1]))
    {
        return true;
    }
    false
}

pub(super) fn check_stdlib_arg_order_call(
    callee: &Spanned<Expr>,
    args: &[CallArg],
    span: Span,
    scope: &CallCheckScope,
    locals: &BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let Some(path) = stdlib_callee_path(&callee.node) else {
        return;
    };
    if stdlib_callee_is_shadowed(&path, scope, locals) {
        return;
    }
    let Some(spec) = lookup_stdlib_arg_order_for_path(&path) else {
        return;
    };
    let has_positional = args.iter().any(|a| a.name.is_none());
    if spec.mode == crate::stdlib_api::ArgOrderMode::AmbiguousPositional && has_positional {
        let fixit = spec
            .params
            .iter()
            .map(|p| format!("{p} = ..."))
            .collect::<Vec<_>>()
            .join(", ");
        let first_pos_span = args
            .iter()
            .find(|a| a.name.is_none())
            .map(|a| a.value.span)
            .unwrap_or(span);
        diags.push(
            DiagnosticEnvelope::error(
                "E_AMBIGUOUS_ARG_ORDER",
                OvenVerdict::Raw,
                first_pos_span,
                format!(
                    "`{}` positional arguments are ambiguous during the deprecation release; use named arguments",
                    spec.canonical
                ),
            )
            .with_cause(BurnCause::SyntaxOrTypeError)
            .with_repair(format!(
                "Rewrite the call with explicit named arguments: `{}({})` (or run `python3 scripts/codemod_step8b.py --rule arg-order-8b`).",
                spec.canonical, fixit
            )),
        );
        return;
    }
    check_stdlib_named_arity(spec, args, span, diags);
}

pub(super) fn check_stdlib_alias_call(
    callee: &Spanned<Expr>,
    span: Span,
    scope: &CallCheckScope,
    locals: &BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let Some(path) = stdlib_callee_path(&callee.node) else {
        return;
    };
    if stdlib_callee_is_shadowed(&path, scope, locals) {
        return;
    }
    let full = path.join(".");
    let Some(alias) = crate::stdlib_api::lookup_deprecated_alias_path(&full) else {
        return;
    };
    if alias.alias == "diff" && scope.in_protocol {
        return;
    }
    diags.push(
        DiagnosticEnvelope::warning(
            "W_DEPRECATED_ATTR",
            span,
            format!(
                "deprecated stdlib alias `{}` (use `{}`); this alias will be removed in a future release",
                alias.alias, alias.canonical
            ),
        )
        .with_repair(format!(
            "Replace `{}` with `{}`.",
            alias.alias, alias.canonical
        )),
    );
}


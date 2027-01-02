use proofoven_syntax::*;
use std::collections::BTreeSet;

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};

use super::imports_and_scope::collect_pattern_bound_names;

pub(super) fn check_names_in_stmts(
    stmts: &[Spanned<Stmt>],
    globals: &BTreeSet<String>,
    locals: &mut BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    for s in stmts {
        check_names_in_stmt(&s.node, s.span, globals, locals, diags);
    }
}

pub(super) fn check_names_in_stmt(
    stmt: &Stmt,
    span: Span,
    globals: &BTreeSet<String>,
    locals: &mut BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match stmt {
        Stmt::Assign { pattern, value, .. } => {
            check_names_in_expr(&value.node, value.span, globals, locals, diags);
            check_names_in_assign_target(pattern, span, globals, locals, diags);
            collect_pattern_bound_names(pattern, locals);
        }
        Stmt::Sample { pattern, dist, .. } => {
            check_names_in_expr(&dist.node, dist.span, globals, locals, diags);
            check_names_in_assign_target(pattern, span, globals, locals, diags);
            collect_pattern_bound_names(pattern, locals);
        }
        Stmt::Recv {
            pattern, source, ..
        } => {
            check_names_in_expr(&source.node, source.span, globals, locals, diags);
            check_names_in_assign_target(pattern, span, globals, locals, diags);
            collect_pattern_bound_names(pattern, locals);
        }
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            check_names_in_expr(&cond.node, cond.span, globals, locals, diags);
        }
        Stmt::Print(xs) | Stmt::Log(xs) => {
            for x in xs {
                check_names_in_expr(&x.node, x.span, globals, locals, diags);
            }
        }
        Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => {
            check_names_in_expr(&e.node, e.span, globals, locals, diags);
        }
        Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
            check_names_in_expr(&msg.node, msg.span, globals, locals, diags);
        }
        Stmt::Leak(args) | Stmt::Plot { args } => {
            for a in args {
                check_names_in_expr(&a.value.node, a.value.span, globals, locals, diags);
            }
        }
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
            check_names_in_expr(&e.node, e.span, globals, locals, diags);
        }
        Stmt::For { var, iter, body } => {
            check_names_in_expr(&iter.node, iter.span, globals, locals, diags);
            collect_pattern_bound_names(var, locals);
            check_names_in_stmts(body, globals, locals, diags);
        }
        Stmt::While {
            cond,
            expected_iters,
            body,
        } => {
            check_names_in_expr(&cond.node, cond.span, globals, locals, diags);
            if let Some(ei) = expected_iters {
                check_names_in_expr(&ei.node, ei.span, globals, locals, diags);
            }
            check_names_in_stmts(body, globals, locals, diags);
        }
        Stmt::Loop { body } => {
            check_names_in_stmts(body, globals, locals, diags);
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            check_names_in_expr(&cond.node, cond.span, globals, locals, diags);
            let mut then_locals = locals.clone();
            check_names_in_stmts(then_branch, globals, &mut then_locals, diags);
            let mut else_locals = locals.clone();
            if let Some(eb) = else_branch {
                check_names_in_stmts(eb, globals, &mut else_locals, diags);
            }
            // ProofOven uses Python-like function-level variable lifetimes across branches.
            locals.extend(then_locals);
            locals.extend(else_locals);
        }
        Stmt::Match { scrutinee, arms } => {
            check_names_in_expr(&scrutinee.node, scrutinee.span, globals, locals, diags);
            let mut merged = locals.clone();
            for (pat, body) in arms {
                let mut arm_locals = locals.clone();
                check_names_in_match_pattern(pat, globals, &arm_locals, diags);
                collect_pattern_bound_names(pat, &mut arm_locals);
                check_names_in_stmts(body, globals, &mut arm_locals, diags);
                merged.extend(arm_locals);
            }
            *locals = merged;
        }
        Stmt::StepRound { round } => {
            check_names_in_expr(&round.node, round.span, globals, locals, diags);
        }
        Stmt::Time { expr, iters, .. } => {
            check_names_in_expr(&expr.node, expr.span, globals, locals, diags);
            if let Some(it) = iters {
                check_names_in_expr(&it.node, it.span, globals, locals, diags);
            }
        }
        Stmt::BigO { target, vary } => {
            check_names_in_expr(&target.node, target.span, globals, locals, diags);
            for (_, v) in vary {
                check_names_in_expr(&v.node, v.span, globals, locals, diags);
            }
        }
        Stmt::Return(None) | Stmt::Break(None) | Stmt::Continue | Stmt::Abort(_) => {}
    }
}

fn check_names_in_assign_target(
    pat: &Pattern,
    span: Span,
    globals: &BTreeSet<String>,
    locals: &BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match pat {
        Pattern::Index { base, index } => {
            check_ident_in_scope(base, span, globals, locals, diags);
            check_names_in_expr(&index.node, index.span, globals, locals, diags);
        }
        Pattern::Field { base, .. } => {
            check_ident_in_scope(base, span, globals, locals, diags);
        }
        Pattern::Place { root, steps } => {
            check_ident_in_scope(root, span, globals, locals, diags);
            for step in steps {
                if let PlaceStep::Index(index) = step {
                    check_names_in_expr(&index.node, index.span, globals, locals, diags);
                }
            }
        }
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            for p in ps {
                check_names_in_assign_target(p, span, globals, locals, diags);
            }
        }
        _ => {}
    }
}

fn check_names_in_match_pattern(
    pat: &Pattern,
    globals: &BTreeSet<String>,
    locals: &BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match pat {
        Pattern::Literal(e) => {
            check_names_in_expr(&e.node, e.span, globals, locals, diags);
        }
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            for p in ps {
                check_names_in_match_pattern(p, globals, locals, diags);
            }
        }
        _ => {}
    }
}

pub(super) fn check_names_in_expr(
    expr: &Expr,
    span: Span,
    globals: &BTreeSet<String>,
    locals: &BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    match expr {
        Expr::Ident(name) => {
            check_ident_in_scope(name, span, globals, locals, diags);
        }
        Expr::Unary {
            op: UnaryOp::Inv,
            expr: inner,
        } => {
            // Unknown function targets are diagnosed as E_INVERSE_NOT_FOUND by
            // the static inverse resolver, not as plain E_NAME_UNDEFINED.
            if !matches!(&inner.node, Expr::Ident(_) | Expr::Field { .. }) {
                check_names_in_expr(&inner.node, inner.span, globals, locals, diags);
            }
        }
        Expr::Unary { expr: inner, .. }
        | Expr::InlineSample(inner)
        | Expr::Card(inner)
        | Expr::Prob(inner) => {
            check_names_in_expr(&inner.node, inner.span, globals, locals, diags);
        }
        Expr::Binary { lhs, rhs, .. } => {
            check_names_in_expr(&lhs.node, lhs.span, globals, locals, diags);
            check_names_in_expr(&rhs.node, rhs.span, globals, locals, diags);
        }
        Expr::Call {
            callee,
            using,
            args,
        } => {
            check_names_in_expr(&callee.node, callee.span, globals, locals, diags);
            for (_, v) in using {
                check_names_in_expr(&v.node, v.span, globals, locals, diags);
            }
            for a in args {
                check_names_in_expr(&a.value.node, a.value.span, globals, locals, diags);
            }
        }
        Expr::Field { base, .. } => {
            check_names_in_expr(&base.node, base.span, globals, locals, diags);
        }
        Expr::Index { base, index } => {
            check_names_in_expr(&base.node, base.span, globals, locals, diags);
            check_names_in_expr(&index.node, index.span, globals, locals, diags);
        }
        Expr::Slice { base, start, end, .. } => {
            check_names_in_expr(&base.node, base.span, globals, locals, diags);
            if let Some(s) = start {
                check_names_in_expr(&s.node, s.span, globals, locals, diags);
            }
            if let Some(e) = end {
                check_names_in_expr(&e.node, e.span, globals, locals, diags);
            }
        }
        Expr::Range { start, end, .. } => {
            check_names_in_expr(&start.node, start.span, globals, locals, diags);
            check_names_in_expr(&end.node, end.span, globals, locals, diags);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                check_names_in_expr(&x.node, x.span, globals, locals, diags);
            }
        }
        Expr::Map(entries) => {
            for (k, v) in entries {
                // Bare identifier map keys `{ key: val }` are treated as string keys by the evaluator.
                if !matches!(k.node, Expr::Ident(_)) {
                    check_names_in_expr(&k.node, k.span, globals, locals, diags);
                }
                check_names_in_expr(&v.node, v.span, globals, locals, diags);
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
            check_names_in_expr(&iter.node, iter.span, globals, locals, diags);
            let mut inner_locals = locals.clone();
            collect_pattern_bound_names(var, &mut inner_locals);
            if let Some(f) = filter {
                check_names_in_expr(&f.node, f.span, globals, &inner_locals, diags);
            }
            check_names_in_expr(&elem.node, elem.span, globals, &inner_locals, diags);
        }
        Expr::Lambda { params, body } => {
            let mut inner_locals = locals.clone();
            for p in params {
                if let Some(def) = &p.default {
                    check_names_in_expr(&def.node, def.span, globals, &inner_locals, diags);
                }
                inner_locals.insert(p.name.clone());
            }
            match body {
                LambdaBody::Expr(e) => {
                    check_names_in_expr(&e.node, e.span, globals, &inner_locals, diags);
                }
                LambdaBody::Block(stmts) => {
                    check_names_in_stmts(stmts, globals, &mut inner_locals, diags);
                }
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            check_names_in_expr(&cond.node, cond.span, globals, locals, diags);
            check_names_in_expr(&then_expr.node, then_expr.span, globals, locals, diags);
            check_names_in_expr(&else_expr.node, else_expr.span, globals, locals, diags);
        }
        Expr::Realizes { proto, func } => {
            check_names_in_expr(&proto.node, proto.span, globals, locals, diags);
            check_names_in_expr(&func.node, func.span, globals, locals, diags);
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            check_names_in_expr(&construction.node, construction.span, globals, locals, diags);
            check_names_in_expr(&ideal.node, ideal.span, globals, locals, diags);
            if let Some(sim) = simulator {
                check_names_in_expr(&sim.node, sim.span, globals, locals, diags);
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

fn is_dynamic_domain_ident(
    name: &str,
    globals: &BTreeSet<String>,
    locals: &BTreeSet<String>,
) -> bool {
    let rest = match name.strip_prefix("Z_").or_else(|| name.strip_prefix("F_")) {
        Some(r) if !r.is_empty() => r,
        _ => return false,
    };
    rest.bytes().all(|b| b.is_ascii_digit())
        || locals.contains(rest)
        || globals.contains(rest)
}

const FRONTIER_OPT_IN_NAMES: &[&str] = &[
    "TraitorTracing",
    "BroadcastEnc",
    "IPFE",
    "ABE",
    "PuncturedPRF",
    "iO",
    "VDF",
    "TLP",
    "LatticeTLP",
    "PQ_TLP",
    "FROST",
    "AdaptorSig",
    "PathORAM",
];

fn check_ident_in_scope(
    name: &str,
    span: Span,
    globals: &BTreeSet<String>,
    locals: &BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    if locals.contains(name)
        || globals.contains(name)
        || is_dynamic_domain_ident(name, globals, locals)
    {
        return;
    }

    if FRONTIER_OPT_IN_NAMES.contains(&name) {
        diags.push(
            DiagnosticEnvelope::error(
                "E_NAME_UNDEFINED",
                OvenVerdict::Raw,
                span,
                format!(
                    "frontier namespace `{name}` is opt-in and not in the default prelude; import it explicitly"
                ),
            )
            .with_cause(BurnCause::SyntaxOrTypeError)
            .with_repair(format!("Add `import std.adv.{name}` at the top of the file.")),
        );
        return;
    }

    let sug = closest_match_in_sets(name, locals, globals);
    let msg = match &sug {
        Some(s) => format!("undefined identifier '{name}' (did you mean '{s}'?)"),
        None => format!("undefined identifier '{name}'"),
    };
    let mut d = DiagnosticEnvelope::error("E_NAME_UNDEFINED", OvenVerdict::Raw, span, msg)
        .with_cause(BurnCause::SyntaxOrTypeError);
    if let Some(s) = sug {
        d = d.with_repair(format!("Replace '{name}' with '{s}', or declare '{name}' in scope."));
    } else {
        d = d.with_repair(format!(
            "Declare '{name}' before use, fix the spelling, or import it from `std.*`."
        ));
    }
    diags.push(d);
}

fn levenshtein_dist(a: &str, b: &str) -> usize {
    let a_bytes = a.as_bytes();
    let b_bytes = b.as_bytes();
    let m = a_bytes.len();
    let n = b_bytes.len();
    if m == 0 {
        return n;
    }
    if n == 0 {
        return m;
    }
    let mut prev: Vec<usize> = (0..=n).collect();
    let mut curr = vec![0usize; n + 1];
    for i in 1..=m {
        curr[0] = i;
        for j in 1..=n {
            let cost = usize::from(a_bytes[i - 1] != b_bytes[j - 1]);
            curr[j] = (prev[j] + 1)
                .min(curr[j - 1] + 1)
                .min(prev[j - 1] + cost);
        }
        std::mem::swap(&mut prev, &mut curr);
    }
    prev[n]
}

pub(super) fn closest_match_in_slice<'a>(needle: &str, candidates: &[&'a str]) -> Option<&'a str> {
    let needle_low = needle.to_ascii_lowercase();
    let max_dist = if needle.len() >= 6 { 3 } else { 2 };
    let mut best: Option<(usize, &'a str)> = None;
    for &cand in candidates {
        let dist = levenshtein_dist(&needle_low, &cand.to_ascii_lowercase());
        if dist > 0 && dist <= max_dist {
            if best.is_none_or(|(bd, _)| dist < bd) {
                best = Some((dist, cand));
            }
        }
    }
    best.map(|(_, c)| c)
}

fn closest_match_in_sets(
    needle: &str,
    locals: &BTreeSet<String>,
    globals: &BTreeSet<String>,
) -> Option<String> {
    let needle_low = needle.to_ascii_lowercase();
    let max_dist = if needle.len() >= 6 { 3 } else { 2 };
    let mut best: Option<(usize, &str)> = None;
    for cand in locals.iter().chain(globals.iter()) {
        if cand.starts_with("__l0_") || cand == "_" {
            continue;
        }
        let dist = levenshtein_dist(&needle_low, &cand.to_ascii_lowercase());
        if dist > 0 && dist <= max_dist {
            if best.is_none_or(|(bd, _)| dist < bd) {
                best = Some((dist, cand.as_str()));
            }
        }
    }
    best.map(|(_, c)| c.to_string())
}

// ---------------------------------------------------------------------------
// 19. Bidirectional Static Typechecking & Call Arity
//     (J.7-3, CHK-01, DCL-25, DCL-28, G12: E_TYPE_MISMATCH, E_TYPE_ARITY_MISMATCH)
// ---------------------------------------------------------------------------


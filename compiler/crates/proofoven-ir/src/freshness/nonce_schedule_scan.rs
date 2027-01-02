use super::nonce_schedule::{callee_matches_cand, check_calls_in_stmts, CandidateFn};
use super::sinks::select_nonce_arg_expr;
use proofoven_syntax::{Expr, LambdaBody, Pattern, PlaceStep, Stmt};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn scan_pattern_calls_cand(pat: &Pattern, cand: &CandidateFn<'_>) -> bool {
    match pat {
        Pattern::Index { index, .. } => expr_calls_cand(&index.node, cand),
        Pattern::Place { steps, .. } => steps.iter().any(|st| match st {
            PlaceStep::Index(e) => expr_calls_cand(&e.node, cand),
            PlaceStep::Field(_) => false,
        }),
        Pattern::Literal(e) => expr_calls_cand(&e.node, cand),
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            ps.iter().any(|p| scan_pattern_calls_cand(p, cand))
        }
        _ => false,
    }
}

pub(super) fn expr_calls_cand(expr: &Expr, cand: &CandidateFn<'_>) -> bool {
    match expr {
        Expr::Call {
            callee,
            using,
            args,
        } => {
            callee_matches_cand(&callee.node, cand)
                || expr_calls_cand(&callee.node, cand)
                || using.iter().any(|(_, e)| expr_calls_cand(&e.node, cand))
                || args.iter().any(|a| expr_calls_cand(&a.value.node, cand))
        }
        Expr::Unary { expr: inner, .. }
        | Expr::InlineSample(inner)
        | Expr::Card(inner)
        | Expr::Prob(inner)
        | Expr::Field { base: inner, .. } => expr_calls_cand(&inner.node, cand),
        Expr::Binary { lhs, rhs, .. }
        | Expr::Index {
            base: lhs,
            index: rhs,
        }
        | Expr::Range {
            start: lhs,
            end: rhs,
            ..
        } => expr_calls_cand(&lhs.node, cand) || expr_calls_cand(&rhs.node, cand),
        Expr::Slice {
            base, start, end, ..
        } => {
            expr_calls_cand(&base.node, cand)
                || start.as_ref().is_some_and(|s| expr_calls_cand(&s.node, cand))
                || end.as_ref().is_some_and(|e| expr_calls_cand(&e.node, cand))
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            xs.iter().any(|x| expr_calls_cand(&x.node, cand))
        }
        Expr::Map(es) => es
            .iter()
            .any(|(k, v)| expr_calls_cand(&k.node, cand) || expr_calls_cand(&v.node, cand)),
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
            scan_pattern_calls_cand(var, cand)
                || expr_calls_cand(&iter.node, cand)
                || expr_calls_cand(&elem.node, cand)
                || filter.as_ref().is_some_and(|f| expr_calls_cand(&f.node, cand))
        }
        Expr::Lambda { body, .. } => match body {
            LambdaBody::Expr(e) => expr_calls_cand(&e.node, cand),
            LambdaBody::Block(stmts) => {
                let mut calls = 0usize;
                let mut ok = true;
                check_calls_in_stmts(stmts, cand, 1, &mut calls, &mut ok);
                !ok || calls > 0
            }
        },
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            expr_calls_cand(&cond.node, cand)
                || expr_calls_cand(&then_expr.node, cand)
                || expr_calls_cand(&else_expr.node, cand)
        }
        Expr::Realizes { proto, func } => {
            expr_calls_cand(&proto.node, cand) || expr_calls_cand(&func.node, cand)
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            expr_calls_cand(&construction.node, cand)
                || expr_calls_cand(&ideal.node, cand)
                || simulator
                    .as_ref()
                    .is_some_and(|s| expr_calls_cand(&s.node, cand))
        }
        _ => false,
    }
}

pub(super) fn scan_derived_pattern(
    pat: &Pattern,
    derived: &BTreeSet<String>,
    loop_depth: usize,
    nonce_uses: &mut BTreeMap<String, usize>,
    escaped: &mut bool,
) {
    match pat {
        Pattern::Index { index, .. } => {
            scan_derived_expr(&index.node, derived, loop_depth, nonce_uses, escaped)
        }
        Pattern::Place { steps, .. } => {
            for st in steps {
                if let PlaceStep::Index(e) = st {
                    scan_derived_expr(&e.node, derived, loop_depth, nonce_uses, escaped);
                }
            }
        }
        Pattern::Literal(e) => {
            scan_derived_expr(&e.node, derived, loop_depth, nonce_uses, escaped)
        }
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            for p in ps {
                scan_derived_pattern(p, derived, loop_depth, nonce_uses, escaped);
            }
        }
        _ => {}
    }
}

pub(super) fn scan_derived_uses(
    stmt: &Stmt,
    derived: &BTreeSet<String>,
    loop_depth: usize,
    nonce_uses: &mut BTreeMap<String, usize>,
    escaped: &mut bool,
) {
    if *escaped {
        return;
    }
    match stmt {
        Stmt::Assign {
            pattern, value, ..
        } => {
            scan_derived_pattern(pattern, derived, loop_depth, nonce_uses, escaped);
            scan_derived_expr(&value.node, derived, loop_depth, nonce_uses, escaped);
        }
        Stmt::Sample { pattern, dist, .. } => {
            scan_derived_pattern(pattern, derived, loop_depth, nonce_uses, escaped);
            scan_derived_expr(&dist.node, derived, loop_depth, nonce_uses, escaped);
        }
        Stmt::Recv {
            pattern, source, ..
        } => {
            scan_derived_pattern(pattern, derived, loop_depth, nonce_uses, escaped);
            scan_derived_expr(&source.node, derived, loop_depth, nonce_uses, escaped);
        }
        Stmt::Output(e)
        | Stmt::Yield(e)
        | Stmt::Expr(e)
        | Stmt::Return(Some(e))
        | Stmt::Break(Some(e))
        | Stmt::StepRound { round: e } => {
            scan_derived_expr(&e.node, derived, loop_depth, nonce_uses, escaped)
        }
        Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
            scan_derived_expr(&msg.node, derived, loop_depth, nonce_uses, escaped)
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            scan_derived_expr(&cond.node, derived, loop_depth, nonce_uses, escaped);
            for s in then_branch {
                scan_derived_uses(&s.node, derived, loop_depth, nonce_uses, escaped);
            }
            if let Some(eb) = else_branch {
                for s in eb {
                    scan_derived_uses(&s.node, derived, loop_depth, nonce_uses, escaped);
                }
            }
        }
        Stmt::For {
            var, iter, body, ..
        } => {
            scan_derived_pattern(var, derived, loop_depth, nonce_uses, escaped);
            scan_derived_expr(&iter.node, derived, loop_depth, nonce_uses, escaped);
            for s in body {
                scan_derived_uses(&s.node, derived, loop_depth + 1, nonce_uses, escaped);
            }
        }
        Stmt::While {
            cond,
            expected_iters,
            body,
        } => {
            scan_derived_expr(&cond.node, derived, loop_depth, nonce_uses, escaped);
            if let Some(it) = expected_iters {
                scan_derived_expr(&it.node, derived, loop_depth, nonce_uses, escaped);
            }
            for s in body {
                scan_derived_uses(&s.node, derived, loop_depth + 1, nonce_uses, escaped);
            }
        }
        Stmt::Loop { body } => {
            for s in body {
                scan_derived_uses(&s.node, derived, loop_depth + 1, nonce_uses, escaped);
            }
        }
        Stmt::Match { scrutinee, arms } => {
            scan_derived_expr(&scrutinee.node, derived, loop_depth, nonce_uses, escaped);
            for (pat, body) in arms {
                scan_derived_pattern(pat, derived, loop_depth, nonce_uses, escaped);
                for s in body {
                    scan_derived_uses(&s.node, derived, loop_depth, nonce_uses, escaped);
                }
            }
        }
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            scan_derived_expr(&cond.node, derived, loop_depth, nonce_uses, escaped);
        }
        Stmt::Print(xs) | Stmt::Log(xs) => {
            for x in xs {
                scan_derived_expr(&x.node, derived, loop_depth, nonce_uses, escaped);
            }
        }
        Stmt::Leak(args) | Stmt::Plot { args } => {
            for a in args {
                scan_derived_expr(&a.value.node, derived, loop_depth, nonce_uses, escaped);
            }
        }
        Stmt::Time { expr, iters, .. } => {
            scan_derived_expr(&expr.node, derived, loop_depth, nonce_uses, escaped);
            if let Some(it) = iters {
                scan_derived_expr(&it.node, derived, loop_depth, nonce_uses, escaped);
            }
        }
        Stmt::BigO { target, vary } => {
            scan_derived_expr(&target.node, derived, loop_depth, nonce_uses, escaped);
            for (_, e) in vary {
                scan_derived_expr(&e.node, derived, loop_depth, nonce_uses, escaped);
            }
        }
        _ => {}
    }
}

fn scan_derived_expr(
    expr: &Expr,
    derived: &BTreeSet<String>,
    loop_depth: usize,
    nonce_uses: &mut BTreeMap<String, usize>,
    escaped: &mut bool,
) {
    if *escaped {
        return;
    }
    match expr {
        Expr::Ident(id) if derived.contains(id) => {
            *escaped = true;
        }
        Expr::Call {
            callee,
            using,
            args,
        } => {
            let nonce_arg_opt = select_nonce_arg_expr(&callee.node, args).map(|(sp, _)| sp);
            scan_derived_expr(&callee.node, derived, loop_depth, nonce_uses, escaped);
            for (_, e) in using {
                scan_derived_expr(&e.node, derived, loop_depth, nonce_uses, escaped);
            }
            for a in args {
                let is_nonce_slot = nonce_arg_opt.is_some_and(|sp| std::ptr::eq(sp, &a.value));
                if is_nonce_slot {
                    if let Expr::Ident(id) = &a.value.node {
                        if derived.contains(id) {
                            if loop_depth > 0 {
                                *escaped = true;
                                return;
                            }
                            *nonce_uses.entry(id.clone()).or_default() += 1;
                            continue;
                        }
                    }
                }
                scan_derived_expr(&a.value.node, derived, loop_depth, nonce_uses, escaped);
            }
        }
        Expr::Unary { expr: inner, .. }
        | Expr::InlineSample(inner)
        | Expr::Card(inner)
        | Expr::Prob(inner)
        | Expr::Field { base: inner, .. } => {
            scan_derived_expr(&inner.node, derived, loop_depth, nonce_uses, escaped)
        }
        Expr::Binary { lhs, rhs, .. }
        | Expr::Index {
            base: lhs,
            index: rhs,
        }
        | Expr::Range {
            start: lhs,
            end: rhs,
            ..
        } => {
            scan_derived_expr(&lhs.node, derived, loop_depth, nonce_uses, escaped);
            scan_derived_expr(&rhs.node, derived, loop_depth, nonce_uses, escaped);
        }
        Expr::Slice {
            base, start, end, ..
        } => {
            scan_derived_expr(&base.node, derived, loop_depth, nonce_uses, escaped);
            if let Some(s) = start {
                scan_derived_expr(&s.node, derived, loop_depth, nonce_uses, escaped);
            }
            if let Some(e) = end {
                scan_derived_expr(&e.node, derived, loop_depth, nonce_uses, escaped);
            }
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                scan_derived_expr(&x.node, derived, loop_depth, nonce_uses, escaped);
            }
        }
        Expr::Map(es) => {
            for (k, v) in es {
                scan_derived_expr(&k.node, derived, loop_depth, nonce_uses, escaped);
                scan_derived_expr(&v.node, derived, loop_depth, nonce_uses, escaped);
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
            scan_derived_pattern(var, derived, loop_depth, nonce_uses, escaped);
            scan_derived_expr(&iter.node, derived, loop_depth, nonce_uses, escaped);
            scan_derived_expr(&elem.node, derived, loop_depth + 1, nonce_uses, escaped);
            if let Some(f) = filter {
                scan_derived_expr(&f.node, derived, loop_depth + 1, nonce_uses, escaped);
            }
        }
        Expr::Lambda { body, .. } => match body {
            LambdaBody::Expr(e) => {
                scan_derived_expr(&e.node, derived, loop_depth + 1, nonce_uses, escaped)
            }
            LambdaBody::Block(stmts) => {
                for s in stmts {
                    scan_derived_uses(&s.node, derived, loop_depth + 1, nonce_uses, escaped);
                }
            }
        },
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            scan_derived_expr(&cond.node, derived, loop_depth, nonce_uses, escaped);
            scan_derived_expr(&then_expr.node, derived, loop_depth, nonce_uses, escaped);
            scan_derived_expr(&else_expr.node, derived, loop_depth, nonce_uses, escaped);
        }
        Expr::Realizes { proto, func } => {
            scan_derived_expr(&proto.node, derived, loop_depth, nonce_uses, escaped);
            scan_derived_expr(&func.node, derived, loop_depth, nonce_uses, escaped);
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            scan_derived_expr(&construction.node, derived, loop_depth, nonce_uses, escaped);
            scan_derived_expr(&ideal.node, derived, loop_depth, nonce_uses, escaped);
            if let Some(s) = simulator {
                scan_derived_expr(&s.node, derived, loop_depth, nonce_uses, escaped);
            }
        }
        _ => {}
    }
}

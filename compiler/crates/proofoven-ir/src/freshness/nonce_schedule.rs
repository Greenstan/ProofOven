use super::consts::const_literal_key;
use super::nonce_schedule_decls::check_calls_in_decls;
use super::nonce_schedule_scan::{expr_calls_cand, scan_derived_uses, scan_pattern_calls_cand};
use super::sinks::is_xor_bytes_call;
use proofoven_syntax::{BinOp, Expr, Pattern, Spanned, Stmt, TopDecl};
use std::collections::{BTreeMap, BTreeSet};

/// Pre-scanned RFC 8446 §5.3 per-record derived nonce schedules (`AUD-IR-03`, `w6_13`).
///
/// Structurally identifies helper functions whose sampled base value `s <-$ ...` is XORed
/// solely with distinct formal parameters in a returned tuple/list, AND where every call site
/// in the compilation unit supplies pairwise-distinct constant literals outside loops and
/// passes every returned derived value **exactly once** exclusively into `UniqueNonce`
/// (`nonce`/`iv`) slots outside loops. Zero identifier-name heuristics are used.
#[derive(Debug, Default)]
pub(super) struct NonceScheduleInfo {
    /// Qualified helper function names paired with the local sample variable names exempted.
    pub(super) verified_fn_samples: BTreeSet<(String, String)>,
}

pub(super) struct CandidateFn<'a> {
    pub(super) qualified: String,
    pub(super) short_name: String,
    pub(super) params: &'a [proofoven_syntax::Param],
    pub(super) sample_var: String,
    /// Parameter index used in each tuple/list element of the returned expression.
    pub(super) elem_param_indices: Vec<usize>,
}

pub(super) fn analyze_nonce_schedules(items: &[Spanned<TopDecl>]) -> NonceScheduleInfo {
    let mut candidates = Vec::new();
    collect_candidates(items, &[], &mut candidates);
    if candidates.is_empty() {
        return NonceScheduleInfo::default();
    }

    let mut info = NonceScheduleInfo::default();
    for cand in &candidates {
        let mut call_count = 0usize;
        let mut ok = true;
        check_calls_in_decls(items, cand, &mut call_count, &mut ok);
        if ok && call_count > 0 {
            info.verified_fn_samples
                .insert((cand.qualified.clone(), cand.sample_var.clone()));
        }
    }
    info
}

fn collect_candidates<'a>(
    items: &'a [Spanned<TopDecl>],
    prefix: &[String],
    out: &mut Vec<CandidateFn<'a>>,
) {
    for item in items {
        match &item.node {
            TopDecl::Module { name, body, .. }
            | TopDecl::Scheme { name, body, .. }
            | TopDecl::Algebra { name, body, .. } => {
                let mut child = prefix.to_vec();
                child.push(name.clone());
                collect_candidates(body, &child, out);
            }
            TopDecl::Fn {
                name, params, body, ..
            } => {
                let qualified = if prefix.is_empty() {
                    name.clone()
                } else {
                    format!("{}.{name}", prefix.join("."))
                };
                if let Some((sample_var, elem_param_indices)) =
                    match_schedule_fn_body(params, body)
                {
                    out.push(CandidateFn {
                        qualified,
                        short_name: name.clone(),
                        params,
                        sample_var,
                        elem_param_indices,
                    });
                }
            }
            _ => {}
        }
    }
}

fn match_schedule_fn_body(
    params: &[proofoven_syntax::Param],
    body: &[Spanned<Stmt>],
) -> Option<(String, Vec<usize>)> {
    if body.len() != 2 {
        return None;
    }
    let sample_var = match &body[0].node {
        Stmt::Sample {
            pattern: Pattern::Ident(name),
            ..
        } => name.clone(),
        _ => return None,
    };
    let ret_elems = match &body[1].node {
        Stmt::Return(Some(ret_expr)) => match &ret_expr.node {
            Expr::Tuple(xs) | Expr::List(xs) if xs.len() >= 2 => xs,
            _ => return None,
        },
        _ => return None,
    };
    let mut param_indices = Vec::with_capacity(ret_elems.len());
    let mut seen = BTreeSet::new();
    for el in ret_elems {
        let pidx = match_xor_sample_with_param(&el.node, &sample_var, params)?;
        if !seen.insert(pidx) {
            return None;
        }
        param_indices.push(pidx);
    }
    Some((sample_var, param_indices))
}

fn match_xor_sample_with_param(
    expr: &Expr,
    sample_var: &str,
    params: &[proofoven_syntax::Param],
) -> Option<usize> {
    let (lhs, rhs) = match expr {
        Expr::Call { callee, args, .. } if is_xor_bytes_call(&callee.node) && args.len() == 2 => {
            (&args[0].value.node, &args[1].value.node)
        }
        Expr::Binary {
            op: BinOp::Xor,
            lhs,
            rhs,
        } => (&lhs.node, &rhs.node),
        _ => return None,
    };
    let other = match (lhs, rhs) {
        (Expr::Ident(a), b) if a == sample_var => b,
        (a, Expr::Ident(b)) if b == sample_var => a,
        _ => return None,
    };
    let Expr::Ident(pname) = other else {
        return None;
    };
    params.iter().position(|p| p.name == *pname)
}

pub(super) fn callee_matches_cand(callee: &Expr, cand: &CandidateFn<'_>) -> bool {
    match callee {
        Expr::Ident(name) => name == &cand.short_name || name == &cand.qualified,
        Expr::Field { .. } => {
            let mut segs = Vec::new();
            let mut cur = callee;
            loop {
                match cur {
                    Expr::Ident(s) => {
                        segs.push(s.as_str());
                        break;
                    }
                    Expr::Field { base, field } => {
                        segs.push(field.as_str());
                        cur = &base.node;
                    }
                    _ => return false,
                }
            }
            segs.reverse();
            let joined = segs.join(".");
            joined == cand.qualified || joined.ends_with(&format!(".{}", cand.qualified))
        }
        _ => false,
    }
}

pub(super) fn check_calls_in_stmts(
    stmts: &[Spanned<Stmt>],
    cand: &CandidateFn<'_>,
    loop_depth: usize,
    call_count: &mut usize,
    ok: &mut bool,
) {
    for (idx, s) in stmts.iter().enumerate() {
        if !*ok {
            return;
        }
        match &s.node {
            Stmt::Assign {
                pattern, value, ..
            } => {
                if scan_pattern_calls_cand(pattern, cand) {
                    *ok = false;
                    return;
                }
                if let Expr::Call {
                    callee, using, args,
                } = &value.node
                {
                    if callee_matches_cand(&callee.node, cand) {
                        if loop_depth > 0
                            || using.iter().any(|(_, e)| expr_calls_cand(&e.node, cand))
                        {
                            *ok = false;
                            return;
                        }
                        *call_count += 1;
                        let mut seen_consts = BTreeSet::new();
                        for &pidx in &cand.elem_param_indices {
                            let param_name = cand.params.get(pidx).map(|p| p.name.as_str());
                            let arg_opt = args
                                .iter()
                                .find(|a| a.name.is_some() && a.name.as_deref() == param_name)
                                .or_else(|| args.get(pidx));
                            let Some(arg) = arg_opt else {
                                *ok = false;
                                return;
                            };
                            let Some(ck) = const_literal_key(&arg.value.node) else {
                                *ok = false;
                                return;
                            };
                            if !seen_consts.insert(ck) {
                                *ok = false;
                                return;
                            }
                        }
                        let Pattern::Tuple(pats) = pattern else {
                            *ok = false;
                            return;
                        };
                        if pats.len() != cand.elem_param_indices.len() {
                            *ok = false;
                            return;
                        }
                        let mut derived_vars = BTreeSet::new();
                        for p in pats {
                            let Pattern::Ident(v) = p else {
                                *ok = false;
                                return;
                            };
                            if !derived_vars.insert(v.clone()) {
                                *ok = false;
                                return;
                            }
                        }
                        // Every derived var must be consumed **exactly once** in a nonce/IV slot outside loops.
                        let mut nonce_uses: BTreeMap<String, usize> = BTreeMap::new();
                        let mut escaped = false;
                        for rest in &stmts[idx + 1..] {
                            scan_derived_uses(
                                &rest.node,
                                &derived_vars,
                                loop_depth,
                                &mut nonce_uses,
                                &mut escaped,
                            );
                        }
                        if escaped || derived_vars.iter().any(|v| nonce_uses.get(v) != Some(&1)) {
                            *ok = false;
                            return;
                        }
                        continue;
                    }
                }
                if expr_calls_cand(&value.node, cand) {
                    *ok = false;
                    return;
                }
            }
            Stmt::Sample { pattern, dist, .. } => {
                if scan_pattern_calls_cand(pattern, cand) || expr_calls_cand(&dist.node, cand) {
                    *ok = false;
                    return;
                }
            }
            Stmt::Recv {
                pattern, source, ..
            } => {
                if scan_pattern_calls_cand(pattern, cand) || expr_calls_cand(&source.node, cand) {
                    *ok = false;
                    return;
                }
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                if expr_calls_cand(&cond.node, cand) {
                    *ok = false;
                    return;
                }
                check_calls_in_stmts(then_branch, cand, loop_depth, call_count, ok);
                if let Some(eb) = else_branch {
                    check_calls_in_stmts(eb, cand, loop_depth, call_count, ok);
                }
            }
            Stmt::For {
                var, iter, body, ..
            } => {
                if scan_pattern_calls_cand(var, cand) || expr_calls_cand(&iter.node, cand) {
                    *ok = false;
                    return;
                }
                check_calls_in_stmts(body, cand, loop_depth + 1, call_count, ok);
            }
            Stmt::While {
                cond,
                expected_iters,
                body,
            } => {
                if expr_calls_cand(&cond.node, cand)
                    || expected_iters
                        .as_ref()
                        .is_some_and(|e| expr_calls_cand(&e.node, cand))
                {
                    *ok = false;
                    return;
                }
                check_calls_in_stmts(body, cand, loop_depth + 1, call_count, ok);
            }
            Stmt::Loop { body } => {
                check_calls_in_stmts(body, cand, loop_depth + 1, call_count, ok)
            }
            Stmt::Match { scrutinee, arms } => {
                if expr_calls_cand(&scrutinee.node, cand) {
                    *ok = false;
                    return;
                }
                for (pat, b) in arms {
                    if scan_pattern_calls_cand(pat, cand) {
                        *ok = false;
                        return;
                    }
                    check_calls_in_stmts(b, cand, loop_depth, call_count, ok);
                }
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                if expr_calls_cand(&cond.node, cand) {
                    *ok = false;
                }
            }
            Stmt::Print(xs) | Stmt::Log(xs) => {
                if xs.iter().any(|x| expr_calls_cand(&x.node, cand)) {
                    *ok = false;
                }
            }
            Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
                if expr_calls_cand(&msg.node, cand) {
                    *ok = false;
                }
            }
            Stmt::Leak(args) | Stmt::Plot { args } => {
                if args.iter().any(|a| expr_calls_cand(&a.value.node, cand)) {
                    *ok = false;
                }
            }
            Stmt::Time { expr, iters, .. } => {
                if expr_calls_cand(&expr.node, cand)
                    || iters.as_ref().is_some_and(|i| expr_calls_cand(&i.node, cand))
                {
                    *ok = false;
                }
            }
            Stmt::BigO { target, vary } => {
                if expr_calls_cand(&target.node, cand)
                    || vary.iter().any(|(_, e)| expr_calls_cand(&e.node, cand))
                {
                    *ok = false;
                }
            }
            Stmt::StepRound { round } => {
                if expr_calls_cand(&round.node, cand) {
                    *ok = false;
                }
            }
            Stmt::Output(e)
            | Stmt::Yield(e)
            | Stmt::Expr(e)
            | Stmt::Return(Some(e))
            | Stmt::Break(Some(e)) => {
                if expr_calls_cand(&e.node, cand) {
                    *ok = false;
                }
            }
            _ => {}
        }
    }
}

//! Inter-procedural constraint and range-bound inference for user-defined helper functions.

use super::ast_utils::{callee_name, collect_expr_refs};
use super::circuit_exprs::{is_constraint_expr, split_conjuncts, unwrap_constraint_call};
use super::fp_eval::substitute_expr_locals;
use super::range_helpers::{
    eval_loop_trips, extract_upper_bound_expr, intersect_bound_maps, record_tighter_bound,
    LoopTrips,
};
use super::witness_synth::{eval_const_bool, is_tautology_constraint};
use num_bigint::BigInt;
use proofoven_syntax::*;
use std::collections::{BTreeMap, BTreeSet};

fn collect_fn_constrained_indices(
    body: &[Spanned<Stmt>],
    param_indices: &BTreeMap<&str, usize>,
    user_fns: &BTreeMap<String, (Vec<String>, &[Spanned<Stmt>])>,
    prime: &BigInt,
    local_exprs: &mut BTreeMap<String, Expr>,
    out: &mut BTreeSet<usize>,
) {
    let check_expr = |e: &Expr, locals: &BTreeMap<String, Expr>, acc: &mut BTreeSet<usize>| {
        let mut conjuncts = Vec::new();
        split_conjuncts(unwrap_constraint_call(e, user_fns), &mut conjuncts);
        for c in conjuncts {
            let inlined = substitute_expr_locals(c, locals, 16);
            if matches!(inlined, Expr::Bool(_)) || is_tautology_constraint(&inlined, prime) {
                continue;
            }
            if let Expr::Call { callee, args, .. } = &inlined {
                let cname = callee_name(&callee.node).to_ascii_lowercase();
                if let Some((fparams, fbody)) = user_fns.get(&cname) {
                    if fparams.len() == args.len() {
                        let cidxs = user_fn_constrained_param_indices(fparams, fbody, prime, user_fns);
                        for ci in cidxs {
                            if let Some(arg) = args.get(ci) {
                                let mut arefs = BTreeSet::new();
                                collect_expr_refs(&arg.value.node, &mut arefs);
                                for r in arefs {
                                    if let Some(&idx) = param_indices.get(r.as_str()) {
                                        acc.insert(idx);
                                    }
                                }
                            }
                        }
                        continue;
                    }
                }
            }
            let mut refs = BTreeSet::new();
            collect_expr_refs(&inlined, &mut refs);
            for r in refs {
                if let Some(&idx) = param_indices.get(r.as_str()) {
                    acc.insert(idx);
                }
            }
        }
    };

    for s in body {
        match &s.node {
            Stmt::Assign {
                pattern: Pattern::Ident(var),
                value,
                ..
            } => {
                if !param_indices.contains_key(var.as_str()) {
                    local_exprs.insert(var.clone(), value.node.clone());
                }
            }
            Stmt::Assert { cond, .. } | Stmt::Verify { cond, .. } => {
                check_expr(&cond.node, local_exprs, out);
            }
            Stmt::Expr(e) if is_constraint_expr(&e.node) => {
                check_expr(&e.node, local_exprs, out);
            }
            Stmt::Return(Some(e)) => {
                if is_constraint_expr(&e.node) {
                    check_expr(&e.node, local_exprs, out);
                }
                break;
            }
            Stmt::Return(None) | Stmt::Break(_) | Stmt::Continue | Stmt::Abort(_) => {
                break;
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let inlined_cond = substitute_expr_locals(&cond.node, local_exprs, 8);
                match eval_const_bool(&inlined_cond, prime) {
                    Some(true) => {
                        collect_fn_constrained_indices(
                            then_branch,
                            param_indices,
                            user_fns,
                            prime,
                            local_exprs,
                            out,
                        );
                    }
                    Some(false) => {
                        if let Some(eb) = else_branch {
                            collect_fn_constrained_indices(
                                eb,
                                param_indices,
                                user_fns,
                                prime,
                                local_exprs,
                                out,
                            );
                        }
                    }
                    None => {
                        if let Some(eb) = else_branch {
                            let mut t_locals = local_exprs.clone();
                            let mut t_out = BTreeSet::new();
                            collect_fn_constrained_indices(
                                then_branch,
                                param_indices,
                                user_fns,
                                prime,
                                &mut t_locals,
                                &mut t_out,
                            );
                            let mut e_locals = local_exprs.clone();
                            let mut e_out = BTreeSet::new();
                            collect_fn_constrained_indices(
                                eb,
                                param_indices,
                                user_fns,
                                prime,
                                &mut e_locals,
                                &mut e_out,
                            );
                            out.extend(t_out.intersection(&e_out).copied());
                        }
                    }
                }
            }
            Stmt::For { body: lbody, .. }
            | Stmt::While { body: lbody, .. }
            | Stmt::Loop { body: lbody } => {
                match eval_loop_trips(&s.node, local_exprs, prime) {
                    LoopTrips::Zero => {}
                    LoopTrips::AtLeastOne => {
                        collect_fn_constrained_indices(
                            lbody,
                            param_indices,
                            user_fns,
                            prime,
                            local_exprs,
                            out,
                        );
                    }
                    LoopTrips::Unknown => {
                        // Loop might execute 0 times; do not claim body constraints are guaranteed.
                    }
                }
            }
            Stmt::Match { arms, .. } => {
                let has_catch_all = arms
                    .iter()
                    .any(|(pat, _)| matches!(pat, Pattern::Wildcard | Pattern::Ident(_)));
                if has_catch_all && !arms.is_empty() {
                    let mut intersected: Option<BTreeSet<usize>> = None;
                    for (_, arm_body) in arms {
                        let mut a_locals = local_exprs.clone();
                        let mut a_out = BTreeSet::new();
                        collect_fn_constrained_indices(
                            arm_body,
                            param_indices,
                            user_fns,
                            prime,
                            &mut a_locals,
                            &mut a_out,
                        );
                        intersected = Some(match intersected {
                            Some(prev) => prev.intersection(&a_out).copied().collect(),
                            None => a_out,
                        });
                    }
                    if let Some(inter) = intersected {
                        out.extend(inter);
                    }
                }
            }
            _ => {}
        }
    }
}

/// Non-recursively return the 0-based formal parameter indices that receive a
/// non-tautological constraint guaranteed on ALL paths through `body`.
pub(super) fn user_fn_constrained_param_indices(
    params: &[String],
    body: &[Spanned<Stmt>],
    prime: &BigInt,
    user_fns: &BTreeMap<String, (Vec<String>, &[Spanned<Stmt>])>,
) -> BTreeSet<usize> {
    let param_indices: BTreeMap<&str, usize> = params
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_str(), i))
        .collect();
    let mut local_exprs = BTreeMap::new();
    let mut out = BTreeSet::new();
    if !param_indices.is_empty() {
        collect_fn_constrained_indices(
            body,
            &param_indices,
            user_fns,
            prime,
            &mut local_exprs,
            &mut out,
        );
    }
    out
}

fn collect_fn_range_bounds(
    body: &[Spanned<Stmt>],
    param_indices: &BTreeMap<&str, usize>,
    user_fns: &BTreeMap<String, (Vec<String>, &[Spanned<Stmt>])>,
    prime: &BigInt,
    explicit_prime: bool,
    local_exprs: &mut BTreeMap<String, Expr>,
    out: &mut BTreeMap<usize, BigInt>,
) {
    let check_expr = |e: &Expr, locals: &BTreeMap<String, Expr>, acc: &mut BTreeMap<usize, BigInt>| {
        let mut conjuncts = Vec::new();
        split_conjuncts(unwrap_constraint_call(e, user_fns), &mut conjuncts);
        for c in conjuncts {
            let inlined = substitute_expr_locals(c, locals, 16);
            if matches!(inlined, Expr::Bool(_)) {
                continue;
            }
            if let Some((var, Some(excl_upper))) =
                extract_upper_bound_expr(&inlined, prime, explicit_prime)
            {
                if let Some(&idx) = param_indices.get(var.as_str()) {
                    record_tighter_bound(acc, idx, excl_upper);
                }
            }
        }
    };

    for s in body {
        match &s.node {
            Stmt::Assign {
                pattern: Pattern::Ident(var),
                value,
                ..
            } => {
                if !param_indices.contains_key(var.as_str()) {
                    local_exprs.insert(var.clone(), value.node.clone());
                }
            }
            Stmt::Assert { cond, .. } | Stmt::Verify { cond, .. } => {
                check_expr(&cond.node, local_exprs, out);
            }
            Stmt::Expr(e) if is_constraint_expr(&e.node) => {
                check_expr(&e.node, local_exprs, out);
            }
            Stmt::Return(Some(e)) => {
                if is_constraint_expr(&e.node) {
                    check_expr(&e.node, local_exprs, out);
                }
                break;
            }
            Stmt::Return(None) | Stmt::Break(_) | Stmt::Continue | Stmt::Abort(_) => {
                break;
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let inlined_cond = substitute_expr_locals(&cond.node, local_exprs, 8);
                match eval_const_bool(&inlined_cond, prime) {
                    Some(true) => {
                        collect_fn_range_bounds(
                            then_branch,
                            param_indices,
                            user_fns,
                            prime,
                            explicit_prime,
                            local_exprs,
                            out,
                        );
                    }
                    Some(false) => {
                        if let Some(eb) = else_branch {
                            collect_fn_range_bounds(
                                eb,
                                param_indices,
                                user_fns,
                                prime,
                                explicit_prime,
                                local_exprs,
                                out,
                            );
                        }
                    }
                    None => {
                        if let Some(eb) = else_branch {
                            let mut t_locals = local_exprs.clone();
                            let mut t_out = out.clone();
                            collect_fn_range_bounds(
                                then_branch,
                                param_indices,
                                user_fns,
                                prime,
                                explicit_prime,
                                &mut t_locals,
                                &mut t_out,
                            );
                            let mut e_locals = local_exprs.clone();
                            let mut e_out = out.clone();
                            collect_fn_range_bounds(
                                eb,
                                param_indices,
                                user_fns,
                                prime,
                                explicit_prime,
                                &mut e_locals,
                                &mut e_out,
                            );
                            *out = intersect_bound_maps(&t_out, &e_out);
                        }
                    }
                }
            }
            Stmt::For { body: lbody, .. }
            | Stmt::While { body: lbody, .. }
            | Stmt::Loop { body: lbody } => {
                match eval_loop_trips(&s.node, local_exprs, prime) {
                    LoopTrips::Zero => {}
                    LoopTrips::AtLeastOne => {
                        collect_fn_range_bounds(
                            lbody,
                            param_indices,
                            user_fns,
                            prime,
                            explicit_prime,
                            local_exprs,
                            out,
                        );
                    }
                    LoopTrips::Unknown => {}
                }
            }
            Stmt::Match { arms, .. } => {
                let has_catch_all = arms
                    .iter()
                    .any(|(pat, _)| matches!(pat, Pattern::Wildcard | Pattern::Ident(_)));
                if has_catch_all && !arms.is_empty() {
                    let mut intersected: Option<BTreeMap<usize, BigInt>> = None;
                    for (_, arm_body) in arms {
                        let mut a_locals = local_exprs.clone();
                        let mut a_out = out.clone();
                        collect_fn_range_bounds(
                            arm_body,
                            param_indices,
                            user_fns,
                            prime,
                            explicit_prime,
                            &mut a_locals,
                            &mut a_out,
                        );
                        intersected = Some(match intersected {
                            Some(prev) => intersect_bound_maps(&prev, &a_out),
                            None => a_out,
                        });
                    }
                    if let Some(inter) = intersected {
                        *out = inter;
                    }
                }
            }
            _ => {}
        }
    }
}

/// Non-recursively return, for each 0-based formal parameter index that receives a
/// non-vacuous *upper* bound guaranteed on ALL paths through `body`, its tightest
/// proven exclusive upper bound `param < excl_upper`.
pub(super) fn user_fn_range_bounded_param_indices(
    params: &[String],
    body: &[Spanned<Stmt>],
    prime: &BigInt,
    explicit_prime: bool,
    user_fns: &BTreeMap<String, (Vec<String>, &[Spanned<Stmt>])>,
) -> BTreeMap<usize, BigInt> {
    let param_indices: BTreeMap<&str, usize> = params
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_str(), i))
        .collect();
    let mut local_exprs = BTreeMap::new();
    let mut out = BTreeMap::new();
    if !param_indices.is_empty() {
        collect_fn_range_bounds(
            body,
            &param_indices,
            user_fns,
            prime,
            explicit_prime,
            &mut local_exprs,
            &mut out,
        );
    }
    out
}

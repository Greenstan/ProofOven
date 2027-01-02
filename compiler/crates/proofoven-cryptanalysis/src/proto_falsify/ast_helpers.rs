use crate::witness::{AccessModel, AttackGoal, AttackWitness};
use num_bigint::BigInt;
use proofoven_ir::{BurnCause, DiagnosticEnvelope};
use proofoven_syntax::{
    BinOp, Expr, LambdaBody, Param, Pattern, ProtoStmt, Span, Spanned, Stmt, TopDecl, TypeExpr,
    UnaryOp,
};
use std::collections::{BTreeMap, BTreeSet};

// ---------------------------------------------------------------------------
// 1. Structural protocol detectors (replay, ZKP verification, Frozen Heart,
//    nonce reuse).  All findings here are *suspected* static findings emitted
//    as `W_HEURISTIC_FINDING` warnings; they never burn a verdict.
// ---------------------------------------------------------------------------

/// Build a suspected static-finding witness (`W_HEURISTIC_FINDING`).
///
/// Spec 16 D5 / AT-08: static detectors must never produce `🔥 BURNT`; only a
/// concretely re-executed witness may do that.  The witness keeps its detector
/// ID for JSON/UI consumers but carries a warning diagnostic.
#[allow(clippy::too_many_arguments)]
pub(super) fn make_heuristic_witness(
    attack_id: &str,
    attack_class: &str,
    target_name: &str,
    span: Span,
    summary: String,
    trace_steps: Vec<String>,
    goal: AttackGoal,
    access_model: AccessModel,
    repairs: Vec<String>,
) -> AttackWitness {
    let message = format!(
        "[{attack_id}] {summary} (suspected by static analysis; not re-executed)"
    );
    let mut diag = DiagnosticEnvelope::warning("W_HEURISTIC_FINDING", span, message)
        .with_cause(BurnCause::AttackWitness);
    diag.witness_artifact = Some(attack_id.to_string());
    for tip in &repairs {
        diag = diag.with_repair(tip.clone());
    }
    AttackWitness {
        attack_id: attack_id.to_string(),
        attack_class: attack_class.to_string(),
        target_name: target_name.to_string(),
        summary,
        reexecuted_verified: false,
        trace_steps,
        recovered_secret: None,
        observed_advantage: None,
        claimed_bound: None,
        goal: Some(goal),
        access_model: Some(access_model),
        queries: None,
        data_bytes: None,
        repair_recipe: repairs,
        diagnostic: diag,
    }
}


// ---------------------------------------------------------------------------
// Arithmetic & AST Helpers
// ---------------------------------------------------------------------------

pub(super) fn mod_inv_bigint(a: &BigInt, modulus: &BigInt) -> Option<BigInt> {
    use num_integer::Integer;
    use num_traits::{One, Zero};
    if *modulus <= BigInt::zero() {
        return None;
    }
    let a_norm = a.mod_floor(modulus);
    let eg = a_norm.extended_gcd(modulus);
    if !eg.gcd.is_one() {
        return None;
    }
    Some(eg.x.mod_floor(modulus))
}

fn expr_dotted_path(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Ident(s) => Some(s.clone()),
        Expr::Field { base, field } => {
            let mut prefix = expr_dotted_path(&base.node)?;
            prefix.push('.');
            prefix.push_str(field);
            Some(prefix)
        }
        _ => None,
    }
}

fn field_dotted_path(base: &Expr, field: &str) -> Option<String> {
    let mut prefix = expr_dotted_path(base)?;
    prefix.push('.');
    prefix.push_str(field);
    Some(prefix)
}

fn is_local_unverified_field_call(
    base: &Expr,
    field: &str,
    local_fns: &BTreeSet<String>,
) -> bool {
    if let Some(dotted) = field_dotted_path(base, field) {
        if local_fns.contains(&dotted) {
            return true;
        }
        let suffix = format!(".{dotted}");
        if local_fns.iter().any(|k| k.ends_with(&suffix)) {
            return true;
        }
    }
    false
}

fn callee_ends_with_threshold_exp(expr: &Expr) -> bool {
    expr_dotted_path(expr).is_some_and(|p| {
        matches!(
            p.as_str(),
            "ThresholdExp" | "ElGamal.ThresholdExp" | "std.elgamal.ThresholdExp"
        ) || p.ends_with(".ElGamal.ThresholdExp")
    })
}

fn expr_is_threshold_exp_ctor(expr: &Expr) -> bool {
    match expr {
        Expr::Call { callee, .. } => callee_ends_with_threshold_exp(&callee.node),
        _ => false,
    }
}

fn type_is_threshold_exp(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named { path, .. } => path.last().is_some_and(|seg| seg == "ThresholdExp"),
        _ => false,
    }
}

fn expr_is_threshold_receiver(expr: &Expr, threshold_receivers: &BTreeSet<String>) -> bool {
    match expr {
        Expr::Ident(s) => threshold_receivers.contains(s.as_str()) || s == "ThresholdExp",
        Expr::Field { .. } => expr_dotted_path(expr).is_some_and(|p| {
            threshold_receivers.contains(&p)
                || matches!(
                    p.as_str(),
                    "ThresholdExp" | "ElGamal.ThresholdExp" | "std.elgamal.ThresholdExp"
                )
                || p.ends_with(".ElGamal.ThresholdExp")
        }),
        Expr::Call { callee, .. } => callee_ends_with_threshold_exp(&callee.node),
        _ => false,
    }
}

/// Collect receivers known to originate from `ThresholdExp` (parameters typed with
/// `ThresholdExp`, variables assigned from calls whose callee ends in `ThresholdExp`,
/// plus the literal `"ThresholdExp"`).
pub(super) fn collect_threshold_receivers(
    params: &[Param],
    body: &[Spanned<ProtoStmt>],
) -> BTreeSet<String> {
    fn scan_stmt(stmt: &Stmt, out: &mut BTreeSet<String>) {
        match stmt {
            Stmt::Assign { pattern, ty, value } => {
                if ty.as_ref().is_some_and(type_is_threshold_exp)
                    || expr_is_threshold_exp_ctor(&value.node)
                {
                    let mut names = Vec::new();
                    collect_pattern_idents(pattern, &mut names);
                    out.extend(names);
                }
            }
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                for s in then_branch {
                    scan_stmt(&s.node, out);
                }
                if let Some(eb) = else_branch {
                    for s in eb {
                        scan_stmt(&s.node, out);
                    }
                }
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                for s in body {
                    scan_stmt(&s.node, out);
                }
            }
            Stmt::Match { arms, .. } => {
                for (_, body) in arms {
                    for s in body {
                        scan_stmt(&s.node, out);
                    }
                }
            }
            _ => {}
        }
    }

    fn scan_proto(stmts: &[Spanned<ProtoStmt>], out: &mut BTreeSet<String>) {
        for item in stmts {
            match &item.node {
                ProtoStmt::State(fields) => {
                    for (name, expr) in fields {
                        if expr_is_threshold_exp_ctor(&expr.node) {
                            out.insert(name.clone());
                        }
                    }
                }
                ProtoStmt::ManualRound { body, .. }
                | ProtoStmt::LoopRound { body, .. }
                | ProtoStmt::Phase { body, .. } => scan_proto(body, out),
                ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                    for s in body {
                        scan_stmt(&s.node, out);
                    }
                }
                ProtoStmt::Stmt(s) => scan_stmt(s, out),
                ProtoStmt::SendArrow { .. } => {}
            }
        }
    }

    let mut out = BTreeSet::new();
    out.insert("ThresholdExp".to_string());
    for param in params {
        if param.ty.as_ref().is_some_and(type_is_threshold_exp)
            || param
                .default
                .as_ref()
                .is_some_and(|e| expr_is_threshold_exp_ctor(&e.node))
        {
            out.insert(param.name.clone());
        }
    }
    scan_proto(body, &mut out);
    out
}

pub(super) fn is_ignored_verify_callee(
    callee: &Expr,
    local_fns: &BTreeSet<String>,
    threshold_receivers: &BTreeSet<String>,
) -> bool {
    match callee {
        Expr::Ident(s) => {
            s == "verify_partial_dec"
                || (matches!(s.as_str(), "verify" | "zkpVfy" | "zkp_vfy")
                    && local_fns.contains(s.as_str()))
        }
        Expr::Field { base, field } => {
            is_local_unverified_field_call(&base.node, field, local_fns)
                || (field == "verify_partial_dec"
                    && !expr_is_threshold_receiver(&base.node, threshold_receivers))
        }
        _ => false,
    }
}

pub(super) fn expr_calls_verify_excluding_local_fns(
    expr: &Expr,
    local_fns: &BTreeSet<String>,
    threshold_receivers: &BTreeSet<String>,
) -> bool {
    match expr {
        Expr::Call { callee, args, .. } => {
            let is_verify_call = match &callee.node {
                Expr::Ident(s) => {
                    matches!(s.as_str(), "verify" | "zkpVfy" | "zkp_vfy")
                        && !local_fns.contains(s.as_str())
                }
                Expr::Field { base, field } => {
                    if is_local_unverified_field_call(&base.node, field, local_fns) {
                        false
                    } else if field == "verify_partial_dec" {
                        expr_is_threshold_receiver(&base.node, threshold_receivers)
                    } else {
                        matches!(field.as_str(), "verify" | "zkpVfy" | "zkp_vfy")
                    }
                }
                _ => false,
            };
            if is_verify_call {
                return true;
            }
            expr_calls_verify_excluding_local_fns(&callee.node, local_fns, threshold_receivers)
                || args.iter().any(|a| {
                    expr_calls_verify_excluding_local_fns(
                        &a.value.node,
                        local_fns,
                        threshold_receivers,
                    )
                })
        }
        Expr::Unary { expr, .. } => {
            expr_calls_verify_excluding_local_fns(&expr.node, local_fns, threshold_receivers)
        }
        Expr::Binary { lhs, rhs, .. } => {
            expr_calls_verify_excluding_local_fns(&lhs.node, local_fns, threshold_receivers)
                || expr_calls_verify_excluding_local_fns(&rhs.node, local_fns, threshold_receivers)
        }
        _ => false,
    }
}

struct VerifyResolveCtx<'a> {
    prefix: &'a [String],
    all_local_names: &'a BTreeSet<String>,
    calls_real_verify: &'a BTreeSet<String>,
}

impl VerifyResolveCtx<'_> {
    fn resolve(&self, target: &str) -> Option<bool> {
        for len in (0..=self.prefix.len()).rev() {
            let cand = if len == 0 {
                target.to_string()
            } else {
                format!("{}.{target}", self.prefix[..len].join("."))
            };
            if self.all_local_names.contains(&cand) {
                return Some(self.calls_real_verify.contains(&cand));
            }
        }
        if target.contains('.') {
            let suffix = format!(".{target}");
            let mut found = false;
            let mut all_real = true;
            for k in self.all_local_names {
                if k.ends_with(&suffix) {
                    found = true;
                    if !self.calls_real_verify.contains(k) {
                        all_real = false;
                        break;
                    }
                }
            }
            if found {
                return Some(all_real);
            }
        }
        None
    }
}

fn expr_calls_real_verify(expr: &Expr, ctx: &VerifyResolveCtx<'_>) -> bool {
    match expr {
        Expr::Call { callee, args, .. } => {
            let is_real = match &callee.node {
                Expr::Ident(s) => match ctx.resolve(s) {
                    Some(real) => real,
                    None => matches!(s.as_str(), "verify" | "zkpVfy" | "zkp_vfy"),
                },
                Expr::Field { base, field } => {
                    let resolved = field_dotted_path(&base.node, field)
                        .and_then(|dotted| ctx.resolve(&dotted));
                    match resolved {
                        Some(real) => real,
                        None => matches!(
                            field.as_str(),
                            "verify" | "verify_partial_dec" | "zkpVfy" | "zkp_vfy"
                        ),
                    }
                }
                _ => false,
            };
            is_real
                || expr_calls_real_verify(&callee.node, ctx)
                || args.iter().any(|a| expr_calls_real_verify(&a.value.node, ctx))
        }
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => expr_calls_real_verify(&expr.node, ctx),
        Expr::Binary { lhs, rhs, .. } => {
            expr_calls_real_verify(&lhs.node, ctx) || expr_calls_real_verify(&rhs.node, ctx)
        }
        Expr::Field { base, .. } => expr_calls_real_verify(&base.node, ctx),
        Expr::Index { base, index } => {
            expr_calls_real_verify(&base.node, ctx) || expr_calls_real_verify(&index.node, ctx)
        }
        Expr::Slice {
            base, start, end, ..
        } => {
            expr_calls_real_verify(&base.node, ctx)
                || start.as_ref().is_some_and(|e| expr_calls_real_verify(&e.node, ctx))
                || end.as_ref().is_some_and(|e| expr_calls_real_verify(&e.node, ctx))
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            xs.iter().any(|x| expr_calls_real_verify(&x.node, ctx))
        }
        Expr::Map(pairs) => pairs.iter().any(|(k, v)| {
            expr_calls_real_verify(&k.node, ctx) || expr_calls_real_verify(&v.node, ctx)
        }),
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            expr_calls_real_verify(&cond.node, ctx)
                || expr_calls_real_verify(&then_expr.node, ctx)
                || expr_calls_real_verify(&else_expr.node, ctx)
        }
        Expr::Lambda {
            body: LambdaBody::Expr(e),
            ..
        } => expr_calls_real_verify(&e.node, ctx),
        Expr::Lambda {
            body: LambdaBody::Block(ss),
            ..
        } => ss.iter().any(|s| stmt_calls_real_verify(&s.node, ctx)),
        _ => false,
    }
}

fn stmt_calls_real_verify(stmt: &Stmt, ctx: &VerifyResolveCtx<'_>) -> bool {
    match stmt {
        Stmt::Assign { value, .. } => expr_calls_real_verify(&value.node, ctx),
        Stmt::Sample { dist, .. } => expr_calls_real_verify(&dist.node, ctx),
        Stmt::Recv { source, .. } => expr_calls_real_verify(&source.node, ctx),
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            expr_calls_real_verify(&cond.node, ctx)
        }
        Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => expr_calls_real_verify(&e.node, ctx),
        Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
            expr_calls_real_verify(&msg.node, ctx)
        }
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => expr_calls_real_verify(&e.node, ctx),
        Stmt::Leak(args) => args.iter().any(|a| expr_calls_real_verify(&a.value.node, ctx)),
        Stmt::For { iter, body, .. } => {
            expr_calls_real_verify(&iter.node, ctx)
                || body.iter().any(|s| stmt_calls_real_verify(&s.node, ctx))
        }
        Stmt::While { cond, body, .. } => {
            expr_calls_real_verify(&cond.node, ctx)
                || body.iter().any(|s| stmt_calls_real_verify(&s.node, ctx))
        }
        Stmt::Loop { body } => body.iter().any(|s| stmt_calls_real_verify(&s.node, ctx)),
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_calls_real_verify(&cond.node, ctx)
                || then_branch.iter().any(|s| stmt_calls_real_verify(&s.node, ctx))
                || else_branch
                    .as_ref()
                    .is_some_and(|eb| eb.iter().any(|s| stmt_calls_real_verify(&s.node, ctx)))
        }
        Stmt::Match { scrutinee, arms } => {
            expr_calls_real_verify(&scrutinee.node, ctx)
                || arms
                    .iter()
                    .any(|(_, body)| body.iter().any(|s| stmt_calls_real_verify(&s.node, ctx)))
        }
        _ => false,
    }
}

fn collect_fn_bodies_from_slice<'a>(
    decls: &'a [Spanned<TopDecl>],
    prefix: &[String],
    out: &mut BTreeMap<String, (Vec<String>, Vec<&'a [Spanned<Stmt>]>)>,
) {
    for decl in decls {
        collect_fn_body_one(decl, prefix, out);
    }
}

fn collect_fn_body_one<'a>(
    decl: &'a Spanned<TopDecl>,
    prefix: &[String],
    out: &mut BTreeMap<String, (Vec<String>, Vec<&'a [Spanned<Stmt>]>)>,
) {
    match &decl.node {
        TopDecl::Fn { name, body, .. } => {
            let qname = if prefix.is_empty() {
                name.clone()
            } else {
                format!("{}.{name}", prefix.join("."))
            };
            let entry = out
                .entry(qname)
                .or_insert_with(|| (prefix.to_vec(), Vec::new()));
            entry.1.push(body.as_slice());
        }
        TopDecl::Module { name, body, .. } | TopDecl::Scheme { name, body, .. } => {
            let mut next = prefix.to_vec();
            next.push(name.clone());
            collect_fn_bodies_from_slice(body.as_slice(), &next, out);
        }
        TopDecl::Impl { path, body, .. } => {
            let mut next = prefix.to_vec();
            next.extend(path.iter().cloned());
            collect_fn_bodies_from_slice(body.as_slice(), &next, out);
        }
        _ => {}
    }
}

/// Collect local user-defined `TopDecl::Fn` names (including module-, scheme-,
/// and impl-qualified dotted names) whose bodies do not transitively invoke a
/// non-local primitive verifier (computed via fixpoint).
pub(super) fn collect_local_unverified_verify_fns(decls: &[&Spanned<TopDecl>]) -> BTreeSet<String> {
    let mut fn_bodies: BTreeMap<String, (Vec<String>, Vec<&[Spanned<Stmt>]>)> = BTreeMap::new();
    for decl in decls {
        collect_fn_body_one(decl, &[], &mut fn_bodies);
    }
    let all_local_names: BTreeSet<String> = fn_bodies.keys().cloned().collect();
    let mut calls_real_verify: BTreeSet<String> = BTreeSet::new();
    loop {
        let mut changed = false;
        for (name, (prefix, bodies)) in &fn_bodies {
            if calls_real_verify.contains(name) {
                continue;
            }
            let ctx = VerifyResolveCtx {
                prefix: prefix.as_slice(),
                all_local_names: &all_local_names,
                calls_real_verify: &calls_real_verify,
            };
            if !bodies.is_empty()
                && bodies
                    .iter()
                    .all(|body| body.iter().any(|s| stmt_calls_real_verify(&s.node, &ctx)))
            {
                calls_real_verify.insert(name.clone());
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    all_local_names
        .difference(&calls_real_verify)
        .cloned()
        .collect()
}

pub(super) fn collect_pattern_idents(pat: &Pattern, out: &mut Vec<String>) {
    match pat {
        Pattern::Ident(s) => out.push(s.clone()),
        Pattern::Tuple(xs) | Pattern::Constructor { args: xs, .. } => {
            for x in xs {
                collect_pattern_idents(x, out);
            }
        }
        Pattern::Index { base, .. }
        | Pattern::Field { base, .. }
        | Pattern::Place { root: base, .. } => out.push(base.clone()),
        Pattern::Wildcard | Pattern::Literal(_) => {}
    }
}

pub(super) fn collect_stmt_all_idents(stmt: &Stmt, out: &mut BTreeSet<String>) {
    match stmt {
        Stmt::Assign { pattern, value, .. } => {
            let mut ps = Vec::new();
            collect_pattern_idents(pattern, &mut ps);
            out.extend(ps);
            collect_expr_idents(&value.node, out);
        }
        Stmt::Sample { pattern, dist, .. } => {
            let mut ps = Vec::new();
            collect_pattern_idents(pattern, &mut ps);
            out.extend(ps);
            collect_expr_idents(&dist.node, out);
        }
        Stmt::Recv { pattern, source, .. } => {
            let mut ps = Vec::new();
            collect_pattern_idents(pattern, &mut ps);
            out.extend(ps);
            collect_expr_idents(&source.node, out);
        }
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            collect_expr_idents(&cond.node, out);
        }
        Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => collect_expr_idents(&e.node, out),
        Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => collect_expr_idents(&msg.node, out),
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => collect_expr_idents(&e.node, out),
        Stmt::Leak(args) => {
            for a in args {
                collect_expr_idents(&a.value.node, out);
            }
        }
        Stmt::For { var, iter, body } => {
            let mut ps = Vec::new();
            collect_pattern_idents(var, &mut ps);
            out.extend(ps);
            collect_expr_idents(&iter.node, out);
            for s in body {
                collect_stmt_all_idents(&s.node, out);
            }
        }
        Stmt::While { cond, expected_iters, body } => {
            collect_expr_idents(&cond.node, out);
            if let Some(ei) = expected_iters {
                collect_expr_idents(&ei.node, out);
            }
            for s in body {
                collect_stmt_all_idents(&s.node, out);
            }
        }
        Stmt::Loop { body } => {
            for s in body {
                collect_stmt_all_idents(&s.node, out);
            }
        }
        Stmt::If { cond, then_branch, else_branch } => {
            collect_expr_idents(&cond.node, out);
            for s in then_branch {
                collect_stmt_all_idents(&s.node, out);
            }
            if let Some(eb) = else_branch {
                for s in eb {
                    collect_stmt_all_idents(&s.node, out);
                }
            }
        }
        Stmt::Match { scrutinee, arms } => {
            collect_expr_idents(&scrutinee.node, out);
            for (_, body) in arms {
                for s in body {
                    collect_stmt_all_idents(&s.node, out);
                }
            }
        }
        _ => {}
    }
}

pub(super) fn collect_expr_idents(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(s) => {
            out.insert(s.clone());
        }
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => collect_expr_idents(&expr.node, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_expr_idents(&lhs.node, out);
            collect_expr_idents(&rhs.node, out);
        }
        Expr::Call { callee, using, args } => {
            collect_expr_idents(&callee.node, out);
            for (_, e) in using {
                collect_expr_idents(&e.node, out);
            }
            for a in args {
                collect_expr_idents(&a.value.node, out);
            }
        }
        Expr::Field { base, .. } => collect_expr_idents(&base.node, out),
        Expr::Index { base, index } => {
            collect_expr_idents(&base.node, out);
            collect_expr_idents(&index.node, out);
        }
        Expr::Slice {
            base, start, end, ..
        } => {
            collect_expr_idents(&base.node, out);
            if let Some(s) = start {
                collect_expr_idents(&s.node, out);
            }
            if let Some(e) = end {
                collect_expr_idents(&e.node, out);
            }
        }
        Expr::Range { start, end, .. } => {
            collect_expr_idents(&start.node, out);
            collect_expr_idents(&end.node, out);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_expr_idents(&x.node, out);
            }
        }
        Expr::Map(pairs) => {
            for (k, v) in pairs {
                collect_expr_idents(&k.node, out);
                collect_expr_idents(&v.node, out);
            }
        }
        Expr::ListComp { elem, iter, filter, .. }
        | Expr::SetComp { elem, iter, filter, .. } => {
            collect_expr_idents(&elem.node, out);
            collect_expr_idents(&iter.node, out);
            if let Some(f) = filter {
                collect_expr_idents(&f.node, out);
            }
        }
        Expr::Lambda { body: LambdaBody::Expr(e), .. } => collect_expr_idents(&e.node, out),
        Expr::Lambda { body: LambdaBody::Block(ss), .. } => {
            for s in ss {
                collect_stmt_all_idents(&s.node, out);
            }
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            collect_expr_idents(&cond.node, out);
            collect_expr_idents(&then_expr.node, out);
            collect_expr_idents(&else_expr.node, out);
        }
        Expr::Realizes { proto, func } => {
            collect_expr_idents(&proto.node, out);
            collect_expr_idents(&func.node, out);
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            collect_expr_idents(&construction.node, out);
            collect_expr_idents(&ideal.node, out);
            if let Some(sim) = simulator {
                collect_expr_idents(&sim.node, out);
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

pub(crate) fn format_expr_compact(expr: &Expr) -> String {
    match expr {
        Expr::Int(n) => n.to_string(),
        Expr::BigInt(s) => s.clone(),
        Expr::Float(f) => f.to_string(),
        Expr::Bool(b) => b.to_string(),
        Expr::Str(s) => format!("\"{s}\""),
        Expr::Bits { raw, width } => match width {
            Some(w) => format!("{raw}:{w}"),
            None => raw.clone(),
        },
        Expr::HexBytes(bs) => proofoven_syntax::fmt::format_hex_bytes(bs),
        Expr::Ident(s) => s.clone(),
        Expr::Unary { op, expr } => match op {
            UnaryOp::Inv => format!("{}^-1", format_expr_compact(&expr.node)),
            UnaryOp::Neg => format!("-{}", format_expr_compact(&expr.node)),
            UnaryOp::BitNot => format!("~{}", format_expr_compact(&expr.node)),
            UnaryOp::Not => format!("not {}", format_expr_compact(&expr.node)),
        },
        Expr::Binary { op, lhs, rhs } => {
            let s = match op {
                BinOp::Pow => "^",
                BinOp::Mul => "*",
                BinOp::Div => "/",
                BinOp::Mod => "%",
                BinOp::ClMul => "clmul",
                BinOp::Add => "+",
                BinOp::Sub => "-",
                BinOp::RotL => "<<<",
                BinOp::RotR => ">>>",
                BinOp::Shl => "<<",
                BinOp::Shr => ">>",
                BinOp::Concat => "||",
                BinOp::Inter => "inter",
                BinOp::Union => "union",
                BinOp::BitAnd => "&",
                BinOp::Xor => "xor",
                BinOp::BitOr => "|",
                BinOp::Eq => "==",
                BinOp::Ne => "!=",
                BinOp::Lt => "<",
                BinOp::Le => "<=",
                BinOp::Gt => ">",
                BinOp::Ge => ">=",
                BinOp::In => "in",
                BinOp::Indist => "~=",
                BinOp::IndistComp => "~=_c",
                BinOp::IndistStat => "~=_s",
                BinOp::IndistPerf => "===",
                BinOp::IsNotion => "is",
                BinOp::And => "and",
                BinOp::Or => "or",
                BinOp::Implies => "==>",
                BinOp::Iff => "<==>",
                BinOp::Tensor => "tensor",
                BinOp::After => "after",
            };
            format!("{} {s} {}", format_expr_compact(&lhs.node), format_expr_compact(&rhs.node))
        }
        Expr::Call { callee, args, .. } => {
            let xs: Vec<String> = args
                .iter()
                .map(|a| format_expr_compact(&a.value.node))
                .collect();
            format!("{}({})", format_expr_compact(&callee.node), xs.join(", "))
        }
        Expr::Field { base, field } => format!("{}.{field}", format_expr_compact(&base.node)),
        Expr::Index { base, index } => {
            format!("{}[{}]", format_expr_compact(&base.node), format_expr_compact(&index.node))
        }
        Expr::Tuple(xs) => {
            let s: Vec<String> = xs.iter().map(|x| format_expr_compact(&x.node)).collect();
            format!("({})", s.join(", "))
        }
        Expr::List(xs) => {
            let s: Vec<String> = xs.iter().map(|x| format_expr_compact(&x.node)).collect();
            format!("[{}]", s.join(", "))
        }
        Expr::Set(xs) => {
            let s: Vec<String> = xs.iter().map(|x| format_expr_compact(&x.node)).collect();
            format!("{{{}}}", s.join(", "))
        }
        Expr::Card(e) => format!("|{}|", format_expr_compact(&e.node)),
        Expr::Prob(e) => format!("Pr[{}]", format_expr_compact(&e.node)),
        Expr::InlineSample(e) => format!("<-$ {}", format_expr_compact(&e.node)),
        Expr::ListComp { elem, iter, .. } => {
            format!("[{} | _ in {}]", format_expr_compact(&elem.node), format_expr_compact(&iter.node))
        }
        Expr::SetComp { elem, iter, .. } => {
            format!("{{{} | _ in {}}}", format_expr_compact(&elem.node), format_expr_compact(&iter.node))
        }
        Expr::Range { start, end, inclusive } => {
            let sep = if *inclusive { "..=" } else { ".." };
            format!("{}{sep}{}", format_expr_compact(&start.node), format_expr_compact(&end.node))
        }
        _ => "<expr>".to_string(),
    }
}


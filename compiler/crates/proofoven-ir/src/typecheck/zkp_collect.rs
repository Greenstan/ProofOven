use proofoven_syntax::*;
use std::collections::BTreeSet;

use crate::lower::{
    collect_expr_idents, collect_pattern_idents, expr_contains_verify_call_excluding_local_fns,
    expr_dotted_path, is_local_fake_dotted,
};

struct LocalFnDef<'a> {
    qualified: String,
    bare: &'a str,
    is_top_level: bool,
    body: &'a [Spanned<Stmt>],
}

fn collect_local_fn_defs<'a>(
    items: &'a [Spanned<TopDecl>],
    prefix: &[String],
    out: &mut Vec<LocalFnDef<'a>>,
) {
    for decl in items {
        match &decl.node {
            TopDecl::Fn { name, body, .. } => {
                let qualified = if prefix.is_empty() {
                    name.clone()
                } else {
                    format!("{}.{name}", prefix.join("."))
                };
                out.push(LocalFnDef {
                    qualified,
                    bare: name.as_str(),
                    is_top_level: prefix.is_empty(),
                    body: body.as_slice(),
                });
            }
            TopDecl::Module { name, body, .. }
            | TopDecl::Scheme { name, body, .. }
            | TopDecl::Algebra { name, body, .. } => {
                let mut child = prefix.to_vec();
                child.push(name.clone());
                collect_local_fn_defs(body, &child, out);
            }
            TopDecl::Impl { path, body, .. } => {
                let mut child = prefix.to_vec();
                child.extend(path.iter().cloned());
                collect_local_fn_defs(body, &child, out);
            }
            TopDecl::Assumption { games, .. } => collect_local_fn_defs(games, prefix, out),
            TopDecl::Reduction { methods, .. } => collect_local_fn_defs(methods, prefix, out),
            _ => {}
        }
    }
}

/// Collect local user-defined `TopDecl::Fn` names (bare top-level and dotted qualified
/// names inside `module`/`scheme`/`impl`/`algebra`) whose bodies do NOT transitively
/// call a real non-local verifier (fixed point over `real_wrappers`).
pub(super) fn collect_non_verifying_local_fns(items: &[Spanned<TopDecl>]) -> BTreeSet<String> {
    let mut local_fns: Vec<LocalFnDef<'_>> = Vec::new();
    collect_local_fn_defs(items, &[], &mut local_fns);
    if local_fns.is_empty() {
        return BTreeSet::new();
    }
    let all_qualified: BTreeSet<String> = local_fns.iter().map(|f| f.qualified.clone()).collect();
    let mut real_wrappers: BTreeSet<String> = BTreeSet::new();
    let mut changed = true;
    while changed {
        changed = false;
        let excluded: BTreeSet<String> = all_qualified
            .difference(&real_wrappers)
            .cloned()
            .collect();
        for def in &local_fns {
            if !real_wrappers.contains(&def.qualified)
                && stmts_call_real_verifier(def.body, &excluded, &real_wrappers)
            {
                real_wrappers.insert(def.qualified.clone());
                changed = true;
            }
        }
    }
    let top_level_real: BTreeSet<&str> = local_fns
        .iter()
        .filter(|d| d.is_top_level && real_wrappers.contains(&d.qualified))
        .map(|d| d.bare)
        .collect();
    let mut fake: BTreeSet<String> = all_qualified
        .difference(&real_wrappers)
        .cloned()
        .collect();
    for def in &local_fns {
        if !real_wrappers.contains(&def.qualified) && !top_level_real.contains(def.bare) {
            fake.insert(def.bare.to_string());
        }
    }
    fake
}

fn expr_calls_real_verifier(
    expr: &Expr,
    excluded: &BTreeSet<String>,
    real_wrappers: &BTreeSet<String>,
) -> bool {
    match expr {
        Expr::Call { callee, args, .. } => {
            let is_real = match &callee.node {
                Expr::Ident(name) => {
                    real_wrappers.contains(name)
                        || (name == "verify" && !excluded.contains(name))
                }
                Expr::Field { field, .. } => {
                    if let Some(dotted) = expr_dotted_path(&callee.node) {
                        if is_local_fake_dotted(&dotted, excluded) {
                            false
                        } else {
                            field == "verify" || real_wrappers.contains(&dotted)
                        }
                    } else {
                        field == "verify"
                    }
                }
                _ => false,
            };
            is_real
                || expr_calls_real_verifier(&callee.node, excluded, real_wrappers)
                || args
                    .iter()
                    .any(|a| expr_calls_real_verifier(&a.value.node, excluded, real_wrappers))
        }
        Expr::Unary { expr, .. } => expr_calls_real_verifier(&expr.node, excluded, real_wrappers),
        Expr::Binary { lhs, rhs, .. } => {
            expr_calls_real_verifier(&lhs.node, excluded, real_wrappers)
                || expr_calls_real_verifier(&rhs.node, excluded, real_wrappers)
        }
        _ => false,
    }
}

fn type_expr_is_threshold_exp(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named { path, .. } => path.last().is_some_and(|s| s == "ThresholdExp"),
        _ => false,
    }
}

fn expr_is_threshold_exp_ctor(expr: &Expr) -> bool {
    match expr {
        Expr::Call { callee, .. } => expr_dotted_path(&callee.node).is_some_and(|p| {
            matches!(
                p.as_str(),
                "ThresholdExp" | "ElGamal.ThresholdExp" | "std.elgamal.ThresholdExp"
            ) || p.ends_with(".ElGamal.ThresholdExp")
        }),
        _ => false,
    }
}

/// Collect protocol-local bindings backed by `ThresholdExp` (constructor calls or typed
/// params/state/let bindings), always including `"ThresholdExp"` itself.
pub(super) fn collect_threshold_receivers(
    params: &[Param],
    stmts: &[Spanned<ProtoStmt>],
) -> BTreeSet<String> {
    fn scan_stmt(stmt: &Stmt, out: &mut BTreeSet<String>) {
        match stmt {
            Stmt::Assign {
                pattern, ty, value, ..
            } => {
                let is_te = ty.as_ref().is_some_and(type_expr_is_threshold_exp)
                    || expr_is_threshold_exp_ctor(&value.node);
                if is_te {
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
                    for (name, e) in fields {
                        if expr_is_threshold_exp_ctor(&e.node) {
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
    for p in params {
        if p.ty.as_ref().is_some_and(type_expr_is_threshold_exp) {
            out.insert(p.name.clone());
        }
    }
    scan_proto(stmts, &mut out);
    out
}

fn stmts_call_real_verifier(
    stmts: &[Spanned<Stmt>],
    excluded: &BTreeSet<String>,
    real_wrappers: &BTreeSet<String>,
) -> bool {
    stmts.iter().any(|s| match &s.node {
        Stmt::Return(Some(e))
        | Stmt::Expr(e)
        | Stmt::Output(e)
        | Stmt::Yield(e)
        | Stmt::Break(Some(e)) => expr_calls_real_verifier(&e.node, excluded, real_wrappers),
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            expr_calls_real_verifier(&cond.node, excluded, real_wrappers)
        }
        Stmt::Assign { value, .. } => {
            expr_calls_real_verifier(&value.node, excluded, real_wrappers)
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_calls_real_verifier(&cond.node, excluded, real_wrappers)
                || stmts_call_real_verifier(then_branch, excluded, real_wrappers)
                || else_branch
                    .as_deref()
                    .is_some_and(|eb| stmts_call_real_verifier(eb, excluded, real_wrappers))
        }
        Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
            stmts_call_real_verifier(body, excluded, real_wrappers)
        }
        Stmt::Match { scrutinee, arms } => {
            expr_calls_real_verifier(&scrutinee.node, excluded, real_wrappers)
                || arms
                    .iter()
                    .any(|(_, body)| stmts_call_real_verifier(body, excluded, real_wrappers))
        }
        _ => false,
    })
}

fn sample_expr_is_proof_candidate(expr: &Expr) -> bool {
    match expr {
        Expr::Call { callee, args, .. } => {
            matches!(callee.node, Expr::Field { .. }) || args.len() >= 2
        }
        _ => false,
    }
}

fn pattern_is_tuple_like(pat: &Pattern) -> bool {
    matches!(pat, Pattern::Tuple(_) | Pattern::Constructor { .. })
}

pub(super) fn collect_tuple_sample_vars_zkp(stmts: &[Spanned<ProtoStmt>], out: &mut BTreeSet<String>) {
    fn scan_stmt(stmt: &Stmt, out: &mut BTreeSet<String>) {
        match stmt {
            Stmt::Sample { pattern, dist, .. } => {
                let take = pattern_is_tuple_like(pattern)
                    || sample_expr_is_proof_candidate(&dist.node);
                if take {
                    let mut names = Vec::new();
                    collect_pattern_idents(pattern, &mut names);
                    out.extend(names);
                }
            }
            Stmt::Assign { pattern, value, .. } => {
                if let Expr::InlineSample(inner) = &value.node {
                    let take = pattern_is_tuple_like(pattern)
                        || sample_expr_is_proof_candidate(&inner.node);
                    if take {
                        let mut names = Vec::new();
                        collect_pattern_idents(pattern, &mut names);
                        out.extend(names);
                    }
                }
            }
            Stmt::If { then_branch, else_branch, .. } => {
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
    for item in stmts {
        match &item.node {
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => collect_tuple_sample_vars_zkp(body, out),
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                for s in body {
                    scan_stmt(&s.node, out);
                }
            }
            ProtoStmt::Stmt(s) => scan_stmt(s, out),
            _ => {}
        }
    }
}

pub(super) fn collect_zkp_data_used_vars(stmts: &[Spanned<ProtoStmt>], out: &mut BTreeSet<String>) {
    fn scan_stmt(stmt: &Stmt, out: &mut BTreeSet<String>) {
        match stmt {
            Stmt::Assign { value, .. } => collect_expr_idents(&value.node, out),
            Stmt::Output(e) | Stmt::Yield(e) => collect_expr_idents(&e.node, out),
            Stmt::Deliver { msg, .. } => collect_expr_idents(&msg.node, out),
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => collect_expr_idents(&e.node, out),
            Stmt::If { then_branch, else_branch, .. } => {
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
    for item in stmts {
        match &item.node {
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => collect_zkp_data_used_vars(body, out),
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                for s in body {
                    scan_stmt(&s.node, out);
                }
            }
            ProtoStmt::Stmt(s) => scan_stmt(s, out),
            _ => {}
        }
    }
}

pub(super) fn collect_sent_proto_vars(stmts: &[Spanned<ProtoStmt>], out: &mut BTreeSet<String>) {
    for item in stmts {
        match &item.node {
            ProtoStmt::SendArrow { msg, .. } => collect_expr_idents(&msg.node, out),
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => collect_sent_proto_vars(body, out),
            ProtoStmt::Stmt(s) => {
                if let Stmt::Send { msg, .. } = s {
                    collect_expr_idents(&msg.node, out);
                }
            }
            _ => {}
        }
    }
}

pub(super) fn proto_has_any_verify(
    stmts: &[Spanned<ProtoStmt>],
    local_fake_fns: &BTreeSet<String>,
    threshold_receivers: &BTreeSet<String>,
) -> bool {
    fn scan_stmt(
        stmt: &Stmt,
        local_fake_fns: &BTreeSet<String>,
        threshold_receivers: &BTreeSet<String>,
    ) -> bool {
        match stmt {
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                expr_contains_verify_call_excluding_local_fns(
                    &cond.node,
                    local_fake_fns,
                    threshold_receivers,
                )
            }
            Stmt::Expr(e)
                if expr_contains_verify_call_excluding_local_fns(
                    &e.node,
                    local_fake_fns,
                    threshold_receivers,
                ) =>
            {
                true
            }
            Stmt::If { then_branch, else_branch, .. } => {
                then_branch
                    .iter()
                    .any(|s| scan_stmt(&s.node, local_fake_fns, threshold_receivers))
                    || else_branch.as_ref().is_some_and(|eb| {
                        eb.iter()
                            .any(|s| scan_stmt(&s.node, local_fake_fns, threshold_receivers))
                    })
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => body
                .iter()
                .any(|s| scan_stmt(&s.node, local_fake_fns, threshold_receivers)),
            Stmt::Match { arms, .. } => arms.iter().any(|(_, body)| {
                body.iter()
                    .any(|s| scan_stmt(&s.node, local_fake_fns, threshold_receivers))
            }),
            _ => false,
        }
    }
    for item in stmts {
        match &item.node {
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                if proto_has_any_verify(body, local_fake_fns, threshold_receivers) {
                    return true;
                }
            }
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                if body
                    .iter()
                    .any(|s| scan_stmt(&s.node, local_fake_fns, threshold_receivers))
                {
                    return true;
                }
            }
            ProtoStmt::Stmt(s) => {
                if scan_stmt(s, local_fake_fns, threshold_receivers) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

pub(super) fn collect_verify_referenced_vars(
    stmts: &[Spanned<ProtoStmt>],
    local_fake_fns: &BTreeSet<String>,
    threshold_receivers: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    fn scan_stmt(
        stmt: &Stmt,
        local_fake_fns: &BTreeSet<String>,
        threshold_receivers: &BTreeSet<String>,
        out: &mut BTreeSet<String>,
    ) {
        match stmt {
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                if expr_contains_verify_call_excluding_local_fns(
                    &cond.node,
                    local_fake_fns,
                    threshold_receivers,
                ) {
                    collect_expr_idents(&cond.node, out);
                }
            }
            Stmt::Expr(e)
                if expr_contains_verify_call_excluding_local_fns(
                    &e.node,
                    local_fake_fns,
                    threshold_receivers,
                ) =>
            {
                collect_expr_idents(&e.node, out);
            }
            Stmt::If { then_branch, else_branch, .. } => {
                for s in then_branch {
                    scan_stmt(&s.node, local_fake_fns, threshold_receivers, out);
                }
                if let Some(eb) = else_branch {
                    for s in eb {
                        scan_stmt(&s.node, local_fake_fns, threshold_receivers, out);
                    }
                }
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                for s in body {
                    scan_stmt(&s.node, local_fake_fns, threshold_receivers, out);
                }
            }
            Stmt::Match { arms, .. } => {
                for (_, body) in arms {
                    for s in body {
                        scan_stmt(&s.node, local_fake_fns, threshold_receivers, out);
                    }
                }
            }
            _ => {}
        }
    }
    for item in stmts {
        match &item.node {
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => collect_verify_referenced_vars(
                body,
                local_fake_fns,
                threshold_receivers,
                out,
            ),
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                for s in body {
                    scan_stmt(&s.node, local_fake_fns, threshold_receivers, out);
                }
            }
            ProtoStmt::Stmt(s) => scan_stmt(s, local_fake_fns, threshold_receivers, out),
            _ => {}
        }
    }
}

pub(super) fn collect_state_vars(stmts: &[Spanned<ProtoStmt>], out: &mut BTreeSet<String>) {
    for item in stmts {
        match &item.node {
            ProtoStmt::State(fields) => {
                for (name, _) in fields {
                    out.insert(name.clone());
                }
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => collect_state_vars(body, out),
            _ => {}
        }
    }
}


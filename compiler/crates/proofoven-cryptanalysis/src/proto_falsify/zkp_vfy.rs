use crate::witness::{AccessModel, AttackGoal, AttackWitness};
use proofoven_syntax::{BinOp, Expr, Pattern, ProtoStmt, Span, Spanned, Stmt};
use std::collections::{BTreeMap, BTreeSet};

use super::ast_helpers::{
    collect_expr_idents,
    collect_pattern_idents,
    expr_calls_verify_excluding_local_fns,
    is_ignored_verify_callee,
    make_heuristic_witness,
};
use super::replay::collect_proto_state_vars;

// ---------------------------------------------------------------------------
// 2. Missing ZKP verification (structural, rename-tolerant)
// ---------------------------------------------------------------------------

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

fn collect_tuple_sample_vars(body: &[Spanned<ProtoStmt>], out: &mut BTreeSet<String>) {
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
    for item in body {
        match &item.node {
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => collect_tuple_sample_vars(body, out),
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

fn collect_zkp_data_used_vars(body: &[Spanned<ProtoStmt>], out: &mut BTreeSet<String>) {
    fn scan_stmt(stmt: &Stmt, out: &mut BTreeSet<String>) {
        match stmt {
            Stmt::Assign { value, .. } => collect_expr_idents(&value.node, out),
            Stmt::Output(e) | Stmt::Yield(e) => collect_expr_idents(&e.node, out),
            Stmt::Deliver { msg, .. } => collect_expr_idents(&msg.node, out),
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => collect_expr_idents(&e.node, out),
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
            // Verify/Assert/Send/Recv/Sample/pattern/abort strings are not data uses.
            _ => {}
        }
    }
    for item in body {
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

fn expr_is_cryptographic_verify(
    expr: &Expr,
    local_fns: &BTreeSet<String>,
    threshold_receivers: &BTreeSet<String>,
) -> bool {
    if expr_calls_verify_excluding_local_fns(expr, local_fns, threshold_receivers) {
        return true;
    }
    match expr {
        Expr::Binary { lhs, rhs, .. } => {
            // An equality relation that includes a call is a plausible algebraic
            // proof check; a pure predicate such as `len(pi) > 0` is not.
            matches!(expr_op(expr), Some(BinOp::Eq))
                && (expr_contains_call(&lhs.node, local_fns, threshold_receivers)
                    || expr_contains_call(&rhs.node, local_fns, threshold_receivers))
        }
        Expr::Unary { expr, .. } => {
            expr_is_cryptographic_verify(&expr.node, local_fns, threshold_receivers)
        }
        _ => false,
    }
}

fn expr_op(expr: &Expr) -> Option<BinOp> {
    match expr {
        Expr::Binary { op, .. } => Some(*op),
        _ => None,
    }
}

fn expr_contains_call(
    expr: &Expr,
    local_fns: &BTreeSet<String>,
    threshold_receivers: &BTreeSet<String>,
) -> bool {
    match expr {
        Expr::Call { callee, args, .. } => {
            let ignored = is_ignored_verify_callee(&callee.node, local_fns, threshold_receivers);
            !ignored
                || expr_contains_call(&callee.node, local_fns, threshold_receivers)
                || args
                    .iter()
                    .any(|x| expr_contains_call(&x.value.node, local_fns, threshold_receivers))
        }
        Expr::Unary { expr, .. }
        | Expr::InlineSample(expr)
        | Expr::Card(expr)
        | Expr::Prob(expr) => expr_contains_call(&expr.node, local_fns, threshold_receivers),
        Expr::Binary { lhs, rhs, .. } => {
            expr_contains_call(&lhs.node, local_fns, threshold_receivers)
                || expr_contains_call(&rhs.node, local_fns, threshold_receivers)
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => xs
            .iter()
            .any(|x| expr_contains_call(&x.node, local_fns, threshold_receivers)),
        _ => false,
    }
}

pub(super) fn detect_missing_zkp_vfy(
    proto_name: &str,
    body: &[Spanned<ProtoStmt>],
    proto_span: Span,
    local_unverified_verify_fns: &BTreeSet<String>,
    threshold_receivers: &BTreeSet<String>,
    witnesses: &mut Vec<AttackWitness>,
) {
    let mut tuple_vars = BTreeSet::new();
    collect_tuple_sample_vars(body, &mut tuple_vars);
    if tuple_vars.is_empty() {
        return;
    }
    let mut data_used = BTreeSet::new();
    collect_zkp_data_used_vars(body, &mut data_used);
    let proof_like: BTreeSet<String> = tuple_vars
        .iter()
        .filter(|v| !data_used.contains(*v))
        .cloned()
        .collect();
    if proof_like.is_empty() {
        return;
    }

    let state_vars = collect_proto_state_vars(body);
    let mut pending: BTreeMap<String, BTreeMap<String, Span>> = BTreeMap::new();
    let mut flagged: BTreeSet<(String, String)> = BTreeSet::new();
    let mut witnesses_out: Vec<AttackWitness> = Vec::new();

    fn flag(
        proto_name: &str,
        party: &str,
        pvar: &str,
        sink: &str,
        span: Span,
        out: &mut Vec<AttackWitness>,
    ) {
        let summary = format!(
            "Protocol `{proto_name}`: `{party}` reaches {sink} without a dominating cryptographic verification of received proof-like value `{pvar}` (a length/non-cryptographic `verify` does not count)."
        );
        let repairs = vec![
            format!("Add `verify ZKP.verify(vk, stmt, {pvar}) else abort(\"bad_zkp\")` before {sink} in `{party}`."),
            "Ensure every untrusted proof/commitment object is cryptographically verified before state mutation or output release.".to_string(),
        ];
        let trace = vec![
            format!("`{pvar}` was produced by a tuple-sampling/encapsulation step and transmitted to `{party}`"),
            format!("No cryptographic verification of `{pvar}` dominates {sink}"),
        ];
        out.push(make_heuristic_witness(
            "PROTO-MISSING-ZKP",
            "Forgery",
            proto_name,
            span,
            summary,
            trace,
            AttackGoal::SoundnessBreak,
            AccessModel::ActiveProtocol,
            repairs,
        ));
    }

    #[allow(clippy::too_many_arguments)]
    fn scan_stmt(
        proto_name: &str,
        party: &str,
        stmt: &Spanned<Stmt>,
        proof_like: &BTreeSet<String>,
        state_vars: &BTreeSet<String>,
        local_fns: &BTreeSet<String>,
        threshold_receivers: &BTreeSet<String>,
        pending: &mut BTreeMap<String, BTreeMap<String, Span>>,
        flagged: &mut BTreeSet<(String, String)>,
        out: &mut Vec<AttackWitness>,
    ) {
        match &stmt.node {
            Stmt::Recv { pattern, .. } => {
                let mut names = Vec::new();
                collect_pattern_idents(pattern, &mut names);
                for n in names {
                    if proof_like.contains(&n) {
                        pending.entry(party.to_string()).or_default().insert(n, stmt.span);
                    }
                }
            }
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                if expr_is_cryptographic_verify(&cond.node, local_fns, threshold_receivers) {
                    let mut checked = BTreeSet::new();
                    collect_expr_idents(&cond.node, &mut checked);
                    if let Some(list) = pending.get_mut(party) {
                        for v in checked {
                            list.remove(&v);
                        }
                    }
                }
            }
            Stmt::Expr(e)
                if expr_calls_verify_excluding_local_fns(
                    &e.node,
                    local_fns,
                    threshold_receivers,
                ) =>
            {
                let mut checked = BTreeSet::new();
                collect_expr_idents(&e.node, &mut checked);
                if let Some(list) = pending.get_mut(party) {
                    for v in checked {
                        list.remove(&v);
                    }
                }
            }
            Stmt::Assign { pattern, .. } => {
                let mut lhs = Vec::new();
                collect_pattern_idents(pattern, &mut lhs);
                if lhs.iter().any(|n| state_vars.contains(n)) {
                    if let Some(list) = pending.get_mut(party) {
                        let vars: Vec<(String, Span)> =
                            list.iter().map(|(k, v)| (k.clone(), *v)).collect();
                        for (pvar, sp) in vars {
                            if flagged.insert((party.to_string(), pvar.clone())) {
                                flag(proto_name, party, &pvar, "state mutation", sp, out);
                            }
                        }
                        list.clear();
                    }
                }
            }
            Stmt::Output(_) => {
                if let Some(list) = pending.get_mut(party) {
                    let vars: Vec<(String, Span)> =
                        list.iter().map(|(k, v)| (k.clone(), *v)).collect();
                    for (pvar, sp) in vars {
                        if flagged.insert((party.to_string(), pvar.clone())) {
                            flag(proto_name, party, &pvar, "output release", sp, out);
                        }
                    }
                    list.clear();
                }
            }
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                for s in then_branch {
                    scan_stmt(
                        proto_name,
                        party,
                        s,
                        proof_like,
                        state_vars,
                        local_fns,
                        threshold_receivers,
                        pending,
                        flagged,
                        out,
                    );
                }
                if let Some(eb) = else_branch {
                    for s in eb {
                        scan_stmt(
                            proto_name,
                            party,
                            s,
                            proof_like,
                            state_vars,
                            local_fns,
                            threshold_receivers,
                            pending,
                            flagged,
                            out,
                        );
                    }
                }
            }
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                for s in body {
                    scan_stmt(
                        proto_name,
                        party,
                        s,
                        proof_like,
                        state_vars,
                        local_fns,
                        threshold_receivers,
                        pending,
                        flagged,
                        out,
                    );
                }
            }
            Stmt::Match { arms, .. } => {
                for (_, body) in arms {
                    for s in body {
                        scan_stmt(
                            proto_name,
                            party,
                            s,
                            proof_like,
                            state_vars,
                            local_fns,
                            threshold_receivers,
                            pending,
                            flagged,
                            out,
                        );
                    }
                }
            }
            _ => {}
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn scan_proto(
        proto_name: &str,
        stmts: &[Spanned<ProtoStmt>],
        proof_like: &BTreeSet<String>,
        state_vars: &BTreeSet<String>,
        local_fns: &BTreeSet<String>,
        threshold_receivers: &BTreeSet<String>,
        pending: &mut BTreeMap<String, BTreeMap<String, Span>>,
        flagged: &mut BTreeSet<(String, String)>,
        out: &mut Vec<AttackWitness>,
    ) {
        for item in stmts {
            match &item.node {
                ProtoStmt::ManualRound { body, .. }
                | ProtoStmt::LoopRound { body, .. }
                | ProtoStmt::Phase { body, .. } => scan_proto(
                    proto_name,
                    body,
                    proof_like,
                    state_vars,
                    local_fns,
                    threshold_receivers,
                    pending,
                    flagged,
                    out,
                ),
                ProtoStmt::SendArrow { to, msg, .. } => {
                    let mut idents = BTreeSet::new();
                    collect_expr_idents(&msg.node, &mut idents);
                    for id in idents {
                        if proof_like.contains(&id) {
                            pending
                                .entry(to.clone())
                                .or_default()
                                .entry(id)
                                .or_insert(item.span);
                        }
                    }
                }
                ProtoStmt::PartyBlock { party, body } => {
                    for s in body {
                        scan_stmt(
                            proto_name,
                            party,
                            s,
                            proof_like,
                            state_vars,
                            local_fns,
                            threshold_receivers,
                            pending,
                            flagged,
                            out,
                        );
                    }
                }
                ProtoStmt::OnHandler {
                    trigger,
                    args,
                    body,
                    ..
                } => {
                    let actor = args
                        .first()
                        .and_then(|a| match &a.node {
                            Expr::Ident(s) => Some(s.clone()),
                            _ => None,
                        })
                        .unwrap_or_else(|| trigger.clone());
                    for a in args {
                        let mut idents = BTreeSet::new();
                        collect_expr_idents(&a.node, &mut idents);
                        for id in idents {
                            if proof_like.contains(&id) {
                                pending
                                    .entry(actor.clone())
                                    .or_default()
                                    .entry(id)
                                    .or_insert(item.span);
                            }
                        }
                    }
                    for s in body {
                        scan_stmt(
                            proto_name,
                            &actor,
                            s,
                            proof_like,
                            state_vars,
                            local_fns,
                            threshold_receivers,
                            pending,
                            flagged,
                            out,
                        );
                    }
                }
                ProtoStmt::Stmt(s) => {
                    let sp = Spanned::new(s.clone(), item.span);
                    scan_stmt(
                        proto_name,
                        "Receiver",
                        &sp,
                        proof_like,
                        state_vars,
                        local_fns,
                        threshold_receivers,
                        pending,
                        flagged,
                        out,
                    )
                }
                ProtoStmt::State(_) => {}
            }
        }
    }

    scan_proto(
        proto_name,
        body,
        &proof_like,
        &state_vars,
        local_unverified_verify_fns,
        threshold_receivers,
        &mut pending,
        &mut flagged,
        &mut witnesses_out,
    );

    for (party, list) in &pending {
        for (pvar, sp) in list {
            if flagged.insert((party.clone(), pvar.clone())) {
                flag(
                    proto_name,
                    party,
                    pvar,
                    "protocol termination / implicit acceptance",
                    if sp.line > 0 { *sp } else { proto_span },
                    &mut witnesses_out,
                );
            }
        }
    }
    witnesses.extend(witnesses_out);
}


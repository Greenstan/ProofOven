use proofoven_syntax::*;
use std::collections::BTreeSet;

use crate::diag::DiagnosticEnvelope;
use crate::lower::{
    collect_expr_idents, collect_pattern_idents, expr_contains_verify_call_excluding_local_fns,
};

use super::zkp_collect::{
    collect_sent_proto_vars, collect_state_vars, collect_threshold_receivers,
    collect_tuple_sample_vars_zkp, collect_verify_referenced_vars, collect_zkp_data_used_vars,
    proto_has_any_verify,
};

pub(super) fn check_missing_zkp_verify(
    proto_name: &str,
    params: &[Param],
    body: &[Spanned<ProtoStmt>],
    proto_span: Span,
    local_fake_fns: &BTreeSet<String>,
    diags: &mut Vec<DiagnosticEnvelope>,
) {
    let threshold_receivers = collect_threshold_receivers(params, body);
    let mut state_vars = BTreeSet::new();
    collect_state_vars(body, &mut state_vars);

    let mut tuple_vars = BTreeSet::new();
    collect_tuple_sample_vars_zkp(body, &mut tuple_vars);
    let mut data_used = BTreeSet::new();
    collect_zkp_data_used_vars(body, &mut data_used);
    let mut proof_like: BTreeSet<String> = tuple_vars
        .iter()
        .filter(|v| !data_used.contains(*v))
        .cloned()
        .collect();
    if proof_like.is_empty() {
        let mut sent = BTreeSet::new();
        collect_sent_proto_vars(body, &mut sent);
        let mut verify_refs = BTreeSet::new();
        collect_verify_referenced_vars(body, local_fake_fns, &threshold_receivers, &mut verify_refs);
        let sent_filtered: BTreeSet<String> = sent
            .into_iter()
            .filter(|v| !data_used.contains(v))
            .collect();
        if !verify_refs.is_empty() {
            proof_like.extend(sent_filtered.intersection(&verify_refs).cloned());
        } else if !proto_has_any_verify(body, local_fake_fns, &threshold_receivers) {
            proof_like.extend(sent_filtered);
        }
    }
    if proof_like.is_empty() {
        return;
    }

    let mut received_proofs: Vec<(String, Span)> = Vec::new();
    let mut verified_any = false;
    let mut verified_vars: BTreeSet<String> = BTreeSet::new();
    let mut state_updated_before_verify: Option<(String, Span)> = None;
    let mut any_state_updated = false;

    walk_zkp_proto(
        body,
        &state_vars,
        &proof_like,
        local_fake_fns,
        &threshold_receivers,
        &mut received_proofs,
        &mut verified_any,
        &mut verified_vars,
        &mut state_updated_before_verify,
        &mut any_state_updated,
    );

    if received_proofs.is_empty() {
        return;
    }

    let unverified: Vec<(String, Span)> = received_proofs
        .into_iter()
        .filter(|(v, _)| !verified_vars.contains(v))
        .collect();

    if any_state_updated && (!unverified.is_empty() || !verified_any) {
        let (pvar, span) = unverified
            .first()
            .cloned()
            .unwrap_or((String::from("proof"), proto_span));
        diags.push(
            DiagnosticEnvelope::warning(
                "W_MISSING_ZKP_VFY",
                span,
                format!(
                    "protocol '{proto_name}' receives proof-like '{pvar}' and updates state without a dominating cryptographic verify statement"
                ),
            )
            .with_repair(format!("Add 'verify ZKP.verify(..., {pvar}) else abort(\"bad_zkp\")' before updating state.")),
        );
    } else if let Some((svar, span)) = state_updated_before_verify {
        diags.push(
            DiagnosticEnvelope::warning(
                "W_MISSING_ZKP_VFY",
                span,
                format!(
                    "protocol '{proto_name}' updates state '{svar}' before verifying the received proof-like object"
                ),
            )
            .with_repair("Move the verify check before any state mutation."),
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn walk_zkp_proto(
    stmts: &[Spanned<ProtoStmt>],
    state_vars: &BTreeSet<String>,
    proof_like: &BTreeSet<String>,
    local_fake_fns: &BTreeSet<String>,
    threshold_receivers: &BTreeSet<String>,
    received_proofs: &mut Vec<(String, Span)>,
    verified_any: &mut bool,
    verified_vars: &mut BTreeSet<String>,
    state_updated_before_verify: &mut Option<(String, Span)>,
    any_state_updated: &mut bool,
) {
    for item in stmts {
        match &item.node {
            ProtoStmt::SendArrow { msg, .. } => {
                let mut idents = BTreeSet::new();
                collect_expr_idents(&msg.node, &mut idents);
                for v in idents {
                    if proof_like.contains(&v)
                        && !received_proofs.iter().any(|(existing, _)| existing == &v)
                    {
                        received_proofs.push((v, msg.span));
                    }
                }
            }
            ProtoStmt::ManualRound { body, .. }
            | ProtoStmt::LoopRound { body, .. }
            | ProtoStmt::Phase { body, .. } => {
                walk_zkp_proto(
                    body,
                    state_vars,
                    proof_like,
                    local_fake_fns,
                    threshold_receivers,
                    received_proofs,
                    verified_any,
                    verified_vars,
                    state_updated_before_verify,
                    any_state_updated,
                );
            }
            ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                walk_zkp_stmts(
                    body,
                    state_vars,
                    proof_like,
                    local_fake_fns,
                    threshold_receivers,
                    received_proofs,
                    verified_any,
                    verified_vars,
                    state_updated_before_verify,
                    any_state_updated,
                );
            }
            ProtoStmt::Stmt(s) => {
                walk_zkp_stmt(
                    s,
                    item.span,
                    state_vars,
                    proof_like,
                    local_fake_fns,
                    threshold_receivers,
                    received_proofs,
                    verified_any,
                    verified_vars,
                    state_updated_before_verify,
                    any_state_updated,
                );
            }
            ProtoStmt::State(_) => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn walk_zkp_stmts(
    stmts: &[Spanned<Stmt>],
    state_vars: &BTreeSet<String>,
    proof_like: &BTreeSet<String>,
    local_fake_fns: &BTreeSet<String>,
    threshold_receivers: &BTreeSet<String>,
    received_proofs: &mut Vec<(String, Span)>,
    verified_any: &mut bool,
    verified_vars: &mut BTreeSet<String>,
    state_updated_before_verify: &mut Option<(String, Span)>,
    any_state_updated: &mut bool,
) {
    for s in stmts {
        walk_zkp_stmt(
            &s.node,
            s.span,
            state_vars,
            proof_like,
            local_fake_fns,
            threshold_receivers,
            received_proofs,
            verified_any,
            verified_vars,
            state_updated_before_verify,
            any_state_updated,
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn walk_zkp_stmt(
    stmt: &Stmt,
    span: Span,
    state_vars: &BTreeSet<String>,
    proof_like: &BTreeSet<String>,
    local_fake_fns: &BTreeSet<String>,
    threshold_receivers: &BTreeSet<String>,
    received_proofs: &mut Vec<(String, Span)>,
    verified_any: &mut bool,
    verified_vars: &mut BTreeSet<String>,
    state_updated_before_verify: &mut Option<(String, Span)>,
    any_state_updated: &mut bool,
) {
    match stmt {
        Stmt::Recv { pattern, .. } => {
            let mut names = Vec::new();
            collect_pattern_idents(pattern, &mut names);
            for n in names {
                if proof_like.contains(&n)
                    && !received_proofs.iter().any(|(e, _)| e == &n)
                {
                    received_proofs.push((n, span));
                }
            }
        }
        Stmt::Verify { cond, .. } => {
            // Only a cryptographic verification unlocks a pending proof-like value;
            // a length/non-cryptographic verify or dummy local fn does not clear it.
            if expr_contains_verify_call_excluding_local_fns(
                &cond.node,
                local_fake_fns,
                threshold_receivers,
            ) {
                *verified_any = true;
                let mut refs = BTreeSet::new();
                collect_expr_idents(&cond.node, &mut refs);
                for r in refs {
                    if proof_like.contains(&r) {
                        verified_vars.insert(r);
                    }
                }
            }
        }
        Stmt::Expr(e)
            if expr_contains_verify_call_excluding_local_fns(
                &e.node,
                local_fake_fns,
                threshold_receivers,
            ) =>
        {
            *verified_any = true;
            let mut refs = BTreeSet::new();
            collect_expr_idents(&e.node, &mut refs);
            for r in refs {
                if proof_like.contains(&r) {
                    verified_vars.insert(r);
                }
            }
        }
        Stmt::Assign { pattern, .. } => {
            if !received_proofs.is_empty() {
                let mut target_name = None;
                let mut is_state_mutation = false;
                match pattern {
                    Pattern::Ident(n) if state_vars.contains(n) => {
                        is_state_mutation = true;
                        target_name = Some(n.clone());
                    }
                    Pattern::Field { base, .. }
                    | Pattern::Index { base, .. }
                    | Pattern::Place { root: base, .. } => {
                        if state_vars.is_empty() || state_vars.contains(base) {
                            is_state_mutation = true;
                            target_name = Some(base.clone());
                        }
                    }
                    _ => {}
                }
                if is_state_mutation {
                    *any_state_updated = true;
                    let unverified_pending = received_proofs
                        .iter()
                        .any(|(p, _)| !verified_vars.contains(p));
                    if unverified_pending && state_updated_before_verify.is_none() {
                        *state_updated_before_verify = Some((
                            target_name.unwrap_or_else(|| "state".to_string()),
                            span,
                        ));
                    }
                }
            }
        }
        Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
            walk_zkp_stmts(
                body,
                state_vars,
                proof_like,
                local_fake_fns,
                threshold_receivers,
                received_proofs,
                verified_any,
                verified_vars,
                state_updated_before_verify,
                any_state_updated,
            );
        }
        Stmt::If { then_branch, else_branch, .. } => {
            walk_zkp_stmts(
                then_branch,
                state_vars,
                proof_like,
                local_fake_fns,
                threshold_receivers,
                received_proofs,
                verified_any,
                verified_vars,
                state_updated_before_verify,
                any_state_updated,
            );
            if let Some(eb) = else_branch {
                walk_zkp_stmts(
                    eb,
                    state_vars,
                    proof_like,
                    local_fake_fns,
                    threshold_receivers,
                    received_proofs,
                    verified_any,
                    verified_vars,
                    state_updated_before_verify,
                    any_state_updated,
                );
            }
        }
        Stmt::Match { arms, .. } => {
            for (_, body) in arms {
                walk_zkp_stmts(
                    body,
                    state_vars,
                    proof_like,
                    local_fake_fns,
                    threshold_receivers,
                    received_proofs,
                    verified_any,
                    verified_vars,
                    state_updated_before_verify,
                    any_state_updated,
                );
            }
        }
        _ => {}
    }
}

// 8. E_COHORT_THRESHOLD_EXCEEDS_SIZE / W_COHORT_ZERO_THRESHOLD
// ---------------------------------------------------------------------------


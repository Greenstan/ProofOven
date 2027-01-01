use proofoven_ir::schemes::SchemeInfo;
use proofoven_syntax::{Expr, Stmt, TopDecl};
use std::collections::{BTreeMap, BTreeSet};

use super::ast_scan::{collect_expr_idents, extract_aenc_payload, resolve_expr_ident};
use super::discover::{flatten_proto_stmts, FlatEventKind};
use super::inline::{
    expand_user_fns_in_expr, expand_user_fns_in_expr_budget, MAX_INLINE_EXPANSIONS,
};
use super::lower_ctx::{FeatureFlags, LowerCtx};
use super::obligations::derive_obligations;
use super::pass1::{run_pass1, Pass1Output};
use super::recv::{emit_pending_recvs, PendingSend};
use super::sanitize::sanitize_ident;
use super::stmt_refs::collect_stmt_only_reads;
use super::terms::{
    clear_role_var_state, inline_sym_env, scan_unsupported_role_steps, step_mentions_var,
};
use super::types::{
    ModelError, ProtocolRole, RecvExpect, RoleStep, SymTerm, SymbolicFragment,
    SymbolicProtocolModel, ThreatModel,
};

pub(super) fn lower_protocol_decl(
    decl: &TopDecl,
    user_fns: &BTreeMap<String, &TopDecl>,
    scheme_infos: &BTreeMap<String, SchemeInfo>,
) -> Result<SymbolicProtocolModel, ModelError> {
    let TopDecl::Protocol {
        name,
        params: decl_params,
        parties: decl_parties,
        threat,
        body,
        ..
    } = decl
    else {
        return Err(ModelError::NoProtocolFound);
    };

    let safe_name = sanitize_ident(name)?;
    // Structured threat-model classification via `proofoven_ir::threat::parse_structured_threat`.
    // Only strictly `SemiHonest` corruption mode lowers to `PassiveSemiHonest`;
    // free-form `label "..."` text and malformed/contradictory clauses fail closed
    // to `MaliciousActive`.
    let threat_model = match threat.as_deref() {
        Some(t) => match proofoven_ir::threat::parse_structured_threat(t) {
            Ok(parsed) => {
                let strictly_semi_honest = !parsed.corruption_modes.is_empty()
                    && parsed
                        .corruption_modes
                        .iter()
                        .all(|m| *m == proofoven_ir::threat::ThreatMode::SemiHonest);
                if strictly_semi_honest {
                    ThreatModel::PassiveSemiHonest
                } else {
                    ThreatModel::MaliciousActive
                }
            }
            Err(_) => ThreatModel::MaliciousActive,
        },
        None => ThreatModel::MaliciousActive,
    };

    let proto_params: BTreeSet<String> = decl_params.iter().map(|p| p.name.clone()).collect();

    let mut flat = Vec::new();
    let mut unsupported_reasons = Vec::new();
    flatten_proto_stmts(body, &mut flat, &mut unsupported_reasons);

    let mut parties = decl_parties.clone();
    if parties.is_empty() {
        for ev in &flat {
            match &ev.kind {
                FlatEventKind::PartyStmt { party, .. } => {
                    if !parties.contains(party) {
                        parties.push(party.clone());
                    }
                }
                FlatEventKind::SendArrow { from, to, .. } => {
                    if !parties.contains(from) {
                        parties.push(from.clone());
                    }
                    if !parties.contains(to) {
                        parties.push(to.clone());
                    }
                }
            }
        }
    }
    if parties.is_empty() {
        return Err(ModelError::UnsupportedConstruct(
            "protocol declares no parties".to_string(),
        ));
    }

    let Pass1Output {
        safe_party_names,
        sampled_nonces,
        party_uses_own_sk,
        party_uses_peer_pk,
        var_rhs_by_party,
        shared_keys,
        session_keys,
        public_msgs,
    } = run_pass1(
        &flat,
        &parties,
        &proto_params,
        user_fns,
        scheme_infos,
        &mut unsupported_reasons,
    )?;

    // Track `known_vars` per party sequentially as we lower rounds, plus `pending_sends`
    // so receiver decryption patterns reflect the exact wire tuple constructed by the sender.
    let mut role_steps: BTreeMap<String, Vec<RoleStep>> = BTreeMap::new();
    for p in &parties {
        role_steps.insert(p.clone(), Vec::new());
    }
    let mut known_by_role: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut raw_env_by_role: BTreeMap<String, BTreeMap<String, SymTerm>> = BTreeMap::new();
    let mut adec_alias_by_role: BTreeMap<String, BTreeMap<String, SymTerm>> = BTreeMap::new();
    let mut var_origin_by_role: BTreeMap<String, BTreeMap<String, String>> = BTreeMap::new();
    let mut recv_expect_by_role_var: BTreeMap<(String, String), RecvExpect> = BTreeMap::new();
    let mut fixed_width_by_role: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut role_first_event: BTreeMap<String, usize> = BTreeMap::new();
    let mut first_sender: Option<String> = None;
    let mut role_learns_peer_from_msg: BTreeSet<String> = BTreeSet::new();
    let mut flags = FeatureFlags::default();
    let mut extra_fns: BTreeMap<String, usize> = BTreeMap::new();
    let mut pending_sends: Vec<PendingSend> = Vec::new();
    let mut emitted_session_keys: BTreeSet<String> = BTreeSet::new();
    let mut received_from_sender: BTreeSet<(String, usize)> = BTreeSet::new();
    let mut ks_counter = 0usize;

    // First determine `first_sender` and whether the responder learns `A` from an encrypted Msg1.
    for ev in &flat {
        if let FlatEventKind::SendArrow { from, to, msg } = &ev.kind {
            if first_sender.is_none() {
                first_sender = Some(from.clone());
                let exp_msg = expand_user_fns_in_expr(msg, user_fns, 0);
                // Check if `msg` is an asymmetric encryption containing `from` (sender id)
                if let Some(raw_rhs) = resolve_expr_ident(from, &exp_msg, &var_rhs_by_party) {
                    let exp_rhs = expand_user_fns_in_expr(raw_rhs, user_fns, 0);
                    if let Some((_, elems)) = extract_aenc_payload(&exp_rhs) {
                        if elems
                            .iter()
                            .any(|e| matches!(e, Expr::Ident(id) if id == from))
                        {
                            role_learns_peer_from_msg.insert(to.clone());
                        }
                    }
                }
                // Check plain tuple containing `from` (e.g. `C13`: `(k_ab, Alice, ticket)`)
                if let Expr::Tuple(elems) = &exp_msg {
                    if elems
                        .iter()
                        .any(|e| matches!(&e.node, Expr::Ident(id) if id == from))
                    {
                        role_learns_peer_from_msg.insert(to.clone());
                    }
                }
            }
        }
    }

    let mut ctx = LowerCtx {
        parties: &parties,
        user_fns,
        schemes: scheme_infos,
        sampled_nonces: &sampled_nonces,
        shared_keys: &shared_keys,
        session_keys: &session_keys,
        public_msgs: &public_msgs,
        flags: &mut flags,
        extra_fns: &mut extra_fns,
        unsupported: &mut unsupported_reasons,
        fn_inline_budget: MAX_INLINE_EXPANSIONS,
    };

    for (idx, ev) in flat.iter().enumerate() {
        match &ev.kind {
            FlatEventKind::PartyStmt { party, stmt } => {
                role_first_event.entry(party.clone()).or_insert(idx);
                // Ensure any pending send directed to `party` is inserted as `Recv` before
                // the statement consumes that message variable!
                let mut referenced = BTreeSet::new();
                collect_stmt_only_reads(stmt, &mut referenced);
                // Expand user function names inside `referenced` by also scanning inlined RHS exprs.
                let mut expanded_refs = referenced.clone();
                if let Stmt::Assign { value, .. } = stmt {
                    let exp_v = expand_user_fns_in_expr_budget(
                        &value.node,
                        user_fns,
                        0,
                        &mut ctx.fn_inline_budget,
                    );
                    if !user_fns.is_empty() && ctx.fn_inline_budget == 0 {
                        ctx.unsupported.push(format!(
                            "user function inline expansion budget {MAX_INLINE_EXPANSIONS} exceeded"
                        ));
                    }
                    collect_expr_idents(&exp_v, &mut expanded_refs);
                }
                let sanitized_refs: BTreeSet<String> = expanded_refs
                    .iter()
                    .filter_map(|r| sanitize_ident(r).ok())
                    .collect();

                emit_pending_recvs(
                    party,
                    &expanded_refs,
                    &sanitized_refs,
                    &pending_sends,
                    &role_learns_peer_from_msg,
                    &mut received_from_sender,
                    &mut known_by_role,
                    &mut raw_env_by_role,
                    &mut adec_alias_by_role,
                    &mut var_origin_by_role,
                    &mut fixed_width_by_role,
                    &mut recv_expect_by_role_var,
                    &mut role_steps,
                )?;

                let mut lowered = ctx.lower_stmt(
                    party,
                    stmt,
                    &mut known_by_role,
                    &mut raw_env_by_role,
                    &mut adec_alias_by_role,
                    &mut var_origin_by_role,
                    &mut fixed_width_by_role,
                    &mut emitted_session_keys,
                    &mut ks_counter,
                    &recv_expect_by_role_var,
                    &pending_sends,
                )?;
                role_steps.entry(party.clone()).or_default().append(&mut lowered);
            }
            FlatEventKind::SendArrow { from, to, msg } => {
                role_first_event.entry(from.clone()).or_insert(idx);
                let exp_msg = expand_user_fns_in_expr_budget(
                    msg,
                    user_fns,
                    0,
                    &mut ctx.fn_inline_budget,
                );
                if !user_fns.is_empty() && ctx.fn_inline_budget == 0 {
                    ctx.unsupported.push(format!(
                        "user function inline expansion budget {MAX_INLINE_EXPANSIONS} exceeded"
                    ));
                }
                // If `msg` references any unbound session key (e.g. `k_ab` in C13), ensure
                // `from` generates it as a fresh session key before using it!
                let mut refs = BTreeSet::new();
                collect_expr_idents(&exp_msg, &mut refs);
                for r in refs {
                    let sr = sanitize_ident(&r)?;
                    if session_keys.contains(&sr) && emitted_session_keys.insert(sr.clone()) {
                        let steps = role_steps.entry(from.clone()).or_default();
                        let pos = steps
                            .iter()
                            .position(|s| step_mentions_var(s, &sr))
                            .unwrap_or(steps.len());
                        steps.insert(pos, RoleStep::FreshSessionKey { var: sr.clone() });
                        clear_role_var_state(
                            from,
                            &sr,
                            &mut fixed_width_by_role,
                            &mut adec_alias_by_role,
                            &mut var_origin_by_role,
                            &mut raw_env_by_role,
                        );
                        known_by_role
                            .entry(from.clone())
                            .or_default()
                            .insert(sr.clone());
                        var_origin_by_role
                            .entry(from.clone())
                            .or_default()
                            .insert(sr.clone(), from.clone());
                        fixed_width_by_role
                            .entry(from.clone())
                            .or_default()
                            .insert(sr);
                    }
                }

                let env = raw_env_by_role.get(from).cloned().unwrap_or_default();
                let adec_env = adec_alias_by_role.get(from).cloned().unwrap_or_default();
                let fw_set = fixed_width_by_role.get(from).cloned().unwrap_or_default();
                let lowered_msg = ctx.lower_expr(from, msg, &env, &adec_env, &fw_set, 0)?;
                let msg_var = match msg {
                    Expr::Ident(id) => sanitize_ident(id)?,
                    _ => "__tuple__".to_string(),
                };
                let raw_payload = resolve_expr_ident(from, msg, &var_rhs_by_party).cloned();
                // Substitute known local bindings so `pending_sends` holds the wire structure
                let expanded_msg = inline_sym_env(&lowered_msg, &env);
                pending_sends.push((
                    from.clone(),
                    to.clone(),
                    msg_var.clone(),
                    lowered_msg.clone(),
                    expanded_msg,
                    raw_payload,
                ));
                role_steps.entry(from.clone()).or_default().push(RoleStep::Send {
                    to_role: to.clone(),
                    msg_var: if msg_var == "__tuple__" {
                        format!("out_msg_{}", pending_sends.len() - 1)
                    } else {
                        msg_var
                    },
                    msg: lowered_msg,
                });
            }
        }
    }

    // Build `ProtocolRole` structs
    let mut roles = Vec::new();
    for (i, p) in parties.iter().enumerate() {
        let peer_role = if parties.len() == 2 {
            Some(parties[1 - i].clone())
        } else {
            parties.iter().find(|other| *other != p).cloned()
        };
        let steps = role_steps.remove(p).unwrap_or_default();
        roles.push(ProtocolRole {
            name: p.clone(),
            safe_name: safe_party_names[p].clone(),
            index: i,
            peer_role,
            uses_own_sk: party_uses_own_sk.contains(p),
            uses_peer_pk: party_uses_peer_pk.contains(p),
            knows_peer_initially: !role_learns_peer_from_msg.contains(p),
            steps,
        });
    }

    // Reject any lowered `RoleStep::If` or unlowered `RoleStep::Verify` fail-closed (RT-W5-01).
    for role in &roles {
        scan_unsupported_role_steps(&role.steps, &mut unsupported_reasons);
    }

    // Derive security obligations
    let obligations = derive_obligations(
        &roles,
        &sampled_nonces,
        &shared_keys,
        &session_keys,
        &public_msgs,
        flags.has_diff,
    )?;

    // Deduplicate unsupported reasons deterministically.
    let mut dedup_reasons = Vec::new();
    for r in unsupported_reasons {
        if !dedup_reasons.contains(&r) {
            dedup_reasons.push(r);
        }
    }

    // Classify symbolic fragment (fail closed on unsupported constructs)
    let fragment = if !dedup_reasons.is_empty() {
        SymbolicFragment::Unsupported(dedup_reasons.join("; "))
    } else if flags.has_xor || flags.has_pairing {
        SymbolicFragment::TamarinOnlyXorOrPairing
    } else if flags.has_dh {
        SymbolicFragment::SharedDH
    } else {
        SymbolicFragment::SharedSubterm
    };

    Ok(SymbolicProtocolModel {
        name: name.clone(),
        safe_name,
        threat: threat_model,
        roles,
        shared_keys: shared_keys.into_iter().collect(),
        session_keys: session_keys.into_iter().collect(),
        public_msgs: public_msgs.into_iter().collect(),
        obligations,
        fragment,
        has_pke: flags.has_pke,
        has_senc: flags.has_senc,
        has_hash: flags.has_hash,
        has_hmac: flags.has_hmac,
        has_sign: flags.has_sign,
        has_dh: flags.has_dh,
        has_xor: flags.has_xor,
        has_diff: flags.has_diff,
        has_pairing: flags.has_pairing,
        has_unframed_concat: flags.has_unframed_concat,
        extra_functions: extra_fns.into_iter().collect(),
    })
}

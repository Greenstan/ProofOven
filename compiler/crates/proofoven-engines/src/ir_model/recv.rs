use proofoven_syntax::Expr;
use std::collections::{BTreeMap, BTreeSet};

use super::ast_scan::contains_any_ref;
use super::terms::{clear_role_var_state, pending_send_wire_var};
use super::types::{ModelError, ProtocolRole, RecvExpect, RecvPatternItem, RoleStep, SymTerm};

/// Derive the exact receiver pattern for `Recv` from the wire structure sent by `from`.
pub(super) fn derive_recv_expect(
    receiver: &str,
    sender: &str,
    raw_msg_term: &SymTerm,
    msg_term: &SymTerm,
    receiver_known: Option<&BTreeSet<String>>,
    sender_origins: Option<&BTreeMap<String, String>>,
    receiver_knows_peer: bool,
) -> Result<RecvExpect, ModelError> {
    let known = receiver_known;
    let classify = |raw_item: Option<&SymTerm>,
                    item: &SymTerm,
                    pos: usize,
                    used_names: &mut BTreeSet<String>|
     -> Result<RecvPatternItem, ModelError> {
        match item {
            SymTerm::PartyId(pid) if pid == sender => {
                if receiver_knows_peer {
                    Ok(RecvPatternItem::CheckPeer)
                } else {
                    Ok(RecvPatternItem::BindPeer)
                }
            }
            SymTerm::Var(v) => {
                // Match via exact dataflow knowledge only (no fragile `_rec` suffix heuristic!).
                // If `sender` recorded an explicit origin for `v`, only treat it as an echoed
                // `CheckVar` when that origin is `receiver` itself (prevents false equality when
                // the sender freshly sampled a variable that merely shares a name).
                if let Some(k) = known {
                    if k.contains(v) {
                        let origin_ok = sender_origins
                            .and_then(|m| m.get(v))
                            .map(|orig| orig == receiver)
                            .unwrap_or(true);
                        if origin_ok {
                            used_names.insert(v.clone());
                            return Ok(RecvPatternItem::CheckVar(v.clone()));
                        }
                    }
                }
                used_names.insert(v.clone());
                Ok(RecvPatternItem::BindVar(v.clone()))
            }
            SymTerm::PartyId(pid) if pid == receiver => {
                used_names.insert(pid.clone());
                Ok(RecvPatternItem::CheckVar(pid.clone()))
            }
            SymTerm::SymKey(k) => {
                used_names.insert(k.clone());
                Ok(RecvPatternItem::BindVar(k.clone()))
            }
            _ => {
                let mut cand = if let Some(SymTerm::Var(raw_v)) = raw_item {
                    raw_v.clone()
                } else {
                    format!("recv_item_{pos}")
                };
                if !used_names.insert(cand.clone()) {
                    let mut k = 1usize;
                    loop {
                        let next = format!("recv_item_{pos}_{k}");
                        if used_names.insert(next.clone()) {
                            cand = next;
                            break;
                        }
                        k += 1;
                    }
                }
                Ok(RecvPatternItem::BindVar(cand))
            }
        }
    };

    let raw_elems = match raw_msg_term {
        SymTerm::Tuple(xs) => Some(xs.as_slice()),
        _ => None,
    };

    let mut used_names = BTreeSet::new();
    match msg_term {
        SymTerm::Aenc { msg, .. } => match msg.as_ref() {
            SymTerm::Tuple(elems) => {
                let mut items = Vec::with_capacity(elems.len());
                for (pos, e) in elems.iter().enumerate() {
                    items.push(classify(None, e, pos, &mut used_names)?);
                }
                Ok(RecvExpect::AencTuple { items })
            }
            single => Ok(RecvExpect::AencSingle {
                item: classify(None, single, 0, &mut used_names)?,
            }),
        },
        SymTerm::Tuple(elems) => {
            let mut items = Vec::with_capacity(elems.len());
            for (pos, e) in elems.iter().enumerate() {
                let r = raw_elems.and_then(|xs| xs.get(pos));
                items.push(classify(r, e, pos, &mut used_names)?);
            }
            Ok(RecvExpect::PlainTuple { items })
        }
        _ => Ok(RecvExpect::RawVar),
    }
}

pub(super) fn role_binds_or_receives_var(role: &ProtocolRole, target: &str) -> bool {
    role.steps.iter().any(|s| match s {
        RoleStep::FreshNonce { var, .. }
        | RoleStep::FreshSessionKey { var }
        | RoleStep::Bind { var, .. } => var == target,
        RoleStep::Recv { msg_var, expect, .. } => {
            msg_var == target
                || match expect {
                    RecvExpect::AencTuple { items } | RecvExpect::PlainTuple { items } => {
                        items.iter().any(|it| match it {
                            RecvPatternItem::BindVar(v) | RecvPatternItem::CheckVar(v) => v == target,
                            _ => false,
                        })
                    }
                    RecvExpect::AencSingle { item } => match item {
                        RecvPatternItem::BindVar(v) | RecvPatternItem::CheckVar(v) => v == target,
                        _ => false,
                    },
                    RecvExpect::RawVar => false,
                }
        }
        _ => false,
    })
}

pub(super) type PendingSend = (String, String, String, SymTerm, SymTerm, Option<Expr>);

#[allow(clippy::too_many_arguments)]
pub(super) fn emit_pending_recvs(
    party: &str,
    expanded_refs: &BTreeSet<String>,
    sanitized_refs: &BTreeSet<String>,
    pending_sends: &[PendingSend],
    role_learns_peer_from_msg: &BTreeSet<String>,
    received_from_sender: &mut BTreeSet<(String, usize)>,
    known_by_role: &mut BTreeMap<String, BTreeSet<String>>,
    raw_env_by_role: &mut BTreeMap<String, BTreeMap<String, SymTerm>>,
    adec_alias_by_role: &mut BTreeMap<String, BTreeMap<String, SymTerm>>,
    var_origin_by_role: &mut BTreeMap<String, BTreeMap<String, String>>,
    fixed_width_by_role: &mut BTreeMap<String, BTreeSet<String>>,
    recv_expect_by_role_var: &mut BTreeMap<(String, String), RecvExpect>,
    role_steps: &mut BTreeMap<String, Vec<RoleStep>>,
) -> Result<(), ModelError> {
    for (si, (from, to, msg_var, raw_msg_term, msg_term, raw_payload)) in
        pending_sends.iter().enumerate()
    {
        let payload_matches = matches!(raw_payload.as_ref(), Some(Expr::Tuple(_)))
            && contains_any_ref(raw_payload.as_ref(), expanded_refs);
        if to == party
            && !received_from_sender.contains(&(to.clone(), si))
            && (sanitized_refs.contains(msg_var)
                || msg_var == "__tuple__"
                || payload_matches)
        {
            let peer_known = !role_learns_peer_from_msg.contains(party);
            let sender_origins = var_origin_by_role.get(from).cloned();
            let expect = derive_recv_expect(
                party,
                from,
                raw_msg_term,
                msg_term,
                known_by_role.get(party),
                sender_origins.as_ref(),
                peer_known,
            )?;
            let safe_msg_var = pending_send_wire_var(si, msg_var);
            // Record bound variables and their exact origins from the sender.
            let record_bound = |v: &str,
                                known: &mut BTreeMap<String, BTreeSet<String>>,
                                origins: &mut BTreeMap<
                String,
                BTreeMap<String, String>,
            >,
                                fw: &mut BTreeMap<String, BTreeSet<String>>,
                                adec: &mut BTreeMap<String, BTreeMap<String, SymTerm>>,
                                raw_env: &mut BTreeMap<
                String,
                BTreeMap<String, SymTerm>,
            >| {
                clear_role_var_state(party, v, fw, adec, origins, raw_env);
                known.entry(party.to_string()).or_default().insert(v.to_string());
                let orig_owner = sender_origins
                    .as_ref()
                    .and_then(|m| m.get(v).cloned())
                    .unwrap_or_else(|| from.clone());
                origins
                    .entry(party.to_string())
                    .or_default()
                    .insert(v.to_string(), orig_owner);
            };
            match &expect {
                RecvExpect::PlainTuple { items }
                | RecvExpect::AencTuple { items } => {
                    for it in items {
                        if let RecvPatternItem::BindVar(v) = it {
                            record_bound(
                                v,
                                known_by_role,
                                var_origin_by_role,
                                fixed_width_by_role,
                                adec_alias_by_role,
                                raw_env_by_role,
                            );
                        }
                    }
                    if !matches!(&expect, RecvExpect::PlainTuple { .. }) {
                        clear_role_var_state(
                            party,
                            &safe_msg_var,
                            fixed_width_by_role,
                            adec_alias_by_role,
                            var_origin_by_role,
                            raw_env_by_role,
                        );
                        known_by_role
                            .entry(party.to_string())
                            .or_default()
                            .insert(safe_msg_var.clone());
                    }
                }
                RecvExpect::AencSingle { item } => {
                    if let RecvPatternItem::BindVar(v) = item {
                        record_bound(
                            v,
                            known_by_role,
                            var_origin_by_role,
                            fixed_width_by_role,
                            adec_alias_by_role,
                            raw_env_by_role,
                        );
                    }
                    clear_role_var_state(
                        party,
                        &safe_msg_var,
                        fixed_width_by_role,
                        adec_alias_by_role,
                        var_origin_by_role,
                        raw_env_by_role,
                    );
                    known_by_role
                        .entry(party.to_string())
                        .or_default()
                        .insert(safe_msg_var.clone());
                }
                RecvExpect::RawVar => {
                    clear_role_var_state(
                        party,
                        &safe_msg_var,
                        fixed_width_by_role,
                        adec_alias_by_role,
                        var_origin_by_role,
                        raw_env_by_role,
                    );
                    known_by_role
                        .entry(party.to_string())
                        .or_default()
                        .insert(safe_msg_var.clone());
                }
            }
            recv_expect_by_role_var
                .insert((party.to_string(), safe_msg_var.clone()), expect.clone());
            role_steps.entry(party.to_string()).or_default().push(RoleStep::Recv {
                from_role: from.clone(),
                msg_var: safe_msg_var,
                expect,
            });
            received_from_sender.insert((to.clone(), si));
        }
    }
    Ok(())
}

use super::helpers::lookup_term_expr;
use super::terms::render_tamarin_term;
use crate::ir_model::{
    ModelError, ProtocolRole, RecvExpect, RecvPatternItem, RoleStep, SymTerm,
    SymbolicProtocolModel,
};
use std::collections::{BTreeMap, BTreeSet};

pub(super) struct RuleEmitCtx<'a> {
    pub(super) model: &'a SymbolicProtocolModel,
    pub(super) send_tags: &'a BTreeMap<(String, String), String>,
    pub(super) sec_by_role: &'a BTreeMap<String, Vec<(String, String)>>,
    pub(super) agree_obs: &'a [(String, String, String, Vec<String>, Vec<String>)],
    pub(super) sec_events: &'a BTreeMap<String, String>,
    pub(super) running_events: &'a BTreeMap<String, String>,
    pub(super) commit_events: &'a BTreeMap<String, String>,
    pub(super) diff_mode: bool,
}

pub(super) struct RuleOutputs {
    pub(super) emit_roles_rules: String,
    pub(super) source_out_actions: BTreeMap<String, String>,
    pub(super) source_in_checks: Vec<(String, String, String)>,
    pub(super) complete_events: Vec<(String, String)>,
    pub(super) emitted_sec_ids: BTreeSet<String>,
    pub(super) emitted_running_roles: BTreeSet<String>,
    pub(super) emitted_commit_roles: BTreeSet<String>,
    pub(super) role_count_key_vars: BTreeMap<String, BTreeSet<String>>,
    pub(super) ks_action_emitted: bool,
    pub(super) has_assert_eq: bool,
}

pub(super) struct RoleRuleState {
    pub(super) self_id: String,
    pub(super) peer_id: String,
    pub(super) env_terms: BTreeMap<String, String>,
    pub(super) recv_plaintexts: BTreeMap<String, String>,
    pub(super) fresh_vars: BTreeSet<String>,
    pub(super) bound_vars: BTreeSet<String>,
    pub(super) state_vars: Vec<String>,
    pub(super) state_known: BTreeSet<String>,
    pub(super) knows_peer: bool,
    pub(super) prev_state_fact: Option<(String, Vec<String>)>,
    pub(super) rule_idx: usize,
    pub(super) sk_loaded: bool,
    pub(super) peer_pk_loaded: bool,
    pub(super) shk_loaded: BTreeSet<String>,
}

pub(super) struct SegmentState {
    pub(super) premises: Vec<String>,
    pub(super) actions: Vec<String>,
    pub(super) conclusions: Vec<String>,
    pub(super) seg_fresh_for_sec: Vec<String>,
    pub(super) seg_recv_vars: Vec<String>,
    pub(super) pending_in_actions: Vec<String>,
    pub(super) seg_out_tag: Option<(String, String)>,
}

pub(super) fn emit_segment_step(
    step: &RoleStep,
    role: &ProtocolRole,
    ctx: &RuleEmitCtx<'_>,
    rstate: &mut RoleRuleState,
    seg_state: &mut SegmentState,
    outputs: &mut RuleOutputs,
) -> Result<(), ModelError> {
    let r_safe = &role.safe_name;
    let self_id = &rstate.self_id;
    let peer_id = &rstate.peer_id;
    match step {
        RoleStep::FreshNonce { var, .. } | RoleStep::FreshSessionKey { var } => {
            let tv = format!("~{var}");
            seg_state.premises.push(format!("Fr({tv})"));
            rstate.fresh_vars.insert(var.clone());
            rstate.bound_vars.insert(var.clone());
            rstate.env_terms.insert(var.clone(), tv.clone());
            if !rstate.state_vars.contains(&tv) {
                rstate.state_vars.push(tv.clone());
                rstate.state_known.insert(tv);
            }
            seg_state.seg_fresh_for_sec.push(var.clone());
        }
        RoleStep::Recv {
            from_role,
            msg_var,
            expect,
        } => {
            let tag = ctx
                .send_tags
                .get(&(role.name.clone(), msg_var.clone()))
                .cloned();
            let sk_var = rstate
                .env_terms
                .get(&format!("__sk_{}", role.name))
                .cloned()
                .unwrap_or_else(|| format!("sk_{}", role.safe_name.to_ascii_lowercase()));
            let in_pat = match expect {
                RecvExpect::RawVar => {
                    // Prefix with `in_` to avoid Tamarin sort clash with `$A` / `$B`!
                    let rv = format!("in_{msg_var}");
                    rstate.bound_vars.insert(rv.clone());
                    rstate.env_terms.insert(msg_var.clone(), rv.clone());
                    if !rstate.state_vars.contains(&rv) {
                        rstate.state_vars.push(rv.clone());
                    }
                    seg_state.seg_recv_vars.push(rv.clone());
                    rv
                }
                RecvExpect::AencTuple { items } => {
                    let mut parts = Vec::new();
                    let mut untagged_parts = Vec::new();
                    if let Some(t) = &tag {
                        parts.push(format!("'{t}'"));
                    }
                    for it in items {
                        let rendered_item = match it {
                            RecvPatternItem::CheckVar(v) => rstate
                                .env_terms
                                .get(v)
                                .cloned()
                                .unwrap_or_else(|| v.clone()),
                            RecvPatternItem::CheckPeer => peer_id.clone(),
                            RecvPatternItem::BindPeer => {
                                rstate.knows_peer = true;
                                if !rstate.state_vars.contains(peer_id) {
                                    rstate.state_vars.push(peer_id.clone());
                                    rstate.state_known.insert(peer_id.clone());
                                }
                                peer_id.clone()
                            }
                            RecvPatternItem::BindVar(v) => {
                                rstate.bound_vars.insert(v.clone());
                                rstate.env_terms.insert(v.clone(), v.clone());
                                if !rstate.state_vars.contains(v) {
                                    rstate.state_vars.push(v.clone());
                                }
                                seg_state.seg_recv_vars.push(v.clone());
                                v.clone()
                            }
                        };
                        untagged_parts.push(rendered_item.clone());
                        parts.push(rendered_item);
                    }
                    let plain_repr = if untagged_parts.len() == 1 {
                        untagged_parts[0].clone()
                    } else {
                        format!("<{}>", untagged_parts.join(", "))
                    };
                    rstate.recv_plaintexts.insert(msg_var.clone(), plain_repr);
                    let ct = format!("aenc(<{}>, pk({sk_var}))", parts.join(", "));
                    if let Some(t) = &tag {
                        for it in items {
                            if let RecvPatternItem::BindVar(v) = it {
                                let in_name = format!("IN_{r_safe}_{}_{v}", rstate.rule_idx);
                                seg_state
                                    .pending_in_actions
                                    .push(format!("{in_name}({v}, {ct})"));
                                outputs
                                    .source_in_checks
                                    .push((in_name, v.clone(), t.clone()));
                            }
                        }
                    }
                    let _ = from_role;
                    ct
                }
                RecvExpect::AencSingle { item } => {
                    let inner = match item {
                        RecvPatternItem::CheckVar(v) => rstate
                            .env_terms
                            .get(v)
                            .cloned()
                            .unwrap_or_else(|| v.clone()),
                        RecvPatternItem::CheckPeer => peer_id.clone(),
                        RecvPatternItem::BindPeer => {
                            rstate.knows_peer = true;
                            if !rstate.state_vars.contains(peer_id) {
                                rstate.state_vars.push(peer_id.clone());
                            }
                            peer_id.clone()
                        }
                        RecvPatternItem::BindVar(v) => {
                            rstate.bound_vars.insert(v.clone());
                            rstate.env_terms.insert(v.clone(), v.clone());
                            if !rstate.state_vars.contains(v) {
                                rstate.state_vars.push(v.clone());
                            }
                            seg_state.seg_recv_vars.push(v.clone());
                            v.clone()
                        }
                    };
                    rstate
                        .recv_plaintexts
                        .insert(msg_var.clone(), inner.clone());
                    if let Some(t) = &tag {
                        format!("aenc(<'{t}', {inner}>, pk({sk_var}))")
                    } else {
                        format!("aenc({inner}, pk({sk_var}))")
                    }
                }
                RecvExpect::PlainTuple { items } => {
                    let mut parts = Vec::new();
                    for it in items {
                        match it {
                            RecvPatternItem::CheckVar(v) => {
                                parts.push(
                                    rstate
                                        .env_terms
                                        .get(v)
                                        .cloned()
                                        .unwrap_or_else(|| v.clone()),
                                );
                            }
                            RecvPatternItem::CheckPeer => parts.push(peer_id.clone()),
                            RecvPatternItem::BindPeer => {
                                rstate.knows_peer = true;
                                if !rstate.state_vars.contains(peer_id) {
                                    rstate.state_vars.push(peer_id.clone());
                                }
                                parts.push(peer_id.clone());
                            }
                            RecvPatternItem::BindVar(v) => {
                                rstate.bound_vars.insert(v.clone());
                                rstate.env_terms.insert(v.clone(), v.clone());
                                if !rstate.state_vars.contains(v) {
                                    rstate.state_vars.push(v.clone());
                                }
                                seg_state.seg_recv_vars.push(v.clone());
                                parts.push(v.clone());
                            }
                        }
                    }
                    format!("<{}>", parts.join(", "))
                }
            };
            seg_state.premises.push(format!("In({in_pat})"));
        }
        RoleStep::Bind { var, term } => {
            // Skip redundant `x = PKE_Dec(sk, m)` since `In(aenc(...))` already matched,
            // but preserve the matched plaintext alias in `env_terms` when `var` is not
            // already resolvable (so `RoleStep::Output` referencing e.g. `nb_check`
            // never emits an unbound variable in Tamarin).
            if let SymTerm::Adec { ct, .. } = term {
                if lookup_term_expr(var, &rstate.env_terms).is_none()
                    && var
                        .strip_suffix("i_rec")
                        .and_then(|s| rstate.env_terms.get(&format!("{s}_i")))
                        .is_none()
                    && var
                        .strip_suffix("r_rec")
                        .and_then(|s| rstate.env_terms.get(&format!("{s}_r")))
                        .is_none()
                {
                    if let SymTerm::Var(ct_var) = ct.as_ref() {
                        if let Some(plain) = rstate.recv_plaintexts.get(ct_var) {
                            rstate.env_terms.insert(var.clone(), plain.clone());
                        }
                    }
                }
                return Ok(());
            }
            let tag = ctx
                .send_tags
                .get(&(role.name.clone(), var.clone()))
                .map(String::as_str);
            let rendered = render_tamarin_term(
                term,
                role,
                ctx.model,
                &rstate.env_terms,
                self_id,
                peer_id,
                tag,
                ctx.diff_mode,
            );
            rstate.env_terms.insert(var.clone(), rendered);
            rstate.bound_vars.insert(var.clone());
        }
        RoleStep::AssertEq { lhs, rhs } => {
            outputs.has_assert_eq = true;
            let lhs_t = render_tamarin_term(
                lhs,
                role,
                ctx.model,
                &rstate.env_terms,
                self_id,
                peer_id,
                None,
                ctx.diff_mode,
            );
            let rhs_t = render_tamarin_term(
                rhs,
                role,
                ctx.model,
                &rstate.env_terms,
                self_id,
                peer_id,
                None,
                ctx.diff_mode,
            );
            seg_state.actions.push(format!("Eq({lhs_t}, {rhs_t})"));
        }
        RoleStep::Send { msg_var, msg, .. } => {
            let tag = ctx
                .send_tags
                .get(&(role.name.clone(), msg_var.clone()))
                .cloned();
            let rendered = render_tamarin_term(
                msg,
                role,
                ctx.model,
                &rstate.env_terms,
                self_id,
                peer_id,
                tag.as_deref(),
                ctx.diff_mode,
            );
            if let Some(t) = tag {
                let out_name = format!("OUT_{r_safe}_{}", rstate.rule_idx);
                seg_state.actions.push(format!("{out_name}({rendered})"));
                outputs.source_out_actions.insert(t.clone(), out_name);
                seg_state.seg_out_tag = Some((t, rendered.clone()));
            }
            seg_state.conclusions.push(format!("Out({rendered})"));
        }
        RoleStep::KeystreamUse { key, nonce, .. } => {
            let k_expr = rstate
                .env_terms
                .get(key)
                .cloned()
                .unwrap_or_else(|| key.clone());
            let n_expr = rstate
                .env_terms
                .get(nonce)
                .cloned()
                .unwrap_or_else(|| nonce.clone());
            seg_state
                .actions
                .push(format!("UseKeystream({k_expr}, {n_expr})"));
            outputs.ks_action_emitted = true;
        }
        RoleStep::Output { term } => {
            let rendered = render_tamarin_term(
                term,
                role,
                ctx.model,
                &rstate.env_terms,
                self_id,
                peer_id,
                None,
                ctx.diff_mode,
            );
            seg_state
                .actions
                .push(format!("RoleOutput({self_id}, {rendered})"));
        }
        RoleStep::Verify { cond } => {
            return Err(ModelError::UnsupportedConstruct(format!(
                "unlowered RoleStep::Verify({cond:?}) reached Tamarin emission"
            )));
        }
        RoleStep::If { .. } => {
            return Err(ModelError::UnsupportedConstruct(
                "RoleStep::If reached Tamarin emission".to_string(),
            ));
        }
    }
    Ok(())
}

use super::terms::{pv_agree_tuple, pv_lookup_var, render_pv_term};
use crate::ir_model::{
    ModelError, ProtocolRole, RecvExpect, RecvPatternItem, RoleStep, SymTerm,
    SymbolicProtocolModel,
};
use std::collections::{BTreeMap, BTreeSet};

pub(super) struct RoleEmitCtx<'a> {
    pub(super) model: &'a SymbolicProtocolModel,
    pub(super) role_slugs: &'a BTreeMap<String, String>,
    pub(super) role_peers: &'a BTreeMap<String, Vec<String>>,
    pub(super) send_tags: &'a BTreeMap<(String, String), String>,
    pub(super) sec_by_role: &'a BTreeMap<String, Vec<(String, String, String)>>,
    pub(super) agree_obs: &'a [(String, String, String, Vec<String>, Vec<String>)],
    pub(super) sec_events: &'a BTreeMap<String, String>,
    pub(super) running_events: &'a BTreeMap<(String, String), String>,
    pub(super) commit_events: &'a BTreeMap<(String, String), String>,
    pub(super) complete_events: &'a BTreeMap<String, (String, usize)>,
    pub(super) output_events: &'a BTreeMap<String, String>,
    pub(super) is_multi_peer: bool,
    pub(super) swap_choice: bool,
    pub(super) diff_mode: bool,
}

pub(super) struct RoleLocalState {
    pub(super) peer_map: BTreeMap<String, (String, String)>,
    pub(super) env: BTreeMap<String, String>,
    pub(super) recv_checked_vars: BTreeMap<String, String>,
    pub(super) typed_dh_vars: BTreeSet<String>,
    pub(super) known_peers: BTreeSet<String>,
    pub(super) fetched_pks: BTreeSet<String>,
    pub(super) emitted_sec_here: BTreeSet<String>,
    pub(super) knows_any_peer: bool,
    pub(super) indent: String,
}

pub(super) struct RoleProcessOutputs {
    pub(super) role_bodies: String,
    pub(super) emitted_sec_ids: BTreeSet<String>,
    pub(super) emitted_running_pairs: BTreeSet<(String, String)>,
    pub(super) emitted_commit_pairs: BTreeSet<(String, String)>,
    pub(super) emitted_complete_roles: BTreeSet<String>,
    pub(super) role_peer_params: BTreeMap<String, Vec<String>>,
}

pub(super) fn peer_expr_for(
    role: &ProtocolRole,
    is_multi_peer: bool,
    peer_map: &BTreeMap<String, (String, String)>,
    target: &str,
    known: &BTreeSet<String>,
    knows_any: bool,
) -> Option<String> {
    if target == role.name {
        return Some("self_h".to_string());
    }
    if is_multi_peer {
        if known.contains(target) {
            peer_map.get(target).map(|(pvar, _)| pvar.clone())
        } else {
            None
        }
    } else if knows_any || known.contains(target) {
        Some("peer_h".to_string())
    } else {
        None
    }
}

pub(super) fn emit_role_step(
    step: &RoleStep,
    role: &ProtocolRole,
    ctx: &RoleEmitCtx<'_>,
    local: &mut RoleLocalState,
    outputs: &mut RoleProcessOutputs,
) -> Result<(), ModelError> {
    let peers = &ctx.role_peers[&role.name];
    let indent = &mut local.indent;
    match step {
        RoleStep::FreshNonce { var, is_dh_exp } => {
            let pv_ty = if *is_dh_exp { "exponent" } else { "bitstring" };
            if *is_dh_exp {
                local.typed_dh_vars.insert(var.clone());
            }
            outputs
                .role_bodies
                .push_str(&format!("{indent}new {var}: {pv_ty};\n"));
            local.env.insert(var.clone(), var.clone());
            if let Some(secs) = ctx.sec_by_role.get(&role.name) {
                for (ob_id, peer_r, svar) in secs {
                    if svar == var && !local.emitted_sec_here.contains(ob_id) {
                        if let Some(pexpr) = peer_expr_for(
                            role,
                            ctx.is_multi_peer,
                            &local.peer_map,
                            peer_r,
                            &local.known_peers,
                            local.knows_any_peer,
                        ) {
                            let ev = &ctx.sec_events[ob_id];
                            outputs.role_bodies.push_str(&format!(
                                "{indent}event {ev}(self_h, {pexpr}, {var});\n"
                            ));
                            local.emitted_sec_here.insert(ob_id.clone());
                            outputs.emitted_sec_ids.insert(ob_id.clone());
                        }
                    }
                }
            }
        }
        RoleStep::FreshSessionKey { var } => {
            outputs
                .role_bodies
                .push_str(&format!("{indent}new {var}: bitstring;\n"));
            local.env.insert(var.clone(), var.clone());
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
            let (recv_pvar, recv_pkvar) = if ctx.is_multi_peer {
                local
                    .peer_map
                    .get(from_role)
                    .map(|(pv, pk)| (pv.as_str(), pk.as_str()))
                    .unwrap_or(("peer_h", "pk_peer"))
            } else {
                ("peer_h", "pk_peer")
            };
            let mut bound_peer_here = false;
            let emit_peer_item = |it: &RecvPatternItem,
                                  env: &mut BTreeMap<String, String>,
                                  known_peers: &mut BTreeSet<String>,
                                  knows_any_peer: &mut bool,
                                  bound_peer_here: &mut bool|
             -> String {
                match it {
                    RecvPatternItem::CheckVar(v) => {
                        let mapped = env.get(v).cloned().unwrap_or_else(|| v.clone());
                        format!("={mapped}")
                    }
                    RecvPatternItem::CheckPeer => format!("={recv_pvar}"),
                    RecvPatternItem::BindPeer => {
                        if known_peers.contains(from_role) {
                            format!("={recv_pvar}")
                        } else {
                            known_peers.insert(from_role.clone());
                            *knows_any_peer = true;
                            *bound_peer_here = true;
                            format!("{recv_pvar}: host")
                        }
                    }
                    RecvPatternItem::BindVar(v) => {
                        env.insert(v.clone(), v.clone());
                        format!("{v}: bitstring")
                    }
                }
            };
            match expect {
                RecvExpect::RawVar => {
                    let ty = if ctx.model.has_dh { "G" } else { "bitstring" };
                    outputs
                        .role_bodies
                        .push_str(&format!("{indent}in(ov_net_ch, {msg_var}: {ty});\n"));
                    local.env.insert(msg_var.clone(), msg_var.clone());
                    if ctx.model.has_dh {
                        local.typed_dh_vars.insert(msg_var.clone());
                    }
                }
                RecvExpect::AencTuple { items } => {
                    outputs
                        .role_bodies
                        .push_str(&format!("{indent}in(ov_net_ch, {msg_var}: bitstring);\n"));
                    let mut pats = Vec::new();
                    if let Some(t) = &tag {
                        pats.push(format!("={t}"));
                    }
                    let mut payload_checked: Vec<String> = Vec::new();
                    let mut has_payload_bind = false;
                    for it in items {
                        match it {
                            RecvPatternItem::CheckVar(v) => {
                                let mapped =
                                    local.env.get(v).cloned().unwrap_or_else(|| v.clone());
                                payload_checked.push(mapped);
                            }
                            RecvPatternItem::BindVar(_) => has_payload_bind = true,
                            RecvPatternItem::CheckPeer | RecvPatternItem::BindPeer => {}
                        }
                        pats.push(emit_peer_item(
                            it,
                            &mut local.env,
                            &mut local.known_peers,
                            &mut local.knows_any_peer,
                            &mut bound_peer_here,
                        ));
                    }
                    if !has_payload_bind && !payload_checked.is_empty() {
                        let rhs = if payload_checked.len() == 1 {
                            payload_checked.remove(0)
                        } else {
                            format!("({})", payload_checked.join(", "))
                        };
                        local.recv_checked_vars.insert(msg_var.clone(), rhs);
                    }
                    outputs.role_bodies.push_str(&format!(
                        "{indent}let ({}) = adec({msg_var}, sk_self) in\n",
                        pats.join(", ")
                    ));
                }
                RecvExpect::AencSingle { item } => {
                    outputs
                        .role_bodies
                        .push_str(&format!("{indent}in(ov_net_ch, {msg_var}: bitstring);\n"));
                    if let RecvPatternItem::CheckVar(v) = item {
                        let mapped = local.env.get(v).cloned().unwrap_or_else(|| v.clone());
                        local.recv_checked_vars.insert(msg_var.clone(), mapped);
                    }
                    let inner = emit_peer_item(
                        item,
                        &mut local.env,
                        &mut local.known_peers,
                        &mut local.knows_any_peer,
                        &mut bound_peer_here,
                    );
                    if let Some(t) = &tag {
                        outputs.role_bodies.push_str(&format!(
                            "{indent}let (={t}, {inner}) = adec({msg_var}, sk_self) in\n"
                        ));
                    } else {
                        outputs.role_bodies.push_str(&format!(
                            "{indent}let ({inner}) = adec({msg_var}, sk_self) in\n"
                        ));
                    }
                }
                RecvExpect::PlainTuple { items } => {
                    outputs
                        .role_bodies
                        .push_str(&format!("{indent}in(ov_net_ch, {msg_var}: bitstring);\n"));
                    let mut pats = Vec::new();
                    for it in items {
                        pats.push(emit_peer_item(
                            it,
                            &mut local.env,
                            &mut local.known_peers,
                            &mut local.knows_any_peer,
                            &mut bound_peer_here,
                        ));
                    }
                    outputs.role_bodies.push_str(&format!(
                        "{indent}let ({}) = {msg_var} in\n",
                        pats.join(", ")
                    ));
                }
            }
            if ctx.model.has_pke && bound_peer_here && !local.fetched_pks.contains(from_role) {
                outputs.role_bodies.push_str(&format!(
                    "{indent}get pkTable(={recv_pvar}, {recv_pkvar}) in\n"
                ));
                local.fetched_pks.insert(from_role.clone());
                if !ctx.is_multi_peer {
                    for p in peers {
                        local.known_peers.insert(p.clone());
                        local.fetched_pks.insert(p.clone());
                    }
                }
            }
            // Emit pending Running event for responder right after `BindPeer` + nonces known
            for (_id, cr, rr, _vars, run_vars) in ctx.agree_obs {
                let pair = (cr.clone(), rr.clone());
                if &role.name == rr && !outputs.emitted_running_pairs.contains(&pair) {
                    if let Some(pexpr) = peer_expr_for(
                        role,
                        ctx.is_multi_peer,
                        &local.peer_map,
                        cr,
                        &local.known_peers,
                        local.knows_any_peer,
                    ) {
                        if let Some(tup) = pv_agree_tuple(run_vars, &local.env) {
                            outputs.role_bodies.push_str(&format!(
                                "{indent}event {}(self_h, {pexpr}, {tup});\n",
                                ctx.running_events[&pair]
                            ));
                            outputs.emitted_running_pairs.insert(pair);
                        }
                    }
                }
            }
        }
        RoleStep::Bind { var, term } => {
            if let SymTerm::Adec { ct, .. } = term {
                if !local.env.contains_key(var) {
                    if let SymTerm::Var(mv) = ct.as_ref() {
                        if let Some(mapped) = local.recv_checked_vars.get(mv) {
                            local.env.insert(var.clone(), mapped.clone());
                        }
                    }
                }
                return Ok(());
            }
            let tag = ctx
                .send_tags
                .get(&(role.name.clone(), var.clone()))
                .map(String::as_str);
            let rendered = render_pv_term(
                term,
                role,
                &local.peer_map,
                &local.env,
                &local.typed_dh_vars,
                tag,
                ctx.swap_choice,
                ctx.diff_mode,
            )?;
            let is_g = matches!(term, SymTerm::DhExp { .. });
            if is_g {
                local.typed_dh_vars.insert(var.clone());
            }
            outputs
                .role_bodies
                .push_str(&format!("{indent}let {var} = {rendered} in\n"));
            local.env.insert(var.clone(), var.clone());
        }
        RoleStep::AssertEq { lhs, rhs } => {
            let l = render_pv_term(
                lhs,
                role,
                &local.peer_map,
                &local.env,
                &local.typed_dh_vars,
                None,
                ctx.swap_choice,
                ctx.diff_mode,
            )?;
            let r = render_pv_term(
                rhs,
                role,
                &local.peer_map,
                &local.env,
                &local.typed_dh_vars,
                None,
                ctx.swap_choice,
                ctx.diff_mode,
            )?;
            outputs
                .role_bodies
                .push_str(&format!("{indent}if {l} = {r} then\n"));
            indent.push_str("  ");
        }
        RoleStep::Send { msg_var, msg, .. } => {
            // Emit Running before sending message if all agreed vars are bound!
            for (_id, cr, rr, _vars, run_vars) in ctx.agree_obs {
                let pair = (cr.clone(), rr.clone());
                if &role.name == rr && !outputs.emitted_running_pairs.contains(&pair) {
                    if let Some(pexpr) = peer_expr_for(
                        role,
                        ctx.is_multi_peer,
                        &local.peer_map,
                        cr,
                        &local.known_peers,
                        local.knows_any_peer,
                    ) {
                        if let Some(tup) = pv_agree_tuple(run_vars, &local.env) {
                            outputs.role_bodies.push_str(&format!(
                                "{indent}event {}(self_h, {pexpr}, {tup});\n",
                                ctx.running_events[&pair]
                            ));
                            outputs.emitted_running_pairs.insert(pair);
                        }
                    }
                }
            }
            // Emit Secrecy before sending if var is already bound and peer known
            if let Some(secs) = ctx.sec_by_role.get(&role.name) {
                for (ob_id, peer_r, svar) in secs {
                    if !local.emitted_sec_here.contains(ob_id) {
                        if let Some(pexpr) = peer_expr_for(
                            role,
                            ctx.is_multi_peer,
                            &local.peer_map,
                            peer_r,
                            &local.known_peers,
                            local.knows_any_peer,
                        ) {
                            if let Some(expr) = pv_lookup_var(svar, &local.env) {
                                let ev = &ctx.sec_events[ob_id];
                                outputs.role_bodies.push_str(&format!(
                                    "{indent}event {ev}(self_h, {pexpr}, {expr});\n"
                                ));
                                local.emitted_sec_here.insert(ob_id.clone());
                                outputs.emitted_sec_ids.insert(ob_id.clone());
                            }
                        }
                    }
                }
            }
            let tag = ctx
                .send_tags
                .get(&(role.name.clone(), msg_var.clone()))
                .cloned();
            let rendered = render_pv_term(
                msg,
                role,
                &local.peer_map,
                &local.env,
                &local.typed_dh_vars,
                tag.as_deref(),
                ctx.swap_choice,
                ctx.diff_mode,
            )?;
            outputs
                .role_bodies
                .push_str(&format!("{indent}out(ov_net_ch, {rendered});\n"));
        }
        RoleStep::Output { term } => {
            let ev = &ctx.output_events[&role.name];
            let raw_rendered = render_pv_term(
                term,
                role,
                &local.peer_map,
                &local.env,
                &local.typed_dh_vars,
                None,
                ctx.swap_choice,
                ctx.diff_mode,
            )?;
            let rendered = if ctx.model.has_dh
                && (matches!(term, SymTerm::DhExp { .. })
                    || matches!(term, SymTerm::Var(v) if local.typed_dh_vars.contains(v)))
            {
                format!("g2b({raw_rendered})")
            } else {
                raw_rendered
            };
            outputs
                .role_bodies
                .push_str(&format!("{indent}event {ev}(self_h, {rendered});\n"));
        }
        RoleStep::KeystreamUse { key, nonce, .. } => {
            let k = local.env.get(key).cloned().unwrap_or_else(|| key.clone());
            let n = local
                .env
                .get(nonce)
                .cloned()
                .unwrap_or_else(|| nonce.clone());
            outputs
                .role_bodies
                .push_str(&format!("{indent}event UseKeystream({k}, {n});\n"));
        }
        RoleStep::Verify { cond } => {
            return Err(ModelError::UnsupportedConstruct(format!(
                "unlowered RoleStep::Verify({cond:?}) reached ProVerif emission"
            )));
        }
        RoleStep::If { .. } => {
            return Err(ModelError::UnsupportedConstruct(
                "RoleStep::If reached ProVerif emission".to_string(),
            ));
        }
    }
    Ok(())
}

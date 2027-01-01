use super::helpers::{build_peer_var_map, peer_needs_prebind};
use super::role_steps::{
    emit_role_step, peer_expr_for, RoleEmitCtx, RoleLocalState, RoleProcessOutputs,
};
use super::terms::{
    collect_term_vars, is_total_pure_hoistable_term, pv_agree_tuple, pv_lookup_var,
    recv_referenced_or_bound_vars,
};
use crate::ir_model::{ModelError, ProtocolRole, RecvExpect, RoleStep};
use std::collections::{BTreeMap, BTreeSet};

/// Semantics-preserving pi-calculus commute: hoist `Recv { expect: RawVar }` ahead of
/// immediately preceding `FreshNonce`/`FreshSessionKey` steps or total pure `Bind` steps
/// whose inputs and outputs are disjoint from the received variable, secrecy-event vars,
/// and responder running-agreement vars. Prevents ProVerif 2.05 Horn-clause
/// non-termination when `new b; let B = exp(g, b)` precedes `in(ov_net_ch, A)` on DH
/// key-exchange queries.
fn hoist_raw_recvs(
    steps: &[RoleStep],
    sec_vars_for_role: &BTreeSet<&str>,
    run_vars_for_role: &BTreeSet<&str>,
) -> Vec<RoleStep> {
    let mut ordered_steps = steps.to_vec();
    let mut idx = 1usize;
    while idx < ordered_steps.len() {
        if let RoleStep::Recv {
            msg_var,
            expect: expect @ RecvExpect::RawVar,
            ..
        } = ordered_steps[idx].clone()
        {
            let recv_vars = recv_referenced_or_bound_vars(&msg_var, &expect);
            let mut j = idx;
            while j > 0 {
                let can_swap = match &ordered_steps[j - 1] {
                    RoleStep::FreshNonce { var, .. } => {
                        !recv_vars.contains(var)
                            && !sec_vars_for_role.contains(var.as_str())
                            && !run_vars_for_role.contains(var.as_str())
                    }
                    RoleStep::FreshSessionKey { var } => {
                        !recv_vars.contains(var) && !run_vars_for_role.contains(var.as_str())
                    }
                    RoleStep::Bind { var, term } => {
                        if !is_total_pure_hoistable_term(term)
                            || recv_vars.contains(var)
                            || run_vars_for_role.contains(var.as_str())
                        {
                            false
                        } else {
                            let mut bind_vars = BTreeSet::new();
                            collect_term_vars(term, &mut bind_vars);
                            bind_vars.is_disjoint(&recv_vars)
                        }
                    }
                    _ => false,
                };
                if !can_swap {
                    break;
                }
                ordered_steps.swap(j - 1, j);
                j -= 1;
            }
        }
        idx += 1;
    }
    ordered_steps
}

pub(super) fn emit_role_processes(
    ctx: &RoleEmitCtx<'_>,
) -> Result<RoleProcessOutputs, ModelError> {
    let mut outputs = RoleProcessOutputs {
        role_bodies: String::new(),
        emitted_sec_ids: BTreeSet::new(),
        emitted_running_pairs: BTreeSet::new(),
        emitted_commit_pairs: BTreeSet::new(),
        emitted_complete_roles: BTreeSet::new(),
        role_peer_params: BTreeMap::new(),
    };

    for role in &ctx.model.roles {
        let peers = &ctx.role_peers[&role.name];
        let peer_map = build_peer_var_map(peers, ctx.role_slugs, ctx.is_multi_peer)?;

        let sec_vars_for_role: BTreeSet<&str> = ctx
            .sec_by_role
            .get(&role.name)
            .into_iter()
            .flatten()
            .map(|(_, _, svar)| svar.as_str())
            .collect();
        let run_vars_for_role: BTreeSet<&str> = ctx
            .agree_obs
            .iter()
            .filter(|(_, _, rr, _, _)| rr == &role.name)
            .flat_map(|(_, _, _, _, run_vars)| run_vars.iter().map(String::as_str))
            .collect();

        let ordered_steps = hoist_raw_recvs(&role.steps, &sec_vars_for_role, &run_vars_for_role);

        let mut params = vec!["self_h: host".to_string()];
        if ctx.model.has_pke {
            params.push("sk_self: skey".to_string());
        }
        let mut prebound_peers: Vec<String> = Vec::new();
        let mut known_peers: BTreeSet<String> = BTreeSet::new();
        let mut fetched_pks: BTreeSet<String> = BTreeSet::new();
        if ctx.is_multi_peer {
            for p in peers {
                if peer_needs_prebind(&role.steps, p) {
                    prebound_peers.push(p.clone());
                    if !ctx.model.has_pke {
                        params.push(format!("{}: host", peer_map[p].0));
                        known_peers.insert(p.clone());
                    }
                }
            }
            if !ctx.model.shared_keys.is_empty() {
                for k in &ctx.model.shared_keys {
                    params.push(format!("{k}: bitstring"));
                }
            }
            if !ctx.model.has_pke {
                outputs
                    .role_peer_params
                    .insert(role.name.clone(), prebound_peers.clone());
            }
        } else {
            if !ctx.model.has_pke && role.knows_peer_initially {
                params.push("peer_h: host".to_string());
                for p in peers {
                    known_peers.insert(p.clone());
                }
            }
            if !ctx.model.shared_keys.is_empty() {
                for k in &ctx.model.shared_keys {
                    params.push(format!("{k}: bitstring"));
                }
            }
        }

        outputs
            .role_bodies
            .push_str(&format!("let Role_{}({}) =\n", role.safe_name, params.join(", ")));

        let mut env: BTreeMap<String, String> = BTreeMap::new();
        for k in &ctx.model.shared_keys {
            env.insert(k.clone(), k.clone());
        }
        let mut knows_any_peer =
            !known_peers.is_empty() || (!ctx.model.has_pke && role.knows_peer_initially);
        let indent = "  ".to_string();

        if ctx.model.has_pke {
            if ctx.is_multi_peer {
                for p in &prebound_peers {
                    let (pvar, pkvar) = &peer_map[p];
                    outputs
                        .role_bodies
                        .push_str(&format!("{indent}in(ov_net_ch, {pvar}: host);\n"));
                    outputs
                        .role_bodies
                        .push_str(&format!("{indent}get pkTable(={pvar}, {pkvar}) in\n"));
                    known_peers.insert(p.clone());
                    fetched_pks.insert(p.clone());
                    knows_any_peer = true;
                }
            } else if role.knows_peer_initially {
                outputs
                    .role_bodies
                    .push_str(&format!("{indent}in(ov_net_ch, peer_h: host);\n"));
                outputs
                    .role_bodies
                    .push_str(&format!("{indent}get pkTable(=peer_h, pk_peer) in\n"));
                for p in peers {
                    known_peers.insert(p.clone());
                    fetched_pks.insert(p.clone());
                }
                knows_any_peer = true;
            }
        }

        let mut local = RoleLocalState {
            peer_map,
            env,
            recv_checked_vars: BTreeMap::new(),
            typed_dh_vars: BTreeSet::new(),
            known_peers,
            fetched_pks,
            emitted_sec_here: BTreeSet::new(),
            knows_any_peer,
            indent,
        };

        let step_count = ordered_steps.len();
        for (si, step) in ordered_steps.iter().enumerate() {
            let is_last = si + 1 == step_count;
            emit_role_step(step, role, ctx, &mut local, &mut outputs)?;
            if is_last {
                finalize_role_last_step(role, peers, ctx, &mut local, &mut outputs);
            }
        }
        // ProVerif terminates final action with `.` (not `;`).
        if outputs.role_bodies.ends_with(";\n") {
            outputs.role_bodies.truncate(outputs.role_bodies.len() - 2);
            outputs.role_bodies.push_str(".\n\n");
        } else {
            outputs
                .role_bodies
                .push_str(&format!("{}0.\n\n", local.indent));
        }
    }

    Ok(outputs)
}

fn finalize_role_last_step(
    role: &ProtocolRole,
    peers: &[String],
    ctx: &RoleEmitCtx<'_>,
    local: &mut RoleLocalState,
    outputs: &mut RoleProcessOutputs,
) {
    let indent = &local.indent;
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
    for (_id, cr, rr, vars, _run_vars) in ctx.agree_obs {
        let pair = (cr.clone(), rr.clone());
        if &role.name == cr && !outputs.emitted_commit_pairs.contains(&pair) {
            if let Some(pexpr) = peer_expr_for(
                role,
                ctx.is_multi_peer,
                &local.peer_map,
                rr,
                &local.known_peers,
                local.knows_any_peer,
            ) {
                if let Some(tup) = pv_agree_tuple(vars, &local.env) {
                    outputs.role_bodies.push_str(&format!(
                        "{indent}event {}(self_h, {pexpr}, {tup});\n",
                        ctx.commit_events[&pair]
                    ));
                    outputs.emitted_commit_pairs.insert(pair);
                }
            }
        }
    }
    // Always emit RoleComplete_<role> AFTER all AssertEq `if l = r then` branches,
    // inside the indented guarded continuation.
    let (comp_ev, comp_arity) = &ctx.complete_events[&role.name];
    let comp_args = if ctx.is_multi_peer {
        let mut args = vec!["self_h".to_string()];
        if peers.is_empty() {
            args.push("self_h".to_string());
        } else {
            for p in peers {
                args.push(
                    peer_expr_for(
                        role,
                        ctx.is_multi_peer,
                        &local.peer_map,
                        p,
                        &local.known_peers,
                        local.knows_any_peer,
                    )
                    .unwrap_or_else(|| "self_h".to_string()),
                );
            }
        }
        debug_assert_eq!(args.len(), *comp_arity);
        args
    } else if local.knows_any_peer {
        vec!["self_h".to_string(), "peer_h".to_string()]
    } else {
        vec!["self_h".to_string(), "self_h".to_string()]
    };
    outputs
        .role_bodies
        .push_str(&format!("{indent}event {comp_ev}({});\n", comp_args.join(", ")));
    outputs.emitted_complete_roles.insert(role.name.clone());
}

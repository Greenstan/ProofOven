use super::helpers::{
    lookup_term_expr, peer_agent_var, resolve_agree_tuple, role_agent_var,
    split_role_into_rule_segments,
};
use super::rule_steps::{emit_segment_step, RoleRuleState, RuleEmitCtx, RuleOutputs, SegmentState};
use super::terms::scan_segment_needs;
use crate::ir_model::ModelError;
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn emit_role_rules(ctx: &RuleEmitCtx<'_>) -> Result<RuleOutputs, ModelError> {
    // Emit MSR rules per role
    let mut outputs = RuleOutputs {
        emit_roles_rules: String::new(),
        source_out_actions: BTreeMap::new(), // tag -> OUT action name
        source_in_checks: Vec::new(),        // (IN_name, var, tag)
        complete_events: Vec::new(),         // (role, ProtoComplete_<Role>)
        emitted_sec_ids: BTreeSet::new(),
        emitted_running_roles: BTreeSet::new(),
        emitted_commit_roles: BTreeSet::new(),
        role_count_key_vars: BTreeMap::new(),
        ks_action_emitted: false,
        has_assert_eq: false,
    };

    for role in &ctx.model.roles {
        let r_safe = &role.safe_name;
        let self_id = role_agent_var(role);
        let peer_id = peer_agent_var(role);
        let segments = split_role_into_rule_segments(&role.steps);

        let mut state_vars: Vec<String> = vec![self_id.clone()];
        let mut state_known: BTreeSet<String> = BTreeSet::new();
        state_known.insert(self_id.clone());
        let knows_peer = role.knows_peer_initially;
        if knows_peer {
            state_vars.push(peer_id.clone());
            state_known.insert(peer_id.clone());
        }
        let mut rstate = RoleRuleState {
            self_id,
            peer_id,
            env_terms: BTreeMap::new(),
            recv_plaintexts: BTreeMap::new(),
            fresh_vars: BTreeSet::new(),
            bound_vars: BTreeSet::new(),
            state_vars,
            state_known,
            knows_peer,
            prev_state_fact: None,
            rule_idx: 0usize,
            sk_loaded: false,
            peer_pk_loaded: false,
            shk_loaded: BTreeSet::new(),
        };

        for (seg_idx, seg) in segments.iter().enumerate() {
            let is_last_seg = seg_idx + 1 == segments.len();
            rstate.rule_idx += 1;
            let rule_name = format!("{r_safe}_{}", rstate.rule_idx);
            let mut seg_state = SegmentState {
                premises: Vec::new(),
                actions: Vec::new(),
                conclusions: Vec::new(),
                seg_fresh_for_sec: Vec::new(),
                seg_recv_vars: Vec::new(),
                pending_in_actions: Vec::new(),
                seg_out_tag: None,
            };

            if let Some((pname, pvars)) = &rstate.prev_state_fact {
                seg_state
                    .premises
                    .push(format!("{pname}({})", pvars.join(", ")));
            }

            let mut need_own_sk = false;
            let mut need_peer_pk = false;
            let mut seg_shks = BTreeSet::new();
            scan_segment_needs(
                seg,
                role,
                ctx.model,
                ctx.diff_mode,
                &mut need_own_sk,
                &mut need_peer_pk,
                &mut seg_shks,
            );

            if need_own_sk && !rstate.sk_loaded {
                let sk_var = format!("sk_{}", role.safe_name.to_ascii_lowercase());
                seg_state
                    .premises
                    .push(format!("!Ltk({}, {sk_var})", rstate.self_id));
                rstate.sk_loaded = true;
                if !rstate.state_vars.contains(&sk_var) {
                    rstate.state_vars.push(sk_var.clone());
                    rstate.state_known.insert(sk_var.clone());
                }
                rstate.env_terms.insert(format!("__sk_{}", role.name), sk_var);
            }

            for step in seg {
                emit_segment_step(step, role, ctx, &mut rstate, &mut seg_state, &mut outputs)?;
            }

            // Load peer public key if needed (after `BindPeer` if responder learns `$A` from `m1`).
            if need_peer_pk && !rstate.peer_pk_loaded && rstate.knows_peer {
                let pk_var = format!(
                    "pk_{}",
                    role.peer_role
                        .as_deref()
                        .unwrap_or("peer")
                        .to_ascii_lowercase()
                );
                seg_state
                    .premises
                    .push(format!("!Pk({}, {pk_var})", rstate.peer_id));
                rstate.peer_pk_loaded = true;
                rstate
                    .env_terms
                    .insert(format!("__pk_peer_{}", role.name), pk_var.clone());
                if !rstate.state_vars.contains(&pk_var) {
                    rstate.state_vars.push(pk_var);
                }
            }

            // Load shared symmetric keys if needed (ordered canonically by role index 0, 1).
            for skey in &seg_shks {
                if !rstate.shk_loaded.contains(skey) && rstate.knows_peer {
                    let (p0, p1) = if role.index == 0 {
                        (rstate.self_id.as_str(), rstate.peer_id.as_str())
                    } else {
                        (rstate.peer_id.as_str(), rstate.self_id.as_str())
                    };
                    seg_state
                        .premises
                        .push(format!("!Shk_{skey}({p0}, {p1}, {skey})"));
                    rstate.shk_loaded.insert(skey.clone());
                    rstate.env_terms.insert(skey.clone(), skey.clone());
                    if !rstate.state_vars.contains(skey) {
                        rstate.state_vars.push(skey.clone());
                    }
                }
            }

            // Resolve `pk_peer` placeholders inside `conclusions` / `actions` once `!Pk` is loaded.
            if let Some(pk_var) = rstate
                .env_terms
                .get(&format!("__pk_peer_{}", role.name))
                .cloned()
            {
                for c in &mut seg_state.conclusions {
                    *c = c.replace("__PEER_PK__", &pk_var);
                }
                for a in &mut seg_state.actions {
                    *a = a.replace("__PEER_PK__", &pk_var);
                }
            }
            if let Some((t, _)) = &seg_state.seg_out_tag {
                let _ = t;
            }

            seg_state.actions.extend(seg_state.pending_in_actions);

            // Emit `Secret_*` actions once the secret term is available in `env_terms`
            // (for Bob in NSPK/NSLPK, emit `Secret_bob_nb` right when `nb` is generated!).
            if let Some(sec_list) = ctx.sec_by_role.get(&role.name) {
                for (ob_id, var) in sec_list {
                    if outputs.emitted_sec_ids.contains(ob_id) {
                        continue;
                    }
                    if let Some(expr) = lookup_term_expr(var, &rstate.env_terms) {
                        if rstate.knows_peer
                            && (is_last_seg || seg_state.seg_fresh_for_sec.contains(var))
                        {
                            let act_name = &ctx.sec_events[ob_id];
                            seg_state.actions.push(format!(
                                "{act_name}({}, {}, {expr})",
                                rstate.self_id, rstate.peer_id
                            ));
                            outputs.emitted_sec_ids.insert(ob_id.clone());
                            outputs
                                .role_count_key_vars
                                .entry(role.name.clone())
                                .or_default()
                                .insert(var.clone());
                        }
                    }
                }
            }

            // Emit `Running_*` and `Commit_*` actions when all agreed values are bound.
            for (_ob_id, commit_role, running_role, agree_vars, run_vars) in ctx.agree_obs {
                if &role.name == running_role
                    && !outputs.emitted_running_roles.contains(running_role)
                {
                    if rstate.knows_peer {
                        if let Some(tuple_expr) = resolve_agree_tuple(run_vars, &rstate.env_terms) {
                            let rname = &ctx.running_events[running_role];
                            seg_state.actions.push(format!(
                                "{rname}({}, {}, {tuple_expr})",
                                rstate.self_id, rstate.peer_id
                            ));
                            outputs.emitted_running_roles.insert(running_role.clone());
                        }
                    }
                }
                if is_last_seg
                    && &role.name == commit_role
                    && !outputs.emitted_commit_roles.contains(commit_role)
                {
                    if rstate.knows_peer {
                        if let Some(tuple_expr) = resolve_agree_tuple(agree_vars, &rstate.env_terms)
                        {
                            let cname = &ctx.commit_events[commit_role];
                            seg_state.actions.push(format!(
                                "{cname}({}, {}, {tuple_expr})",
                                rstate.self_id, rstate.peer_id
                            ));
                            outputs.emitted_commit_roles.insert(commit_role.clone());
                        }
                    }
                }
            }

            if is_last_seg && rstate.knows_peer {
                let comp = format!("ProtoComplete_{r_safe}");
                seg_state
                    .actions
                    .push(format!("{comp}({}, {})", rstate.self_id, rstate.peer_id));
                outputs.complete_events.push((role.name.clone(), comp));
            }

            if !is_last_seg {
                let next_state = format!("St_{r_safe}_{}", rstate.rule_idx);
                // Clean state variables to those actually defined and needed
                let clean_state: Vec<String> = rstate
                    .state_vars
                    .iter()
                    .filter(|v| {
                        v.starts_with('$')
                            || v.starts_with('~')
                            || rstate.bound_vars.contains(*v)
                            || v.starts_with("sk_")
                            || v.starts_with("pk_")
                            || ctx.model.shared_keys.contains(*v)
                    })
                    .cloned()
                    .collect();
                seg_state
                    .conclusions
                    .push(format!("{next_state}({})", clean_state.join(", ")));
                rstate.prev_state_fact = Some((next_state, clean_state));
            }

            outputs
                .emit_roles_rules
                .push_str(&format!("rule {rule_name}:\n"));
            outputs
                .emit_roles_rules
                .push_str(&format!("  [ {} ]\n", seg_state.premises.join(", ")));
            if seg_state.actions.is_empty() {
                outputs.emit_roles_rules.push_str("  -->\n");
            } else {
                outputs.emit_roles_rules.push_str(&format!(
                    "  --[ {} ]->\n",
                    seg_state.actions.join(", ")
                ));
            }
            outputs
                .emit_roles_rules
                .push_str(&format!("  [ {} ]\n\n", seg_state.conclusions.join(", ")));
        }
    }

    Ok(outputs)
}

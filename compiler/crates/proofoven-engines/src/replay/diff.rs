use super::distinguish::distinguish_worlds;
use super::eval::eval_term;
use super::recv::match_recv_pattern;
use super::state::{
    honest_agents, honest_peer_for, initial_knowledge, lookup_env_var, make_session, EvalOutcome,
    SessionState,
};
use super::terms::{saturate_intruder, DTerm, DISHONEST_I};
use super::ReplayVerification;
use crate::ir_model::{RecvExpect, RoleStep, SymTerm, SymbolicProtocolModel};
use crate::status::ParsedAttackWitness;
use std::collections::BTreeSet;

/// Concretely execute Left (`diff(L, R) -> L`) and Right (`diff(L, R) -> R`) projections
/// of `model.roles` and check whether an adversary distinguisher test separates them.
pub(super) fn replay_diff_divergence(
    model: &SymbolicProtocolModel,
    witness: &ParsedAttackWitness,
) -> ReplayVerification {
    if !model.has_diff {
        return ReplayVerification {
            engine: witness.engine.clone(),
            property: witness.property.clone(),
            reexecuted_verified: false,
            replay_steps: Vec::new(),
            derived_term: None,
            failure_reason: Some("protocol model contains no diff(L, R) site".to_string()),
        };
    }

    let (outs_l, know_l) = match execute_diff_projection(model, true) {
        Ok(r) => r,
        Err(reason) => {
            return ReplayVerification {
                engine: witness.engine.clone(),
                property: witness.property.clone(),
                reexecuted_verified: false,
                replay_steps: Vec::new(),
                derived_term: None,
                failure_reason: Some(reason),
            };
        }
    };
    let (outs_r, know_r) = match execute_diff_projection(model, false) {
        Ok(r) => r,
        Err(reason) => {
            return ReplayVerification {
                engine: witness.engine.clone(),
                property: witness.property.clone(),
                reexecuted_verified: false,
                replay_steps: Vec::new(),
                derived_term: None,
                failure_reason: Some(reason),
            };
        }
    };

    if let Some(reason) = distinguish_worlds(&outs_l, &know_l, &outs_r, &know_r) {
        let mut steps = vec![format!(
            "Left outputs: [{}]",
            outs_l.iter().map(DTerm::render).collect::<Vec<_>>().join(", ")
        )];
        steps.push(format!(
            "Right outputs: [{}]",
            outs_r.iter().map(DTerm::render).collect::<Vec<_>>().join(", ")
        ));
        steps.push(format!("CONFIRMED distinguisher: {reason}"));
        ReplayVerification {
            engine: witness.engine.clone(),
            property: witness.property.clone(),
            reexecuted_verified: true,
            replay_steps: steps,
            derived_term: Some(reason),
            failure_reason: None,
        }
    } else {
        ReplayVerification {
            engine: witness.engine.clone(),
            property: witness.property.clone(),
            reexecuted_verified: false,
            replay_steps: vec![
                format!(
                    "Left outputs: [{}]",
                    outs_l.iter().map(DTerm::render).collect::<Vec<_>>().join(", ")
                ),
                format!(
                    "Right outputs: [{}]",
                    outs_r.iter().map(DTerm::render).collect::<Vec<_>>().join(", ")
                ),
            ],
            derived_term: None,
            failure_reason: Some(
                "no concrete adversary distinguisher separated Left and Right projections"
                    .to_string(),
            ),
        }
    }
}

fn execute_diff_projection(
    model: &SymbolicProtocolModel,
    left: bool,
) -> Result<(Vec<DTerm>, BTreeSet<DTerm>), String> {
    let agents = honest_agents(model);
    let mut know = initial_knowledge(model);
    let mut sessions: Vec<SessionState> = model
        .roles
        .iter()
        .enumerate()
        .map(|(idx, _)| {
            let peer = honest_peer_for(model, &agents, idx);
            make_session(model, idx, idx, &agents[idx], peer)
        })
        .collect();
    let mut outs = Vec::new();
    let mut progressed = true;
    while progressed {
        progressed = false;
        for si in 0..sessions.len() {
            let role = &model.roles[sessions[si].role_idx];
            if sessions[si].pc >= role.steps.len() {
                continue;
            }
            let step = role.steps[sessions[si].pc].clone();
            match step {
                RoleStep::FreshNonce { var, .. } | RoleStep::FreshSessionKey { var } => {
                    let val = DTerm::Fresh {
                        role: role.name.clone(),
                        session: sessions[si].id,
                        var: var.clone(),
                    };
                    sessions[si].env.insert(var, val);
                    sessions[si].pc += 1;
                    progressed = true;
                }
                RoleStep::Bind { var, term } => {
                    if let SymTerm::Adec { ct, .. } = &term {
                        if let SymTerm::Var(ct_v) = ct.as_ref() {
                            if sessions[si].recv_unpacked_vars.contains(ct_v) {
                                sessions[si].pc += 1;
                                progressed = true;
                                continue;
                            }
                        }
                    }
                    let EvalOutcome::Ok(val) = eval_term(&term, role, &sessions[si], model, Some(left))
                    else {
                        return Ok((outs, know));
                    };
                    sessions[si].env.insert(var, val);
                    sessions[si].pc += 1;
                    progressed = true;
                }
                RoleStep::AssertEq { lhs, rhs } => {
                    let (EvalOutcome::Ok(l), EvalOutcome::Ok(r)) = (
                        eval_term(&lhs, role, &sessions[si], model, Some(left)),
                        eval_term(&rhs, role, &sessions[si], model, Some(left)),
                    ) else {
                        return Ok((outs, know));
                    };
                    if l != r {
                        return Ok((outs, know));
                    }
                    sessions[si].pc += 1;
                    progressed = true;
                }
                RoleStep::Send { msg, .. } => {
                    let EvalOutcome::Ok(wire) = eval_term(&msg, role, &sessions[si], model, Some(left))
                    else {
                        return Ok((outs, know));
                    };
                    outs.push(wire.clone());
                    know.insert(wire);
                    know = saturate_intruder(&know);
                    sessions[si].pc += 1;
                    progressed = true;
                }
                RoleStep::Recv {
                    msg_var, expect, ..
                } => {
                    if let Some(cand) = know
                        .iter()
                        .find(|t| match_recv_pattern(&expect, t, &sessions[si]).is_some())
                        .cloned()
                    {
                        if let Some((new_peer, binds)) =
                            match_recv_pattern(&expect, &cand, &sessions[si])
                        {
                            if sessions[si].peer_agent.is_none() {
                                sessions[si].peer_agent = new_peer;
                            }
                            if sessions[si].peer_agent.as_deref() == Some(DISHONEST_I) {
                                sessions[si].interacted_with_dishonest = true;
                            }
                            sessions[si].env.insert(msg_var.clone(), cand);
                            if matches!(
                                expect,
                                RecvExpect::AencTuple { .. } | RecvExpect::AencSingle { .. }
                            ) {
                                sessions[si].recv_unpacked_vars.insert(msg_var);
                            }
                            for (k, v) in binds {
                                sessions[si].env.insert(k, v);
                            }
                            sessions[si].pc += 1;
                            progressed = true;
                        }
                    }
                }
                RoleStep::KeystreamUse { key, nonce, plaintext, .. } => {
                    let k_val = lookup_env_var(&sessions[si].env, &key)
                        .cloned()
                        .unwrap_or_else(|| DTerm::Const(key));
                    let n_val = lookup_env_var(&sessions[si].env, &nonce)
                        .cloned()
                        .unwrap_or_else(|| DTerm::Const(nonce));
                    let ks = DTerm::Hash(Box::new(DTerm::Tuple(vec![k_val, n_val])));
                    let pt = plaintext
                        .map(DTerm::Const)
                        .unwrap_or_else(|| DTerm::Const("pt".to_string()));
                    let ct = DTerm::xor_canonical(pt, ks);
                    outs.push(ct.clone());
                    know.insert(ct);
                    know = saturate_intruder(&know);
                    sessions[si].pc += 1;
                    progressed = true;
                }
                RoleStep::Output { .. } => {
                    sessions[si].pc += 1;
                    progressed = true;
                }
                RoleStep::Verify { .. } | RoleStep::If { .. } => {
                    return Err("unsupported Verify/If in diff projection replay".to_string());
                }
            }
        }
    }
    Ok((outs, know))
}

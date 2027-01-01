use super::eval::eval_term;
use super::recv::{match_recv_pattern, recv_candidates};
use super::state::{
    initial_knowledge, lookup_env_var, resolve_tuple, EmittedEvent, EvalOutcome, KsRecord,
    ReplayGoal, SessionState, SimState,
};
use super::terms::{
    can_derive, saturate_intruder, DTerm, DISHONEST_I, MAX_DERIVE_DEPTH, MAX_DFS_NODES,
};
use crate::ir_model::{ProtocolRole, RecvExpect, RoleStep, SymTerm, SymbolicProtocolModel};
use std::collections::BTreeMap;

/// Advance all non-`Recv` steps across active sessions until every session is
/// either blocked on `Recv`, finished, or aborted. Returns `false` if a session aborted.
fn advance_deterministic(
    model: &SymbolicProtocolModel,
    state: &mut SimState,
    goal: &ReplayGoal<'_>,
) -> bool {
    let mut progressed = true;
    while progressed {
        progressed = false;
        for si in 0..state.sessions.len() {
            let role_idx = state.sessions[si].role_idx;
            let role = &model.roles[role_idx];
            if state.sessions[si].pc >= role.steps.len() {
                continue;
            }
            let step = role.steps[state.sessions[si].pc].clone();
            match step {
                RoleStep::Recv { .. } => {
                    // Check if a session already has peer + vars ready to emit Running before waiting
                    maybe_emit_running(role, &mut state.sessions[si], &mut state.events, goal, &mut state.trace);
                }
                RoleStep::FreshNonce { var, .. } | RoleStep::FreshSessionKey { var } => {
                    let val = DTerm::Fresh {
                        role: role.name.clone(),
                        session: state.sessions[si].id,
                        var: var.clone(),
                    };
                    state.sessions[si].env.insert(var.clone(), val.clone());
                    state.trace.push(format!(
                        "{}#{} fresh {} = {}",
                        role.name,
                        state.sessions[si].id,
                        var,
                        val.render()
                    ));
                    state.sessions[si].pc += 1;
                    progressed = true;
                }
                RoleStep::Bind { var, term } => {
                    // For `AencTuple`/`AencSingle`, `match_recv_pattern` already verified
                    // decryption under `sk_self` and bound the unpacked tuple elements.
                    if let SymTerm::Adec { ct, .. } = &term {
                        if let SymTerm::Var(ct_v) = ct.as_ref() {
                            if state.sessions[si].recv_unpacked_vars.contains(ct_v) {
                                state.sessions[si].pc += 1;
                                progressed = true;
                                continue;
                            }
                        }
                    }
                    match eval_term(&term, role, &state.sessions[si], model, None) {
                        EvalOutcome::Ok(val) => {
                            state.sessions[si].env.insert(var, val);
                            state.sessions[si].pc += 1;
                            progressed = true;
                        }
                        EvalOutcome::Fail => return false,
                    }
                }
                RoleStep::AssertEq { lhs, rhs } => {
                    let EvalOutcome::Ok(l) = eval_term(&lhs, role, &state.sessions[si], model, None)
                    else {
                        return false;
                    };
                    let EvalOutcome::Ok(r) = eval_term(&rhs, role, &state.sessions[si], model, None)
                    else {
                        return false;
                    };
                    if l != r {
                        return false;
                    }
                    state.trace.push(format!(
                        "{}#{} assert {} == {} OK",
                        role.name,
                        state.sessions[si].id,
                        l.render(),
                        r.render()
                    ));
                    state.sessions[si].pc += 1;
                    progressed = true;
                }
                RoleStep::Verify { .. } | RoleStep::If { .. } => {
                    return false;
                }
                RoleStep::Send { msg, .. } => {
                    maybe_emit_running(role, &mut state.sessions[si], &mut state.events, goal, &mut state.trace);
                    let EvalOutcome::Ok(wire) =
                        eval_term(&msg, role, &state.sessions[si], model, None)
                    else {
                        return false;
                    };
                    state.trace.push(format!(
                        "{}#{} (peer={}) -> Out({})",
                        role.name,
                        state.sessions[si].id,
                        state.sessions[si].peer_agent.as_deref().unwrap_or("?"),
                        wire.render()
                    ));
                    state.know.insert(wire);
                    state.know = saturate_intruder(&state.know);
                    state.sessions[si].pc += 1;
                    progressed = true;
                }
                RoleStep::KeystreamUse {
                    key,
                    nonce,
                    label,
                    plaintext,
                } => {
                    let k_val = lookup_env_var(&state.sessions[si].env, &key)
                        .cloned()
                        .unwrap_or_else(|| DTerm::Const(key.clone()));
                    let n_val = lookup_env_var(&state.sessions[si].env, &nonce)
                        .cloned()
                        .unwrap_or_else(|| DTerm::Const(nonce.clone()));
                    let ks = DTerm::Hash(Box::new(DTerm::Tuple(vec![k_val.clone(), n_val.clone()])));
                    let pt = plaintext
                        .as_deref()
                        .map(|p| DTerm::Const(p.to_string()))
                        .unwrap_or_else(|| DTerm::Const(format!("pt_{label}")));
                    let ct = DTerm::xor_canonical(pt, ks);
                    state.know.insert(ct.clone());
                    state.know = saturate_intruder(&state.know);
                    state.trace.push(format!(
                        "{}#{} UseKeystream(key={}, nonce={}, label={label}) -> ct={}",
                        role.name,
                        state.sessions[si].id,
                        k_val.render(),
                        n_val.render(),
                        ct.render()
                    ));
                    state.ks_events.push(KsRecord {
                        role_name: role.name.clone(),
                        session: state.sessions[si].id,
                        key: k_val,
                        nonce: n_val,
                        label,
                        plaintext,
                    });
                    state.sessions[si].pc += 1;
                    progressed = true;
                }
                RoleStep::Output { .. } => {
                    state.sessions[si].pc += 1;
                    progressed = true;
                }
            }

            if state.sessions[si].pc >= role.steps.len() {
                maybe_emit_running(role, &mut state.sessions[si], &mut state.events, goal, &mut state.trace);
                maybe_emit_commit(role, &mut state.sessions[si], &mut state.events, goal, &mut state.trace);
            }
        }
    }
    true
}

fn maybe_emit_running(
    role: &ProtocolRole,
    sess: &mut SessionState,
    events: &mut Vec<EmittedEvent>,
    goal: &ReplayGoal<'_>,
    trace: &mut Vec<String>,
) {
    let ReplayGoal::InjectiveAgreement {
        running_role,
        run_vars,
        ..
    } = goal
    else {
        return;
    };
    if sess.emitted_running || role.name != *running_role {
        return;
    }
    let Some(peer) = sess.peer_agent.clone() else {
        return;
    };
    if let Some(tuple) = resolve_tuple(run_vars, &sess.env) {
        sess.emitted_running = true;
        trace.push(format!(
            "EVENT Running({}, {}, {})",
            sess.self_agent,
            peer,
            tuple.render()
        ));
        events.push(EmittedEvent {
            is_commit: false,
            role_name: role.name.clone(),
            self_agent: sess.self_agent.clone(),
            peer_agent: peer,
            interacted_with_dishonest: sess.interacted_with_dishonest,
            tuple,
        });
    }
}

fn maybe_emit_commit(
    role: &ProtocolRole,
    sess: &mut SessionState,
    events: &mut Vec<EmittedEvent>,
    goal: &ReplayGoal<'_>,
    trace: &mut Vec<String>,
) {
    let ReplayGoal::InjectiveAgreement {
        commit_role,
        commit_vars,
        ..
    } = goal
    else {
        return;
    };
    if sess.emitted_commit || role.name != *commit_role {
        return;
    }
    let Some(peer) = sess.peer_agent.clone() else {
        return;
    };
    if let Some(tuple) = resolve_tuple(commit_vars, &sess.env) {
        sess.emitted_commit = true;
        trace.push(format!(
            "EVENT Commit({}, {}, {})",
            sess.self_agent,
            peer,
            tuple.render()
        ));
        events.push(EmittedEvent {
            is_commit: true,
            role_name: role.name.clone(),
            self_agent: sess.self_agent.clone(),
            peer_agent: peer,
            interacted_with_dishonest: sess.interacted_with_dishonest,
            tuple,
        });
    }
}

/// Evaluate whether `state` concretely violates `goal`.
fn check_goal(state: &SimState, goal: &ReplayGoal<'_>) -> Option<(String, Vec<String>)> {
    match goal {
        ReplayGoal::Secrecy {
            target_role,
            target_var,
        } => {
            for sess in &state.sessions {
                // Must be THAT exact role on an honest session (neither self nor peer is DishonestI)!
                if !sess.honest_session
                    || sess.interacted_with_dishonest
                    || sess.self_agent == DISHONEST_I
                {
                    continue;
                }
                if sess.peer_agent.as_deref() == Some(DISHONEST_I) || sess.peer_agent.is_none() {
                    continue;
                }
                if sess.role_idx_matches_name() != *target_role {
                    continue;
                }
                if let Some(secret) = lookup_env_var(&sess.env, target_var) {
                    if can_derive(&state.know, secret, MAX_DERIVE_DEPTH) {
                        let mut steps = state.trace.clone();
                        steps.push(format!(
                            "CONFIRMED secrecy break: Dolev-Yao intruder derived {} for honest `{}`#{} (peer={})",
                            secret.render(),
                            target_role,
                            sess.id,
                            sess.peer_agent.as_deref().unwrap_or("?")
                        ));
                        return Some((secret.render(), steps));
                    }
                }
            }
            None
        }
        ReplayGoal::InjectiveAgreement {
            commit_role,
            running_role,
            ..
        } => {
            // Count honest Running(peer, self, tuple) vs Commit(self, peer, tuple).
            let mut running_counts: BTreeMap<(String, String, DTerm), usize> = BTreeMap::new();
            let mut commit_counts: BTreeMap<(String, String, DTerm), usize> = BTreeMap::new();
            for ev in &state.events {
                if ev.interacted_with_dishonest
                    || ev.self_agent == DISHONEST_I
                    || ev.peer_agent == DISHONEST_I
                {
                    continue;
                }
                if !ev.is_commit && ev.role_name == *running_role {
                    *running_counts
                        .entry((ev.self_agent.clone(), ev.peer_agent.clone(), ev.tuple.clone()))
                        .or_insert(0) += 1;
                } else if ev.is_commit && ev.role_name == *commit_role {
                    *commit_counts
                        .entry((ev.self_agent.clone(), ev.peer_agent.clone(), ev.tuple.clone()))
                        .or_insert(0) += 1;
                }
            }
            for ((self_a, peer_a, tup), c_cnt) in commit_counts {
                let r_cnt = running_counts
                    .get(&(peer_a.clone(), self_a.clone(), tup.clone()))
                    .copied()
                    .unwrap_or(0);
                if c_cnt > r_cnt {
                    let mut steps = state.trace.clone();
                    steps.push(format!(
                        "CONFIRMED injective agreement break: {c_cnt} Commit({self_a}, {peer_a}, {}) vs {r_cnt} prior Running({peer_a}, {self_a}, {})",
                        tup.render(),
                        tup.render()
                    ));
                    return Some((tup.render(), steps));
                }
            }
            None
        }
        ReplayGoal::KeystreamUnique => {
            let mut seen: BTreeMap<(DTerm, DTerm), &KsRecord> = BTreeMap::new();
            for rec in &state.ks_events {
                let key_pair = (rec.key.clone(), rec.nonce.clone());
                if let Some(prev) = seen.insert(key_pair.clone(), rec) {
                    let mut steps = state.trace.clone();
                    if let (Some(p1), Some(p2)) = (&prev.plaintext, &rec.plaintext) {
                        let expected_xor = DTerm::xor_canonical(
                            DTerm::Const(p1.clone()),
                            DTerm::Const(p2.clone()),
                        );
                        if state.know.contains(&expected_xor) {
                            steps.push(format!(
                                "Dolev-Yao intruder cancels keystream: ct1 XOR ct2 = {}",
                                expected_xor.render()
                            ));
                        }
                    }
                    steps.push(format!(
                        "CONFIRMED keystream reuse between `{}#{}` ({}) and `{}#{}` ({}) on ({}, {})",
                        prev.role_name,
                        prev.session,
                        prev.label,
                        rec.role_name,
                        rec.session,
                        rec.label,
                        rec.key.render(),
                        rec.nonce.render()
                    ));
                    return Some((
                        format!("({}, {})", rec.key.render(), rec.nonce.render()),
                        steps,
                    ));
                }
            }
            None
        }
    }
}

fn dfs_search(
    model: &SymbolicProtocolModel,
    state: SimState,
    goal: &ReplayGoal<'_>,
    nodes_left: &mut usize,
) -> Option<(String, Vec<String>)> {
    if *nodes_left == 0 {
        return None;
    }
    *nodes_left -= 1;

    let mut cur = state;
    if !advance_deterministic(model, &mut cur, goal) {
        return None;
    }
    if let Some(hit) = check_goal(&cur, goal) {
        return Some(hit);
    }

    // Branch on each session currently blocked at `RoleStep::Recv`.
    for si in 0..cur.sessions.len() {
        let role_idx = cur.sessions[si].role_idx;
        let role = &model.roles[role_idx];
        if cur.sessions[si].pc >= role.steps.len() {
            continue;
        }
        let RoleStep::Recv {
            msg_var, expect, ..
        } = &role.steps[cur.sessions[si].pc]
        else {
            continue;
        };
        let cands = recv_candidates(model, &cur.sessions[si], &cur.know, expect);
        for cand in cands {
            if *nodes_left == 0 {
                return None;
            }
            let Some((new_peer, binds)) = match_recv_pattern(expect, &cand, &cur.sessions[si])
            else {
                continue;
            };
            let mut next = cur.clone();
            if next.sessions[si].peer_agent.is_none() {
                next.sessions[si].peer_agent = new_peer;
            }
            if next.sessions[si].peer_agent.as_deref() == Some(DISHONEST_I) {
                next.sessions[si].interacted_with_dishonest = true;
            }
            next.sessions[si].env.insert(msg_var.clone(), cand.clone());
            if matches!(
                expect,
                RecvExpect::AencTuple { .. } | RecvExpect::AencSingle { .. }
            ) {
                next.sessions[si].recv_unpacked_vars.insert(msg_var.clone());
            }
            for (k, v) in binds {
                next.sessions[si].env.insert(k, v);
            }
            next.trace.push(format!(
                "{}#{} <- In({}) (peer={})",
                role.name,
                next.sessions[si].id,
                cand.render(),
                next.sessions[si].peer_agent.as_deref().unwrap_or("?")
            ));
            next.sessions[si].pc += 1;
            if let Some(hit) = dfs_search(model, next, goal, nodes_left) {
                return Some(hit);
            }
        }
    }
    None
}

pub(super) enum ScheduleOutcome {
    Found(String, Vec<String>),
    NotFound { budget_exhausted: bool },
}

pub(super) fn run_schedules(
    model: &SymbolicProtocolModel,
    schedules: Vec<Vec<SessionState>>,
    goal: &ReplayGoal<'_>,
) -> ScheduleOutcome {
    let base_know = initial_knowledge(model);
    let mut budget_exhausted = false;
    for sessions in schedules {
        // Kimi:RT-6-17: each schedule gets its own fresh MAX_DFS_NODES budget so an
        // expensive earlier schedule cannot starve later MitM/replay schedules.
        let mut nodes_left = MAX_DFS_NODES;
        let state = SimState {
            sessions,
            know: base_know.clone(),
            events: Vec::new(),
            ks_events: Vec::new(),
            trace: Vec::new(),
        };
        if let Some((derived, steps)) = dfs_search(model, state, goal, &mut nodes_left) {
            return ScheduleOutcome::Found(derived, steps);
        }
        if nodes_left == 0 {
            budget_exhausted = true;
        }
    }
    ScheduleOutcome::NotFound { budget_exhausted }
}

use super::terms::{DTerm, DISHONEST_I};
use crate::ir_model::{SymbolicProtocolModel, ThreatModel};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone)]
pub(super) struct SessionState {
    pub(super) id: usize,
    pub(super) role_idx: usize,
    pub(super) self_agent: String,
    pub(super) peer_agent: Option<String>,
    pub(super) pc: usize,
    pub(super) env: BTreeMap<String, DTerm>,
    pub(super) recv_unpacked_vars: BTreeSet<String>,
    pub(super) emitted_running: bool,
    pub(super) emitted_commit: bool,
    pub(super) honest_session: bool,
    /// Kimi:RT-3-2: permanently tainted once this session is initialized with or binds a
    /// dishonest peer (e.g. `DishonestI`) or runs as `DishonestI`.
    pub(super) interacted_with_dishonest: bool,
}

#[derive(Debug, Clone)]
pub(super) struct EmittedEvent {
    pub(super) is_commit: bool,
    pub(super) role_name: String,
    pub(super) self_agent: String,
    pub(super) peer_agent: String,
    pub(super) interacted_with_dishonest: bool,
    pub(super) tuple: DTerm,
}

#[derive(Debug, Clone)]
pub(super) struct KsRecord {
    pub(super) role_name: String,
    pub(super) session: usize,
    pub(super) key: DTerm,
    pub(super) nonce: DTerm,
    pub(super) label: String,
    pub(super) plaintext: Option<String>,
}

#[derive(Debug, Clone)]
pub(super) struct SimState {
    pub(super) sessions: Vec<SessionState>,
    pub(super) know: BTreeSet<DTerm>,
    pub(super) events: Vec<EmittedEvent>,
    pub(super) ks_events: Vec<KsRecord>,
    pub(super) trace: Vec<String>,
}

#[derive(Debug, Clone)]
pub(super) enum ReplayGoal<'a> {
    Secrecy {
        target_role: &'a str,
        target_var: &'a str,
    },
    InjectiveAgreement {
        commit_role: &'a str,
        running_role: &'a str,
        commit_vars: &'a [String],
        run_vars: &'a [String],
    },
    KeystreamUnique,
}

pub(super) enum EvalOutcome {
    Ok(DTerm),
    Fail,
}

pub(super) fn honest_agents(model: &SymbolicProtocolModel) -> Vec<String> {
    let mut out: Vec<String> = model.roles.iter().map(|r| r.name.clone()).collect();
    if out.len() == 1 {
        out.push("Peer".to_string());
    }
    out
}

pub(super) fn initial_knowledge(model: &SymbolicProtocolModel) -> BTreeSet<DTerm> {
    let agents = honest_agents(model);
    let malicious = model.threat == ThreatModel::MaliciousActive;
    let mut know = BTreeSet::new();

    for a in &agents {
        know.insert(DTerm::Agent(a.clone()));
    }
    for pm in &model.public_msgs {
        know.insert(DTerm::Const(pm.clone()));
    }
    if model.has_pke || model.has_sign {
        for a in &agents {
            know.insert(DTerm::Pk(Box::new(DTerm::Sk(a.clone()))));
        }
        if malicious {
            // ONLY dishonest insider `I`'s long-term secret key is revealed!
            know.insert(DTerm::Agent(DISHONEST_I.to_string()));
            know.insert(DTerm::Pk(Box::new(DTerm::Sk(DISHONEST_I.to_string()))));
            know.insert(DTerm::Sk(DISHONEST_I.to_string()));
        }
    } else if malicious {
        know.insert(DTerm::Agent(DISHONEST_I.to_string()));
    }

    if malicious {
        for k in &model.shared_keys {
            for a in &agents {
                know.insert(canonical_shk(model, k, a, DISHONEST_I));
            }
        }
        if model.has_dh {
            let atk_e = DTerm::Fresh {
                role: "Adv".to_string(),
                session: 0,
                var: "atk_e".to_string(),
            };
            know.insert(atk_e.clone());
            know.insert(DTerm::Dh { exps: vec![atk_e] });
        }
        know.insert(DTerm::Fresh {
            role: "Adv".to_string(),
            session: 0,
            var: "atk_n".to_string(),
        });
    }

    know
}

pub(super) fn canonical_shk(model: &SymbolicProtocolModel, key_name: &str, p1: &str, p2: &str) -> DTerm {
    let r0 = model.roles.first().map(|r| r.name.as_str()).unwrap_or("");
    let (a, b) = if p1 == r0 || (p2 != r0 && p1 <= p2) {
        (p1.to_string(), p2.to_string())
    } else {
        (p2.to_string(), p1.to_string())
    };
    DTerm::Shk {
        key_name: key_name.to_string(),
        a,
        b,
    }
}

pub(super) fn lookup_env_var<'a>(env: &'a BTreeMap<String, DTerm>, var: &str) -> Option<&'a DTerm> {
    if let Some(v) = env.get(var) {
        return Some(v);
    }
    if let Some(stem) = var.strip_suffix("_rec") {
        if let Some(v) = env.get(stem) {
            return Some(v);
        }
    }
    if let Some(stem) = var.strip_suffix("i_rec") {
        if let Some(v) = env.get(&format!("{stem}_i")) {
            return Some(v);
        }
    }
    if let Some(stem) = var.strip_suffix("r_rec") {
        if let Some(v) = env.get(&format!("{stem}_r")) {
            return Some(v);
        }
    }
    None
}

pub(super) fn resolve_tuple(vars: &[String], env: &BTreeMap<String, DTerm>) -> Option<DTerm> {
    let mut parts = Vec::with_capacity(vars.len());
    for v in vars {
        parts.push(lookup_env_var(env, v)?.clone());
    }
    if parts.len() == 1 {
        Some(parts.remove(0))
    } else {
        Some(DTerm::Tuple(parts))
    }
}

impl SessionState {
    pub(super) fn role_idx_matches_name(&self) -> String {
        self.env
            .get("__role_name")
            .and_then(|t| match t {
                DTerm::Const(s) => Some(s.clone()),
                _ => None,
            })
            .unwrap_or_default()
    }
}

pub(super) fn make_session(
    model: &SymbolicProtocolModel,
    id: usize,
    role_idx: usize,
    self_agent: &str,
    init_peer: Option<&str>,
) -> SessionState {
    let role = &model.roles[role_idx];
    let peer_agent = if role.knows_peer_initially {
        init_peer.map(ToOwned::to_owned)
    } else {
        None
    };
    let mut env = BTreeMap::new();
    env.insert("__role_name".to_string(), DTerm::Const(role.name.clone()));
    let interacted_with_dishonest =
        self_agent == DISHONEST_I || peer_agent.as_deref() == Some(DISHONEST_I);
    SessionState {
        id,
        role_idx,
        self_agent: self_agent.to_string(),
        peer_agent,
        pc: 0,
        env,
        recv_unpacked_vars: BTreeSet::new(),
        emitted_running: false,
        emitted_commit: false,
        honest_session: self_agent != DISHONEST_I,
        interacted_with_dishonest,
    }
}

pub(super) fn honest_peer_for<'a>(
    model: &'a SymbolicProtocolModel,
    agents: &'a [String],
    r_idx: usize,
) -> Option<&'a str> {
    let role = &model.roles[r_idx];
    if let Some(peer_name) = role.peer_role.as_deref() {
        if let Some(pi) = model.roles.iter().position(|r| r.name == peer_name) {
            return Some(agents[pi].as_str());
        }
        return Some(peer_name);
    }
    Some(agents[(r_idx + 1) % agents.len()].as_str())
}

pub(super) fn build_attack_schedules(model: &SymbolicProtocolModel) -> Vec<Vec<SessionState>> {
    let agents = honest_agents(model);
    let n = model.roles.len();
    let malicious = model.threat == ThreatModel::MaliciousActive;
    let mut schedules = Vec::new();

    if n == 1 {
        schedules.push(vec![make_session(model, 0, 0, &agents[0], Some(&agents[1]))]);
        return schedules;
    }

    // DS:EXT-GW5-06: Schedule 1 covers ALL roles 0..n honestly (generalizes beyond 2 roles).
    let honest_all: Vec<SessionState> = (0..n)
        .map(|r_idx| {
            make_session(
                model,
                r_idx,
                r_idx,
                &agents[r_idx],
                honest_peer_for(model, &agents, r_idx),
            )
        })
        .collect();
    schedules.push(honest_all);

    if malicious {
        if n == 2 {
            let h0 = &agents[0];
            let h1 = &agents[1];
            // Schedule 2: Initiator talks to dishonest insider I, responder thinks peer is initiator
            // (catches Lowe's 1995/1996 MitM on NSPK without responder ID; blocked on NSLPK!).
            schedules.push(vec![
                make_session(model, 0, 0, h0, Some(DISHONEST_I)),
                make_session(model, 1, 1, h1, Some(h0)),
            ]);
            // Schedule 3: Two responder sessions alongside one initiator session
            // (catches stateless ticket/MAC replay breaking injective agreement, e.g. C13!).
            schedules.push(vec![
                make_session(model, 0, 0, h0, Some(h1)),
                make_session(model, 1, 1, h1, Some(h0)),
                make_session(model, 2, 1, h1, Some(h0)),
            ]);
            // Schedule 4: Two initiator sessions with responder interacting with dishonest insider I.
            schedules.push(vec![
                make_session(model, 0, 0, h0, Some(h1)),
                make_session(model, 1, 0, h0, Some(h1)),
                make_session(model, 2, 1, h1, Some(DISHONEST_I)),
            ]);
        } else {
            // 3+ party malicious schedules covering all roles 0..n:
            // (a) Single role interacting with dishonest insider I while all other roles run honestly.
            for dishonest_idx in 0..n {
                let sched = (0..n)
                    .map(|r_idx| {
                        let peer = if r_idx == dishonest_idx {
                            Some(DISHONEST_I)
                        } else {
                            honest_peer_for(model, &agents, r_idx)
                        };
                        make_session(model, r_idx, r_idx, &agents[r_idx], peer)
                    })
                    .collect();
                schedules.push(sched);
            }
            // (b) Duplicate session of each role alongside all 0..n honest roles (replay / agreement).
            for dup_idx in 0..n {
                let mut sched: Vec<SessionState> = (0..n)
                    .map(|r_idx| {
                        make_session(
                            model,
                            r_idx,
                            r_idx,
                            &agents[r_idx],
                            honest_peer_for(model, &agents, r_idx),
                        )
                    })
                    .collect();
                sched.push(make_session(
                    model,
                    n,
                    dup_idx,
                    &agents[dup_idx],
                    honest_peer_for(model, &agents, dup_idx),
                ));
                schedules.push(sched);
            }
        }
    }

    schedules
}

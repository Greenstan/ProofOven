use super::state::{lookup_env_var, SessionState};
use super::terms::{can_derive, DTerm, MAX_DERIVE_DEPTH};
use crate::ir_model::{RecvExpect, RecvPatternItem, SymbolicProtocolModel, ThreatModel};
use std::collections::{BTreeMap, BTreeSet};

/// Try matching a concrete `DTerm` against `RecvExpect`, returning updated
/// `(peer_agent, bound_vars)` on match.
pub(super) fn match_recv_pattern(
    expect: &RecvExpect,
    candidate: &DTerm,
    sess: &SessionState,
) -> Option<(Option<String>, BTreeMap<String, DTerm>)> {
    let mut new_peer = sess.peer_agent.clone();
    let mut binds = BTreeMap::new();
    let own_pk = DTerm::Pk(Box::new(DTerm::Sk(sess.self_agent.clone())));

    let match_item = |item: &RecvPatternItem,
                      val: &DTerm,
                      peer: &mut Option<String>,
                      binds: &mut BTreeMap<String, DTerm>|
     -> bool {
        match item {
            RecvPatternItem::CheckVar(v) => lookup_env_var(&sess.env, v) == Some(val),
            RecvPatternItem::CheckPeer => match (peer.as_deref(), val) {
                (Some(expected), DTerm::Agent(got)) => expected == got,
                _ => false,
            },
            RecvPatternItem::BindPeer => match val {
                DTerm::Agent(a) => {
                    // Kimi:RT-3-2: `peer_agent` is immutable once bound — reject mismatches.
                    if let Some(existing) = peer.as_deref() {
                        existing == a.as_str()
                    } else {
                        *peer = Some(a.clone());
                        true
                    }
                }
                _ => false,
            },
            RecvPatternItem::BindVar(v) => {
                if let Some(prev) = binds.get(v) {
                    prev == val
                } else {
                    binds.insert(v.clone(), val.clone());
                    true
                }
            }
        }
    };

    match expect {
        RecvExpect::RawVar => Some((new_peer, binds)),
        RecvExpect::AencTuple { items } => {
            let DTerm::Aenc { msg, pk } = candidate else {
                return None;
            };
            if pk.as_ref() != &own_pk {
                return None;
            }
            let DTerm::Tuple(elems) = msg.as_ref() else {
                return None;
            };
            if elems.len() != items.len() {
                return None;
            }
            for (it, val) in items.iter().zip(elems.iter()) {
                if !match_item(it, val, &mut new_peer, &mut binds) {
                    return None;
                }
            }
            Some((new_peer, binds))
        }
        RecvExpect::AencSingle { item } => {
            let DTerm::Aenc { msg, pk } = candidate else {
                return None;
            };
            if pk.as_ref() != &own_pk {
                return None;
            }
            if !match_item(item, msg.as_ref(), &mut new_peer, &mut binds) {
                return None;
            }
            Some((new_peer, binds))
        }
        RecvExpect::PlainTuple { items } => {
            let DTerm::Tuple(elems) = candidate else {
                return None;
            };
            if elems.len() != items.len() {
                return None;
            }
            for (it, val) in items.iter().zip(elems.iter()) {
                if !match_item(it, val, &mut new_peer, &mut binds) {
                    return None;
                }
            }
            Some((new_peer, binds))
        }
    }
}

/// Generate bounded adversary-deliverable messages that can satisfy `sess`'s blocked `Recv`.
pub(super) fn recv_candidates(
    model: &SymbolicProtocolModel,
    sess: &SessionState,
    know: &BTreeSet<DTerm>,
    expect: &RecvExpect,
) -> Vec<DTerm> {
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    let mut push = |t: DTerm| {
        if seen.insert(t.clone()) {
            out.push(t);
        }
    };

    // 1. Always allow direct forwarding / replay of messages already in intruder knowledge.
    if matches!(expect, RecvExpect::RawVar) {
        // Prioritize attacker DH public share `g^atk_e` so DH MitM completes quickly.
        for t in know {
            if let DTerm::Dh { exps } = t {
                if exps.iter().any(|e| matches!(e, DTerm::Fresh { role, .. } if role == "Adv")) {
                    push(t.clone());
                }
            }
        }
        // Kimi:RT-6-16: prioritize non-Const protocol terms (fresh nonces, keys, tuples,
        // ciphertexts, hashes, HMACs, signatures, DH/XOR terms, agent names) ahead of
        // arbitrary Const atoms so Const sorting never truncates real protocol traffic.
        for t in know {
            if !matches!(t, DTerm::Const(_)) && match_recv_pattern(expect, t, sess).is_some() {
                push(t.clone());
            }
        }
        for t in know {
            if matches!(t, DTerm::Const(_)) && match_recv_pattern(expect, t, sess).is_some() {
                push(t.clone());
            }
        }
    } else {
        for t in know {
            if match_recv_pattern(expect, t, sess).is_some() {
                push(t.clone());
            }
        }
    }

    // 2. Adversary-synthesized messages matching `expect` from derivable components.
    if model.threat != ThreatModel::MaliciousActive {
        return out;
    }

    let own_pk = DTerm::Pk(Box::new(DTerm::Sk(sess.self_agent.clone())));
    let atoms: Vec<DTerm> = {
        let mut a = Vec::new();
        for t in know {
            if matches!(t, DTerm::Fresh { .. }) && a.len() < 6 {
                a.push(t.clone());
            }
        }
        for t in know {
            if matches!(t, DTerm::Const(_)) && a.len() < 8 {
                a.push(t.clone());
            }
        }
        a
    };
    let all_agents: Vec<DTerm> = {
        let mut a = Vec::new();
        for t in know {
            if matches!(t, DTerm::Agent(_)) {
                a.push(t.clone());
            }
        }
        a
    };

    let synthesize_items = |items: &[RecvPatternItem]| -> Vec<Vec<DTerm>> {
        let mut tuples: Vec<Vec<DTerm>> = vec![Vec::new()];
        for it in items {
            let choices: Vec<DTerm> = match it {
                RecvPatternItem::CheckVar(v) => {
                    let Some(val) = lookup_env_var(&sess.env, v) else {
                        return Vec::new();
                    };
                    if !can_derive(know, val, MAX_DERIVE_DEPTH) {
                        return Vec::new();
                    }
                    vec![val.clone()]
                }
                RecvPatternItem::CheckPeer => {
                    let Some(p) = &sess.peer_agent else {
                        return Vec::new();
                    };
                    vec![DTerm::Agent(p.clone())]
                }
                RecvPatternItem::BindPeer => all_agents.clone(),
                RecvPatternItem::BindVar(_) => atoms.clone(),
            };
            if choices.is_empty() {
                return Vec::new();
            }
            let mut next = Vec::new();
            for prefix in &tuples {
                for ch in &choices {
                    if next.len() >= 8 {
                        break;
                    }
                    let mut p = prefix.clone();
                    p.push(ch.clone());
                    next.push(p);
                }
            }
            tuples = next;
        }
        tuples
    };

    match expect {
        RecvExpect::AencTuple { items } => {
            if can_derive(know, &own_pk, 2) {
                for tup in synthesize_items(items) {
                    push(DTerm::Aenc {
                        msg: Box::new(DTerm::Tuple(tup)),
                        pk: Box::new(own_pk.clone()),
                    });
                }
            }
        }
        RecvExpect::AencSingle { item } => {
            if can_derive(know, &own_pk, 2) {
                for tup in synthesize_items(std::slice::from_ref(item)) {
                    if let Some(single) = tup.into_iter().next() {
                        push(DTerm::Aenc {
                            msg: Box::new(single),
                            pk: Box::new(own_pk.clone()),
                        });
                    }
                }
            }
        }
        RecvExpect::PlainTuple { items } => {
            for tup in synthesize_items(items) {
                push(DTerm::Tuple(tup));
            }
        }
        RecvExpect::RawVar => {}
    }

    let cap = if matches!(expect, RecvExpect::RawVar) {
        64
    } else {
        12
    };
    out.truncate(cap);
    out
}

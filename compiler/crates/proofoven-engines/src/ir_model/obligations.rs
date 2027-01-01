use std::collections::{BTreeMap, BTreeSet};

use super::recv::role_binds_or_receives_var;
use super::sanitize::sanitize_ident;
use super::terms::{
    collect_term_key_position_vars, collect_term_wire_exposed_vars, is_public_constant_term,
    term_exposes_symkey, term_uses_secret_material,
};
use super::types::{ModelError, ProtocolRole, RoleStep, SecurityObligation, SymTerm};

struct PendingObligation {
    role_idx: usize,
    base_id: String,
    disambig_id: String,
    ob: SecurityObligation,
}

fn assign_obligation_id(ob: &mut SecurityObligation, new_id: String) {
    match ob {
        SecurityObligation::Secrecy { id, .. }
        | SecurityObligation::InjectiveAgreement { id, .. }
        | SecurityObligation::KeystreamUnique { id, .. }
        | SecurityObligation::DiffEquiv { id } => *id = new_id,
    }
}

fn collect_role_derived_key_vars(
    role: &ProtocolRole,
    sampled_nonces: &BTreeMap<String, Vec<(String, bool)>>,
    shared_keys: &BTreeSet<String>,
    session_keys: &BTreeSet<String>,
    public_msgs: &BTreeSet<String>,
) -> Result<(Vec<String>, BTreeSet<String>, BTreeSet<String>), ModelError> {
    let mut pub_const_vars = BTreeSet::new();
    let mut secret_vars = shared_keys.clone();
    secret_vars.extend(session_keys.iter().cloned());
    if let Some(nonces) = sampled_nonces.get(&role.name) {
        for (n, _) in nonces {
            secret_vars.insert(sanitize_ident(n)?);
        }
    }

    let mut ks_labels = BTreeSet::new();
    let mut wire_exposed_vars = BTreeSet::new();
    let mut key_pos_vars = BTreeSet::new();
    for step in &role.steps {
        match step {
            RoleStep::FreshSessionKey { var } => {
                secret_vars.insert(var.clone());
            }
            RoleStep::KeystreamUse { label, key, .. } => {
                ks_labels.insert(label.clone());
                key_pos_vars.insert(key.clone());
            }
            RoleStep::Send { msg, .. } => {
                collect_term_wire_exposed_vars(msg, &mut wire_exposed_vars);
                collect_term_key_position_vars(msg, &mut key_pos_vars);
            }
            RoleStep::Bind { term, .. } | RoleStep::Output { term } => {
                collect_term_key_position_vars(term, &mut key_pos_vars);
            }
            RoleStep::AssertEq { lhs, rhs } => {
                collect_term_key_position_vars(lhs, &mut key_pos_vars);
                collect_term_key_position_vars(rhs, &mut key_pos_vars);
            }
            _ => {}
        }
    }

    // Track public-constant bindings and secret-derived bindings in step order.
    let mut derived_keys = Vec::new();
    for step in &role.steps {
        if let RoleStep::Bind { var, term } = step {
            if is_public_constant_term(term, public_msgs, &pub_const_vars) {
                pub_const_vars.insert(var.clone());
                continue;
            }
            let is_public_dh_share = matches!(
                term,
                SymTerm::DhExp { base, .. } if matches!(base.as_ref(), SymTerm::Gen)
            );
            let is_derived_term = match term {
                SymTerm::Hash(_) | SymTerm::Hmac { .. } => {
                    term_uses_secret_material(term, &secret_vars)
                }
                SymTerm::DhExp { base, .. } => !matches!(base.as_ref(), SymTerm::Gen),
                _ => false,
            };
            let is_hash_of_dh = matches!(
                term,
                SymTerm::Hash(inner) if matches!(inner.as_ref(), SymTerm::DhExp { .. })
            );
            let is_key_role = session_keys.contains(var) || key_pos_vars.contains(var);
            let is_keystream = ks_labels.contains(var);
            let is_public_auth_tag =
                wire_exposed_vars.contains(var) && !is_key_role && !is_hash_of_dh;
            if !is_keystream
                && !is_public_dh_share
                && !is_public_auth_tag
                && (is_derived_term
                    || is_hash_of_dh
                    || (is_key_role && term_uses_secret_material(term, &secret_vars)))
            {
                secret_vars.insert(var.clone());
                derived_keys.push(var.clone());
            }
        }
    }

    Ok((derived_keys, pub_const_vars, ks_labels))
}

pub(super) fn derive_obligations(
    roles: &[ProtocolRole],
    sampled_nonces: &BTreeMap<String, Vec<(String, bool)>>,
    shared_keys: &BTreeSet<String>,
    session_keys: &BTreeSet<String>,
    public_msgs: &BTreeSet<String>,
    has_diff: bool,
) -> Result<Vec<SecurityObligation>, ModelError> {
    let mut pending: Vec<PendingObligation> = Vec::new();
    let mut dedup_sec: BTreeSet<(String, String)> = BTreeSet::new();
    let mut dedup_ks: BTreeSet<(String, String, String)> = BTreeSet::new();
    let mut dedup_agree: BTreeSet<(String, String, Vec<String>, Vec<String>)> = BTreeSet::new();
    let mut role_derived_keys: BTreeMap<usize, Vec<String>> = BTreeMap::new();

    for role in roles {
        let role_lower = role.safe_name.to_ascii_lowercase();
        let peer = role.peer_role.clone().unwrap_or_else(|| "Peer".to_string());
        let (derived_keys, pub_const_vars, _ks_labels) =
            collect_role_derived_key_vars(role, sampled_nonces, shared_keys, session_keys, public_msgs)?;
        role_derived_keys.insert(role.index, derived_keys.clone());
        let derived_key_set: BTreeSet<String> = derived_keys.into_iter().collect();

        // Fresh secret nonces (non-DH exponents, or DH exponents leaked directly on wire).
        if let Some(nonces) = sampled_nonces.get(&role.name) {
            for (n, is_dh_exp) in nonces {
                if !is_dh_exp {
                    let safe_n = sanitize_ident(n)?;
                    if dedup_sec.insert((role.name.clone(), safe_n.clone())) {
                        pending.push(PendingObligation {
                            role_idx: role.index,
                            base_id: format!("sec_{role_lower}_{safe_n}"),
                            disambig_id: format!("sec_r{}_{role_lower}_{safe_n}", role.index),
                            ob: SecurityObligation::Secrecy {
                                id: String::new(),
                                role: role.name.clone(),
                                peer: peer.clone(),
                                var: safe_n,
                                is_session_key: false,
                            },
                        });
                    }
                }
            }
        }

        // Keystream uses, session keys, derived keys, and directly leaked `shared_keys`.
        for step in &role.steps {
            match step {
                RoleStep::KeystreamUse { key, nonce, .. } => {
                    if dedup_ks.insert((role.name.clone(), key.clone(), nonce.clone())) {
                        pending.push(PendingObligation {
                            role_idx: role.index,
                            base_id: format!("keystream_unique_{role_lower}"),
                            disambig_id: format!("keystream_unique_r{}_{role_lower}", role.index),
                            ob: SecurityObligation::KeystreamUnique {
                                id: String::new(),
                                role: role.name.clone(),
                                key_var: key.clone(),
                                nonce_var: nonce.clone(),
                            },
                        });
                    }
                }
                RoleStep::FreshSessionKey { var } => {
                    if dedup_sec.insert((role.name.clone(), var.clone())) {
                        pending.push(PendingObligation {
                            role_idx: role.index,
                            base_id: format!("sec_{role_lower}_{var}"),
                            disambig_id: format!("sec_r{}_{role_lower}_{var}", role.index),
                            ob: SecurityObligation::Secrecy {
                                id: String::new(),
                                role: role.name.clone(),
                                peer: peer.clone(),
                                var: var.clone(),
                                is_session_key: true,
                            },
                        });
                    }
                }
                RoleStep::Bind { var, .. } => {
                    if derived_key_set.contains(var)
                        && !pub_const_vars.contains(var)
                        && dedup_sec.insert((role.name.clone(), var.clone()))
                    {
                        pending.push(PendingObligation {
                            role_idx: role.index,
                            base_id: format!("sec_{role_lower}_{var}"),
                            disambig_id: format!("sec_r{}_{role_lower}_{var}", role.index),
                            ob: SecurityObligation::Secrecy {
                                id: String::new(),
                                role: role.name.clone(),
                                peer: peer.clone(),
                                var: var.clone(),
                                is_session_key: true,
                            },
                        });
                    }
                }
                RoleStep::Send { msg, .. } | RoleStep::Output { term: msg } => {
                    for sk in shared_keys {
                        if term_exposes_symkey(msg, sk)
                            && dedup_sec.insert((role.name.clone(), sk.clone()))
                        {
                            pending.push(PendingObligation {
                                role_idx: role.index,
                                base_id: format!("sec_{role_lower}_{sk}"),
                                disambig_id: format!("sec_r{}_{role_lower}_{sk}", role.index),
                                ob: SecurityObligation::Secrecy {
                                    id: String::new(),
                                    role: role.name.clone(),
                                    peer: peer.clone(),
                                    var: sk.clone(),
                                    is_session_key: true,
                                },
                            });
                        }
                    }
                }
                _ => {}
            }
        }
    }

    // Injective agreement obligations for multi-party authentication / key-exchange protocols.
    // NEVER suppressed by `has_diff` or `KeystreamUnique`!
    if roles.len() >= 2 {
        let r0 = &roles[0];
        let r1 = &roles[1];
        let r0_lower = r0.safe_name.to_ascii_lowercase();
        let r1_lower = r1.safe_name.to_ascii_lowercase();
        let r0_nonces: Vec<String> = sampled_nonces
            .get(&r0.name)
            .into_iter()
            .flatten()
            .filter(|(_, dh)| !dh)
            .map(|(n, _)| sanitize_ident(n))
            .collect::<Result<_, _>>()?;
        let r1_nonces: Vec<String> = sampled_nonces
            .get(&r1.name)
            .into_iter()
            .flatten()
            .filter(|(_, dh)| !dh)
            .map(|(n, _)| sanitize_ident(n))
            .collect::<Result<_, _>>()?;

        if !r0_nonces.is_empty() && !r1_nonces.is_empty() {
            // Mutual nonce-based agreement (e.g. NSPK / NSLPK / WPA2-KRACK)
            let agree = vec![r0_nonces[0].clone(), r1_nonces[0].clone()];
            if dedup_agree.insert((r1.name.clone(), r0.name.clone(), agree.clone(), agree.clone())) {
                pending.push(PendingObligation {
                    role_idx: r1.index,
                    base_id: format!("inj_agree_{r1_lower}"),
                    disambig_id: format!("inj_agree_r{}_{r1_lower}", r1.index),
                    ob: SecurityObligation::InjectiveAgreement {
                        id: String::new(),
                        commit_role: r1.name.clone(),
                        running_role: r0.name.clone(),
                        agree_vars: agree.clone(),
                        running_agree_vars: agree.clone(),
                    },
                });
            }
            if dedup_agree.insert((r0.name.clone(), r1.name.clone(), agree.clone(), agree.clone())) {
                pending.push(PendingObligation {
                    role_idx: r0.index,
                    base_id: format!("inj_agree_{r0_lower}"),
                    disambig_id: format!("inj_agree_r{}_{r0_lower}", r0.index),
                    ob: SecurityObligation::InjectiveAgreement {
                        id: String::new(),
                        commit_role: r0.name.clone(),
                        running_role: r1.name.clone(),
                        agree_vars: agree.clone(),
                        running_agree_vars: agree,
                    },
                });
            }
        } else if let Some(sk) = session_keys.iter().next() {
            // Ticket / session-key agreement (e.g. StaleTicketProto)
            let agree = vec![sk.clone()];
            if dedup_agree.insert((r1.name.clone(), r0.name.clone(), agree.clone(), agree.clone())) {
                pending.push(PendingObligation {
                    role_idx: r1.index,
                    base_id: format!("inj_agree_{r1_lower}"),
                    disambig_id: format!("inj_agree_r{}_{r1_lower}", r1.index),
                    ob: SecurityObligation::InjectiveAgreement {
                        id: String::new(),
                        commit_role: r1.name.clone(),
                        running_role: r0.name.clone(),
                        agree_vars: agree.clone(),
                        running_agree_vars: agree,
                    },
                });
            }
        } else {
            // DH / derived session-key agreement regardless of key variable naming (Opus:RT-1-8).
            let r0_key = role_derived_keys
                .get(&r0.index)
                .and_then(|ks| ks.first().cloned());
            if let Some(r0_k) = r0_key {
                let r1_key = if role_binds_or_receives_var(r1, &r0_k) {
                    Some(r0_k.clone())
                } else {
                    role_derived_keys
                        .get(&r1.index)
                        .and_then(|ks| ks.first().cloned())
                };
                if let Some(rk) = r1_key {
                    let av = vec![r0_k];
                    let rav = vec![rk];
                    if dedup_agree.insert((r0.name.clone(), r1.name.clone(), av.clone(), rav.clone())) {
                        pending.push(PendingObligation {
                            role_idx: r0.index,
                            base_id: format!("inj_agree_{r0_lower}"),
                            disambig_id: format!("inj_agree_r{}_{r0_lower}", r0.index),
                            ob: SecurityObligation::InjectiveAgreement {
                                id: String::new(),
                                commit_role: r0.name.clone(),
                                running_role: r1.name.clone(),
                                agree_vars: av,
                                running_agree_vars: rav,
                            },
                        });
                    }
                }
            }
        }
    }

    // Additive `diff` observational-equivalence obligation (never suppresses trace obligations!).
    if has_diff {
        pending.push(PendingObligation {
            role_idx: 0,
            base_id: "Observational_equivalence".to_string(),
            disambig_id: "Observational_equivalence".to_string(),
            ob: SecurityObligation::DiffEquiv { id: String::new() },
        });
    }

    // Injective obligation-ID assignment (gw5_07, Opus:RT-1-1):
    // Keep readable `base_id` when unique (case-insensitively) across ALL obligations;
    // disambiguate colliding entries with `disambig_id` (and numeric suffix if needed)
    // instead of silently dropping obligations!
    let mut base_counts: BTreeMap<String, usize> = BTreeMap::new();
    for p in &pending {
        *base_counts.entry(p.base_id.to_ascii_lowercase()).or_insert(0) += 1;
    }
    let mut assigned_lower: BTreeSet<String> = pending
        .iter()
        .filter(|p| base_counts[&p.base_id.to_ascii_lowercase()] == 1)
        .map(|p| p.base_id.to_ascii_lowercase())
        .collect();

    let mut obs = Vec::with_capacity(pending.len());
    for mut p in pending {
        let final_id = if base_counts[&p.base_id.to_ascii_lowercase()] == 1 {
            p.base_id
        } else {
            let mut cand = p.disambig_id;
            let mut bump = 1usize;
            while !assigned_lower.insert(cand.to_ascii_lowercase()) {
                cand = format!("{}_{bump}", format!("r{}_{}", p.role_idx, p.base_id));
                bump += 1;
            }
            cand
        };
        assign_obligation_id(&mut p.ob, final_id);
        obs.push(p.ob);
    }

    Ok(obs)
}

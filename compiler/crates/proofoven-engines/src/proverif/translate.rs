use super::helpers::{build_role_slugs, collect_role_peers};
use super::queries::{emit_main_process, emit_queries};
use super::role_steps::RoleEmitCtx;
use super::roles::emit_role_processes;
use super::terms::collect_step_consts;
use super::types::TranslatedProVerif;
use crate::ir_model::{
    sanitize_ident, scan_unsupported_role_steps, ModelError, RoleStep, SecurityObligation, SymTerm,
    SymbolicProtocolModel, ThreatModel,
};
use std::collections::{BTreeMap, BTreeSet};

/// Translate an audited `SymbolicProtocolModel` into a ProVerif `2.05` `.pv` script,
/// selecting `diff_mode = model.has_diff`.
///
/// When `swap_choice` is `true`, every `diff(L, R)` is emitted as `choice[R, L]`
/// for O12 equivalence symmetry verification.
pub fn translate_to_proverif(
    model: &SymbolicProtocolModel,
    swap_choice: bool,
) -> Result<TranslatedProVerif, ModelError> {
    translate_to_proverif_inner(model, swap_choice, model.has_diff)
}

/// Additive trace vs equivalence translator (`FAM-11`):
/// - When `diff_mode == false`, `SymTerm::Diff { left, .. }` renders as `left`
///   and all trace queries (secrecy, injective agreement, sanity) are emitted.
/// - When `diff_mode == true`, `SymTerm::Diff { left, right }` renders as
///   `choice[left, right]` (honoring `swap_choice`) and observational equivalence
///   is emitted.
pub fn translate_to_proverif_with_mode(
    model: &SymbolicProtocolModel,
    swap_choice: bool,
    diff_mode: bool,
) -> Result<TranslatedProVerif, String> {
    if model.has_xor {
        return Err(
            "ProVerif does not faithfully support associative-commutative XOR; use Tamarin for XOR protocols"
                .to_string(),
        );
    }
    translate_to_proverif_inner(model, swap_choice, diff_mode).map_err(|e| match e {
        ModelError::UnsupportedConstruct(msg) => msg,
        other => other.to_string(),
    })
}

fn translate_to_proverif_inner(
    model: &SymbolicProtocolModel,
    swap_choice: bool,
    diff_mode: bool,
) -> Result<TranslatedProVerif, ModelError> {
    if model.has_xor {
        return Err(ModelError::UnsupportedConstruct(
            "ProVerif does not faithfully support associative-commutative XOR; use Tamarin for XOR protocols"
                .to_string(),
        ));
    }
    if diff_mode && !model.has_diff {
        return Err(ModelError::UnsupportedConstruct(
            "diff_mode requested for non-diff protocol".to_string(),
        ));
    }
    let mut unsupported_steps = Vec::new();
    for role in &model.roles {
        scan_unsupported_role_steps(&role.steps, &mut unsupported_steps);
    }
    if !unsupported_steps.is_empty() {
        return Err(ModelError::UnsupportedConstruct(unsupported_steps.join("; ")));
    }
    if model
        .obligations
        .iter()
        .any(|ob| matches!(ob, SecurityObligation::KeystreamUnique { .. }))
    {
        return Err(ModelError::UnsupportedConstruct(
            "KeystreamUnique unsupported in ProVerif".to_string(),
        ));
    }

    let mut out = String::new();
    out.push_str("(* ProofOven audited ProVerif 2.05 model *)\n");
    out.push_str(&format!("(* model_digest: {} *)\n", model.model_digest()));
    if !model.has_dh {
        // Guard P6: align untyped message sort with Tamarin (omit only if basic DH typing helps).
        out.push_str("set ignoreTypes = true.\n");
    }
    out.push_str("free ov_net_ch: channel.\n");
    out.push_str("type host.\n");

    if model.has_pke {
        out.push_str("type pkey.\n");
        out.push_str("type skey.\n");
        out.push_str("fun pk(skey): pkey.\n");
        out.push_str("fun aenc(bitstring, pkey): bitstring.\n");
        out.push_str(
            "reduc forall m: bitstring, sk: skey; adec(aenc(m, pk(sk)), sk) = m.\n",
        );
        out.push_str("table pkTable(host, pkey).\n");
    }
    if model.has_senc {
        out.push_str("fun senc(bitstring, bitstring): bitstring.\n");
        out.push_str("reduc forall m: bitstring, k: bitstring; sdec(senc(m, k), k) = m.\n");
    }
    if model.has_hash {
        out.push_str("fun hash(bitstring): bitstring.\n");
    }
    if model.has_hmac {
        out.push_str("fun hmac(bitstring, bitstring): bitstring.\n");
    }
    if model.has_sign {
        out.push_str("fun sign(bitstring, skey): bitstring.\n");
        out.push_str("reduc forall m: bitstring, sk: skey; checksign(sign(m, sk), pk(sk)) = m.\n");
    }
    if model.has_dh {
        out.push_str("type G.\n");
        out.push_str("type exponent.\n");
        out.push_str("const g: G.\n");
        out.push_str("fun exp(G, exponent): G.\n");
        out.push_str("equation forall x: exponent, y: exponent; exp(exp(g, x), y) = exp(exp(g, y), x).\n");
        out.push_str("fun g2b(G): bitstring [data, typeConverter].\n");
    }
    for (fname, arity) in &model.extra_functions {
        let safe = sanitize_ident(fname)?;
        let args = vec!["bitstring"; *arity].join(", ");
        out.push_str(&format!("fun {safe}({args}): bitstring.\n"));
    }
    out.push('\n');

    // Declare constant tags (round message tags + public messages + literal constants)
    let mut role_binds: BTreeMap<(String, String), SymTerm> = BTreeMap::new();
    for role in &model.roles {
        for step in &role.steps {
            if let RoleStep::Bind { var, term } = step {
                role_binds.insert((role.name.clone(), var.clone()), term.clone());
            }
        }
    }
    let mut const_tags = BTreeSet::new();
    let mut send_tags: BTreeMap<(String, String), String> = BTreeMap::new();
    let mut tag_counter = 0usize;
    for role in &model.roles {
        for step in &role.steps {
            if let RoleStep::Send { to_role, msg_var, msg } = step {
                let is_aenc = matches!(msg, SymTerm::Aenc { .. })
                    || role_binds
                        .get(&(role.name.clone(), msg_var.clone()))
                        .is_some_and(|t| matches!(t, SymTerm::Aenc { .. }));
                if is_aenc {
                    tag_counter += 1;
                    let t = format!("tag_m{tag_counter}");
                    const_tags.insert(t.clone());
                    send_tags.insert((role.name.clone(), msg_var.clone()), t.clone());
                    send_tags.insert((to_role.clone(), msg_var.clone()), t);
                }
            }
            collect_step_consts(step, &mut const_tags);
        }
    }
    for pm in &model.public_msgs {
        const_tags.insert(sanitize_ident(pm)?);
    }
    for tag in &const_tags {
        out.push_str(&format!("const {tag}: bitstring.\n"));
    }
    if !const_tags.is_empty() {
        out.push('\n');
    }

    // Build lowercase collision-free role slugs for honest hosts and distinct peer bindings.
    let role_slugs = build_role_slugs(&model.roles);
    let mut host_names: BTreeMap<String, String> = BTreeMap::new();
    for role in &model.roles {
        let slug = &role_slugs[&role.name];
        host_names.insert(role.name.clone(), format!("honest_{slug}"));
    }

    // Collect distinct peer roles referenced by each role.
    let mut role_peers: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for role in &model.roles {
        let peers = collect_role_peers(role, &model.obligations);
        role_peers.insert(role.name.clone(), peers);
    }
    let is_multi_peer =
        model.roles.len() >= 3 || role_peers.values().any(|peers| peers.len() >= 2);

    // Declare events
    let malicious = model.threat == ThreatModel::MaliciousActive;
    let has_pk_rev = model.has_pke && malicious;
    let has_shk_rev = !model.shared_keys.is_empty() && malicious;

    if has_pk_rev {
        out.push_str("event RevLtk(host).\n");
    }
    if has_shk_rev {
        out.push_str("event RevShk(host, host).\n");
    }

    let mut sec_events: BTreeMap<String, String> = BTreeMap::new();
    let mut running_events: BTreeMap<(String, String), String> = BTreeMap::new();
    let mut commit_events: BTreeMap<(String, String), String> = BTreeMap::new();
    let mut complete_events: BTreeMap<String, (String, usize)> = BTreeMap::new();
    let mut output_events: BTreeMap<String, String> = BTreeMap::new();
    let mut declared_events: BTreeSet<String> = BTreeSet::new();

    for role in &model.roles {
        let comp = format!("RoleComplete_{}", role.safe_name);
        let arity = if is_multi_peer {
            role_peers[&role.name].len().max(1) + 1
        } else {
            2
        };
        let tys = vec!["host"; arity].join(", ");
        out.push_str(&format!("event {comp}({tys}).\n"));
        complete_events.insert(role.name.clone(), (comp, arity));
        if role
            .steps
            .iter()
            .any(|s| matches!(s, RoleStep::Output { .. }))
        {
            let oev = format!("RoleOutput_{}", role.safe_name);
            out.push_str(&format!("event {oev}(host, bitstring).\n"));
            output_events.insert(role.name.clone(), oev);
        }
    }
    for ob in &model.obligations {
        match ob {
            SecurityObligation::Secrecy { id, .. } => {
                let ev = format!("Secret_{}", sanitize_ident(id)?);
                if declared_events.insert(ev.clone()) {
                    out.push_str(&format!("event {ev}(host, host, bitstring).\n"));
                }
                sec_events.insert(id.clone(), ev);
            }
            SecurityObligation::InjectiveAgreement {
                commit_role,
                running_role,
                ..
            } => {
                let pair = (commit_role.clone(), running_role.clone());
                let cr_safe = sanitize_ident(commit_role)?;
                let rr_safe = sanitize_ident(running_role)?;
                let rev = if is_multi_peer {
                    format!("Running_{rr_safe}_{cr_safe}")
                } else {
                    format!("Running_{rr_safe}")
                };
                if declared_events.insert(rev.clone()) {
                    out.push_str(&format!("event {rev}(host, host, bitstring).\n"));
                }
                running_events.insert(pair.clone(), rev);

                let cev = if is_multi_peer {
                    format!("Commit_{cr_safe}_{rr_safe}")
                } else {
                    format!("Commit_{cr_safe}")
                };
                if declared_events.insert(cev.clone()) {
                    out.push_str(&format!("event {cev}(host, host, bitstring).\n"));
                }
                commit_events.insert(pair, cev);
            }
            SecurityObligation::KeystreamUnique { .. } => {
                if declared_events.insert("UseKeystream".to_string()) {
                    out.push_str("event UseKeystream(bitstring, bitstring).\n");
                }
            }
            SecurityObligation::DiffEquiv { .. } => {}
        }
    }
    out.push('\n');

    // Declare distinct honest host for every party in `model.roles` and dishonest insider
    for role in &model.roles {
        out.push_str(&format!("free {}: host.\n", host_names[&role.name]));
    }
    if malicious {
        out.push_str("free dishI: host.\n");
    }
    out.push('\n');

    // Track which secrecy/running/commit events are actually emitted inside role processes.
    let mut sec_by_role: BTreeMap<String, Vec<(String, String, String)>> = BTreeMap::new();
    for ob in &model.obligations {
        if let SecurityObligation::Secrecy { id, role, peer, var, .. } = ob {
            sec_by_role
                .entry(role.clone())
                .or_default()
                .push((id.clone(), peer.clone(), var.clone()));
        }
    }
    let agree_obs: Vec<_> = model
        .obligations
        .iter()
        .filter_map(|ob| match ob {
            SecurityObligation::InjectiveAgreement {
                id,
                commit_role,
                running_role,
                agree_vars,
                running_agree_vars,
            } => {
                let run_vars = if running_agree_vars.is_empty() {
                    agree_vars.clone()
                } else {
                    running_agree_vars.clone()
                };
                Some((
                    id.clone(),
                    commit_role.clone(),
                    running_role.clone(),
                    agree_vars.clone(),
                    run_vars,
                ))
            }
            _ => None,
        })
        .collect();

    let ctx = RoleEmitCtx {
        model,
        role_slugs: &role_slugs,
        role_peers: &role_peers,
        send_tags: &send_tags,
        sec_by_role: &sec_by_role,
        agree_obs: &agree_obs,
        sec_events: &sec_events,
        running_events: &running_events,
        commit_events: &commit_events,
        complete_events: &complete_events,
        output_events: &output_events,
        is_multi_peer,
        swap_choice,
        diff_mode,
    };

    let outputs = emit_role_processes(&ctx)?;
    let expected_obligations = emit_queries(&ctx, &mut out, has_pk_rev, has_shk_rev, &outputs)?;
    out.push('\n');
    out.push_str(&outputs.role_bodies);
    emit_main_process(&ctx, &mut out, &host_names, &outputs.role_peer_params, malicious);

    Ok(TranslatedProVerif {
        model_name: model.safe_name.clone(),
        source: out,
        expected_obligations,
        model_digest: model.model_digest(),
        is_equiv: diff_mode,
        swap_choice,
    })
}

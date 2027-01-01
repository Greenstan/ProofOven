//! Audited `.oven -> .pv` translator and ProVerif `2.05` subprocess runner.
//!
//! Enforces:
//! - ProVerif Defect Guard P4: ZERO emitted `axiom`s; mandatory reachability
//!   sanity queries (`query event(E)`) for protocol completion and every
//!   security-query event (must return `is false.` to prove reachability!).
//! - Guard P2 / O12: supports `choice[L, R]` with `swap_choice: bool` for
//!   equivalence symmetry verification.
//! - Guard P6: emits `set ignoreTypes = true.` when checking untyped Dolev–Yao
//!   equivalences matching Tamarin's `msg` sort.

use crate::ir_model::{
    sanitize_ident, scan_unsupported_role_steps, ModelError, ProtocolRole, RecvExpect,
    RecvPatternItem, RoleStep, SecurityObligation, SymTerm, SymbolicProtocolModel, ThreatModel,
};
use crate::registry::{augmented_path_env, EngineAvailability, EngineRegistry};
use crate::status::{parse_proverif_status, ObligationKind, ParsedEngineReport};
use crate::tamarin::run_command_with_timeout;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

static PV_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Generated ProVerif `.pv` model bundled with its expected obligation manifest.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TranslatedProVerif {
    pub model_name: String,
    pub source: String,
    pub expected_obligations: Vec<(String, ObligationKind)>,
    pub model_digest: String,
    pub is_equiv: bool,
    pub swap_choice: bool,
}

/// Execution options for invoking `proverif`.
#[derive(Debug, Clone)]
pub struct ProVerifRunOptions {
    pub binary_override: Option<PathBuf>,
    pub timeout: Duration,
    pub search_dirs: Option<Vec<PathBuf>>,
    pub allow_axioms: bool,
}

impl Default for ProVerifRunOptions {
    fn default() -> Self {
        Self {
            binary_override: None,
            timeout: Duration::from_secs(60),
            search_dirs: None,
            allow_axioms: false,
        }
    }
}

/// Errors produced before or during ProVerif execution.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProVerifExecError {
    GuardRejected(String),
    Unavailable { binary: String, install_hint: String },
    Io(String),
}

impl std::fmt::Display for ProVerifExecError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::GuardRejected(msg) => write!(f, "ProVerif safety guard rejected model: {msg}"),
            Self::Unavailable {
                binary,
                install_hint,
            } => write!(f, "engine `{binary}` unavailable: {install_hint}"),
            Self::Io(msg) => write!(f, "ProVerif subprocess I/O error: {msg}"),
        }
    }
}

impl std::error::Error for ProVerifExecError {}

/// Static safety validator enforcing ProVerif defect guard P4: rejects any
/// standalone `axiom` keyword token anywhere in a `.pv` file (outside nested
/// `(* ... *)` comments and double-quoted string literals).
pub fn validate_proverif_model(source: &str) -> Result<(), String> {
    let stripped = strip_pv_comments(source);
    let bytes = stripped.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    while i < len {
        if bytes[i] == b'"' {
            i += 1;
            while i < len {
                if bytes[i] == b'\\' {
                    i = (i + 2).min(len);
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            continue;
        }
        if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
            let start = i;
            while i < len && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            if &stripped[start..i] == "axiom" {
                return Err("ProVerif guard P4: unverified `axiom` declaration forbidden".to_string());
            }
        } else {
            i += 1;
        }
    }
    Ok(())
}

fn strip_pv_comments(input: &str) -> String {
    let mut out = String::with_capacity(input.len());
    let bytes = input.as_bytes();
    let mut i = 0usize;
    let mut depth = 0usize;
    let mut in_dquote = false;
    while i < bytes.len() {
        if depth == 0 && in_dquote {
            if bytes[i] == b'\\' && i + 1 < bytes.len() {
                out.push(bytes[i] as char);
                out.push(bytes[i + 1] as char);
                i += 2;
                continue;
            }
            if bytes[i] == b'"' {
                in_dquote = false;
            }
            out.push(bytes[i] as char);
            i += 1;
        } else if depth == 0 && bytes[i] == b'"' {
            in_dquote = true;
            out.push('"');
            i += 1;
        } else if i + 1 < bytes.len() && bytes[i] == b'(' && bytes[i + 1] == b'*' {
            if depth == 0 {
                // Replace comment with a separator space so adjacent tokens never fuse.
                out.push(' ');
            }
            depth += 1;
            i += 2;
        } else if depth > 0 && i + 1 < bytes.len() && bytes[i] == b'*' && bytes[i + 1] == b')' {
            depth -= 1;
            i += 2;
        } else if depth == 0 {
            out.push(bytes[i] as char);
            i += 1;
        } else {
            if bytes[i] == b'\n' {
                out.push('\n');
            }
            i += 1;
        }
    }
    out
}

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
    let mut role_bodies = String::new();
    let mut emitted_sec_ids: BTreeSet<String> = BTreeSet::new();
    let mut emitted_running_pairs: BTreeSet<(String, String)> = BTreeSet::new();
    let mut emitted_commit_pairs: BTreeSet<(String, String)> = BTreeSet::new();
    let mut emitted_complete_roles: BTreeSet<String> = BTreeSet::new();
    let mut role_peer_params: BTreeMap<String, Vec<String>> = BTreeMap::new();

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

    for role in &model.roles {
        let peers = &role_peers[&role.name];
        let peer_map = build_peer_var_map(peers, &role_slugs, is_multi_peer)?;

        let sec_vars_for_role: BTreeSet<&str> = sec_by_role
            .get(&role.name)
            .into_iter()
            .flatten()
            .map(|(_, _, svar)| svar.as_str())
            .collect();
        let run_vars_for_role: BTreeSet<&str> = agree_obs
            .iter()
            .filter(|(_, _, rr, _, _)| rr == &role.name)
            .flat_map(|(_, _, _, _, run_vars)| run_vars.iter().map(String::as_str))
            .collect();

        // Semantics-preserving pi-calculus commute: hoist `Recv { expect: RawVar }` ahead of
        // immediately preceding `FreshNonce`/`FreshSessionKey` steps or total pure `Bind` steps
        // whose inputs and outputs are disjoint from the received variable, secrecy-event vars,
        // and responder running-agreement vars. Prevents ProVerif 2.05 Horn-clause
        // non-termination when `new b; let B = exp(g, b)` precedes `in(ov_net_ch, A)` on DH
        // key-exchange queries.
        let mut ordered_steps = role.steps.clone();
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

        let mut params = vec!["self_h: host".to_string()];
        if model.has_pke {
            params.push("sk_self: skey".to_string());
        }
        let mut prebound_peers: Vec<String> = Vec::new();
        let mut known_peers: BTreeSet<String> = BTreeSet::new();
        let mut fetched_pks: BTreeSet<String> = BTreeSet::new();
        if is_multi_peer {
            for p in peers {
                if peer_needs_prebind(&role.steps, p) {
                    prebound_peers.push(p.clone());
                    if !model.has_pke {
                        params.push(format!("{}: host", peer_map[p].0));
                        known_peers.insert(p.clone());
                    }
                }
            }
            if !model.shared_keys.is_empty() {
                for k in &model.shared_keys {
                    params.push(format!("{k}: bitstring"));
                }
            }
            if !model.has_pke {
                role_peer_params.insert(role.name.clone(), prebound_peers.clone());
            }
        } else {
            if !model.has_pke && role.knows_peer_initially {
                params.push("peer_h: host".to_string());
                for p in peers {
                    known_peers.insert(p.clone());
                }
            }
            if !model.shared_keys.is_empty() {
                for k in &model.shared_keys {
                    params.push(format!("{k}: bitstring"));
                }
            }
        }

        role_bodies.push_str(&format!("let Role_{}({}) =\n", role.safe_name, params.join(", ")));

        let mut env: BTreeMap<String, String> = BTreeMap::new();
        for k in &model.shared_keys {
            env.insert(k.clone(), k.clone());
        }
        let mut recv_checked_vars: BTreeMap<String, String> = BTreeMap::new();
        let mut typed_dh_vars: BTreeSet<String> = BTreeSet::new();
        let mut knows_any_peer =
            !known_peers.is_empty() || (!model.has_pke && role.knows_peer_initially);
        let mut indent = "  ".to_string();

        if model.has_pke {
            if is_multi_peer {
                for p in &prebound_peers {
                    let (pvar, pkvar) = &peer_map[p];
                    role_bodies.push_str(&format!("{indent}in(ov_net_ch, {pvar}: host);\n"));
                    role_bodies.push_str(&format!("{indent}get pkTable(={pvar}, {pkvar}) in\n"));
                    known_peers.insert(p.clone());
                    fetched_pks.insert(p.clone());
                    knows_any_peer = true;
                }
            } else if role.knows_peer_initially {
                role_bodies.push_str(&format!("{indent}in(ov_net_ch, peer_h: host);\n"));
                role_bodies.push_str(&format!("{indent}get pkTable(=peer_h, pk_peer) in\n"));
                for p in peers {
                    known_peers.insert(p.clone());
                    fetched_pks.insert(p.clone());
                }
                knows_any_peer = true;
            }
        }

        let peer_expr_for =
            |target: &str, known: &BTreeSet<String>, knows_any: bool| -> Option<String> {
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
            };

        let mut emitted_sec_here = BTreeSet::new();
        let step_count = ordered_steps.len();

        for (si, step) in ordered_steps.iter().enumerate() {
            let is_last = si + 1 == step_count;
            match step {
                RoleStep::FreshNonce { var, is_dh_exp } => {
                    let pv_ty = if *is_dh_exp { "exponent" } else { "bitstring" };
                    if *is_dh_exp {
                        typed_dh_vars.insert(var.clone());
                    }
                    role_bodies.push_str(&format!("{indent}new {var}: {pv_ty};\n"));
                    env.insert(var.clone(), var.clone());
                    if let Some(secs) = sec_by_role.get(&role.name) {
                        for (ob_id, peer_r, svar) in secs {
                            if svar == var && !emitted_sec_here.contains(ob_id) {
                                if let Some(pexpr) = peer_expr_for(peer_r, &known_peers, knows_any_peer) {
                                    let ev = &sec_events[ob_id];
                                    role_bodies.push_str(&format!(
                                        "{indent}event {ev}(self_h, {pexpr}, {var});\n"
                                    ));
                                    emitted_sec_here.insert(ob_id.clone());
                                    emitted_sec_ids.insert(ob_id.clone());
                                }
                            }
                        }
                    }
                }
                RoleStep::FreshSessionKey { var } => {
                    role_bodies.push_str(&format!("{indent}new {var}: bitstring;\n"));
                    env.insert(var.clone(), var.clone());
                }
                RoleStep::Recv {
                    from_role,
                    msg_var,
                    expect,
                } => {
                    let tag = send_tags.get(&(role.name.clone(), msg_var.clone())).cloned();
                    let (recv_pvar, recv_pkvar) = if is_multi_peer {
                        peer_map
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
                            let ty = if model.has_dh { "G" } else { "bitstring" };
                            role_bodies
                                .push_str(&format!("{indent}in(ov_net_ch, {msg_var}: {ty});\n"));
                            env.insert(msg_var.clone(), msg_var.clone());
                            if model.has_dh {
                                typed_dh_vars.insert(msg_var.clone());
                            }
                        }
                        RecvExpect::AencTuple { items } => {
                            role_bodies.push_str(&format!(
                                "{indent}in(ov_net_ch, {msg_var}: bitstring);\n"
                            ));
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
                                            env.get(v).cloned().unwrap_or_else(|| v.clone());
                                        payload_checked.push(mapped);
                                    }
                                    RecvPatternItem::BindVar(_) => has_payload_bind = true,
                                    RecvPatternItem::CheckPeer | RecvPatternItem::BindPeer => {}
                                }
                                pats.push(emit_peer_item(
                                    it,
                                    &mut env,
                                    &mut known_peers,
                                    &mut knows_any_peer,
                                    &mut bound_peer_here,
                                ));
                            }
                            if !has_payload_bind && !payload_checked.is_empty() {
                                let rhs = if payload_checked.len() == 1 {
                                    payload_checked.remove(0)
                                } else {
                                    format!("({})", payload_checked.join(", "))
                                };
                                recv_checked_vars.insert(msg_var.clone(), rhs);
                            }
                            role_bodies.push_str(&format!(
                                "{indent}let ({}) = adec({msg_var}, sk_self) in\n",
                                pats.join(", ")
                            ));
                        }
                        RecvExpect::AencSingle { item } => {
                            role_bodies.push_str(&format!(
                                "{indent}in(ov_net_ch, {msg_var}: bitstring);\n"
                            ));
                            if let RecvPatternItem::CheckVar(v) = item {
                                let mapped = env.get(v).cloned().unwrap_or_else(|| v.clone());
                                recv_checked_vars.insert(msg_var.clone(), mapped);
                            }
                            let inner = emit_peer_item(
                                item,
                                &mut env,
                                &mut known_peers,
                                &mut knows_any_peer,
                                &mut bound_peer_here,
                            );
                            if let Some(t) = &tag {
                                role_bodies.push_str(&format!(
                                    "{indent}let (={t}, {inner}) = adec({msg_var}, sk_self) in\n"
                                ));
                            } else {
                                role_bodies.push_str(&format!(
                                    "{indent}let ({inner}) = adec({msg_var}, sk_self) in\n"
                                ));
                            }
                        }
                        RecvExpect::PlainTuple { items } => {
                            role_bodies.push_str(&format!(
                                "{indent}in(ov_net_ch, {msg_var}: bitstring);\n"
                            ));
                            let mut pats = Vec::new();
                            for it in items {
                                pats.push(emit_peer_item(
                                    it,
                                    &mut env,
                                    &mut known_peers,
                                    &mut knows_any_peer,
                                    &mut bound_peer_here,
                                ));
                            }
                            role_bodies.push_str(&format!(
                                "{indent}let ({}) = {msg_var} in\n",
                                pats.join(", ")
                            ));
                        }
                    }
                    if model.has_pke && bound_peer_here && !fetched_pks.contains(from_role) {
                        role_bodies.push_str(&format!(
                            "{indent}get pkTable(={recv_pvar}, {recv_pkvar}) in\n"
                        ));
                        fetched_pks.insert(from_role.clone());
                        if !is_multi_peer {
                            for p in peers {
                                known_peers.insert(p.clone());
                                fetched_pks.insert(p.clone());
                            }
                        }
                    }
                    // Emit pending Running event for responder right after `BindPeer` + nonces known
                    for (_id, cr, rr, _vars, run_vars) in &agree_obs {
                        let pair = (cr.clone(), rr.clone());
                        if &role.name == rr && !emitted_running_pairs.contains(&pair) {
                            if let Some(pexpr) = peer_expr_for(cr, &known_peers, knows_any_peer) {
                                if let Some(tup) = pv_agree_tuple(run_vars, &env) {
                                    role_bodies.push_str(&format!(
                                        "{indent}event {}(self_h, {pexpr}, {tup});\n",
                                        running_events[&pair]
                                    ));
                                    emitted_running_pairs.insert(pair);
                                }
                            }
                        }
                    }
                }
                RoleStep::Bind { var, term } => {
                    if let SymTerm::Adec { ct, .. } = term {
                        if !env.contains_key(var) {
                            if let SymTerm::Var(mv) = ct.as_ref() {
                                if let Some(mapped) = recv_checked_vars.get(mv) {
                                    env.insert(var.clone(), mapped.clone());
                                }
                            }
                        }
                        continue;
                    }
                    let tag = send_tags.get(&(role.name.clone(), var.clone())).map(String::as_str);
                    let rendered = render_pv_term(
                        term,
                        role,
                        &peer_map,
                        &env,
                        &typed_dh_vars,
                        tag,
                        swap_choice,
                        diff_mode,
                    )?;
                    let is_g = matches!(term, SymTerm::DhExp { .. });
                    if is_g {
                        typed_dh_vars.insert(var.clone());
                    }
                    role_bodies.push_str(&format!("{indent}let {var} = {rendered} in\n"));
                    env.insert(var.clone(), var.clone());
                }
                RoleStep::AssertEq { lhs, rhs } => {
                    let l = render_pv_term(
                        lhs,
                        role,
                        &peer_map,
                        &env,
                        &typed_dh_vars,
                        None,
                        swap_choice,
                        diff_mode,
                    )?;
                    let r = render_pv_term(
                        rhs,
                        role,
                        &peer_map,
                        &env,
                        &typed_dh_vars,
                        None,
                        swap_choice,
                        diff_mode,
                    )?;
                    role_bodies.push_str(&format!("{indent}if {l} = {r} then\n"));
                    indent.push_str("  ");
                }
                RoleStep::Send { msg_var, msg, .. } => {
                    // Emit Running before sending message if all agreed vars are bound!
                    for (_id, cr, rr, _vars, run_vars) in &agree_obs {
                        let pair = (cr.clone(), rr.clone());
                        if &role.name == rr && !emitted_running_pairs.contains(&pair) {
                            if let Some(pexpr) = peer_expr_for(cr, &known_peers, knows_any_peer) {
                                if let Some(tup) = pv_agree_tuple(run_vars, &env) {
                                    role_bodies.push_str(&format!(
                                        "{indent}event {}(self_h, {pexpr}, {tup});\n",
                                        running_events[&pair]
                                    ));
                                    emitted_running_pairs.insert(pair);
                                }
                            }
                        }
                    }
                    // Emit Secrecy before sending if var is already bound and peer known
                    if let Some(secs) = sec_by_role.get(&role.name) {
                        for (ob_id, peer_r, svar) in secs {
                            if !emitted_sec_here.contains(ob_id) {
                                if let Some(pexpr) = peer_expr_for(peer_r, &known_peers, knows_any_peer) {
                                    if let Some(expr) = pv_lookup_var(svar, &env) {
                                        let ev = &sec_events[ob_id];
                                        role_bodies.push_str(&format!(
                                            "{indent}event {ev}(self_h, {pexpr}, {expr});\n"
                                        ));
                                        emitted_sec_here.insert(ob_id.clone());
                                        emitted_sec_ids.insert(ob_id.clone());
                                    }
                                }
                            }
                        }
                    }
                    let tag = send_tags.get(&(role.name.clone(), msg_var.clone())).cloned();
                    let rendered = render_pv_term(
                        msg,
                        role,
                        &peer_map,
                        &env,
                        &typed_dh_vars,
                        tag.as_deref(),
                        swap_choice,
                        diff_mode,
                    )?;
                    role_bodies.push_str(&format!("{indent}out(ov_net_ch, {rendered});\n"));
                }
                RoleStep::Output { term } => {
                    let ev = &output_events[&role.name];
                    let raw_rendered = render_pv_term(
                        term,
                        role,
                        &peer_map,
                        &env,
                        &typed_dh_vars,
                        None,
                        swap_choice,
                        diff_mode,
                    )?;
                    let rendered = if model.has_dh
                        && (matches!(term, SymTerm::DhExp { .. })
                            || matches!(term, SymTerm::Var(v) if typed_dh_vars.contains(v)))
                    {
                        format!("g2b({raw_rendered})")
                    } else {
                        raw_rendered
                    };
                    role_bodies.push_str(&format!("{indent}event {ev}(self_h, {rendered});\n"));
                }
                RoleStep::KeystreamUse { key, nonce, .. } => {
                    let k = env.get(key).cloned().unwrap_or_else(|| key.clone());
                    let n = env.get(nonce).cloned().unwrap_or_else(|| nonce.clone());
                    role_bodies.push_str(&format!("{indent}event UseKeystream({k}, {n});\n"));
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

            if is_last {
                if let Some(secs) = sec_by_role.get(&role.name) {
                    for (ob_id, peer_r, svar) in secs {
                        if !emitted_sec_here.contains(ob_id) {
                            if let Some(pexpr) = peer_expr_for(peer_r, &known_peers, knows_any_peer) {
                                if let Some(expr) = pv_lookup_var(svar, &env) {
                                    let ev = &sec_events[ob_id];
                                    role_bodies.push_str(&format!(
                                        "{indent}event {ev}(self_h, {pexpr}, {expr});\n"
                                    ));
                                    emitted_sec_here.insert(ob_id.clone());
                                    emitted_sec_ids.insert(ob_id.clone());
                                }
                            }
                        }
                    }
                }
                for (_id, cr, rr, _vars, run_vars) in &agree_obs {
                    let pair = (cr.clone(), rr.clone());
                    if &role.name == rr && !emitted_running_pairs.contains(&pair) {
                        if let Some(pexpr) = peer_expr_for(cr, &known_peers, knows_any_peer) {
                            if let Some(tup) = pv_agree_tuple(run_vars, &env) {
                                role_bodies.push_str(&format!(
                                    "{indent}event {}(self_h, {pexpr}, {tup});\n",
                                    running_events[&pair]
                                ));
                                emitted_running_pairs.insert(pair);
                            }
                        }
                    }
                }
                for (_id, cr, rr, vars, _run_vars) in &agree_obs {
                    let pair = (cr.clone(), rr.clone());
                    if &role.name == cr && !emitted_commit_pairs.contains(&pair) {
                        if let Some(pexpr) = peer_expr_for(rr, &known_peers, knows_any_peer) {
                            if let Some(tup) = pv_agree_tuple(vars, &env) {
                                role_bodies.push_str(&format!(
                                    "{indent}event {}(self_h, {pexpr}, {tup});\n",
                                    commit_events[&pair]
                                ));
                                emitted_commit_pairs.insert(pair);
                            }
                        }
                    }
                }
                // Always emit RoleComplete_<role> AFTER all AssertEq `if l = r then` branches,
                // inside the indented guarded continuation.
                let (comp_ev, comp_arity) = &complete_events[&role.name];
                let comp_args = if is_multi_peer {
                    let mut args = vec!["self_h".to_string()];
                    if peers.is_empty() {
                        args.push("self_h".to_string());
                    } else {
                        for p in peers {
                            args.push(
                                peer_expr_for(p, &known_peers, knows_any_peer)
                                    .unwrap_or_else(|| "self_h".to_string()),
                            );
                        }
                    }
                    debug_assert_eq!(args.len(), *comp_arity);
                    args
                } else if knows_any_peer {
                    vec!["self_h".to_string(), "peer_h".to_string()]
                } else {
                    vec!["self_h".to_string(), "self_h".to_string()]
                };
                role_bodies.push_str(&format!(
                    "{indent}event {comp_ev}({});\n",
                    comp_args.join(", ")
                ));
                emitted_complete_roles.insert(role.name.clone());
            }
        }
        // ProVerif terminates final action with `.` (not `;`).
        if role_bodies.ends_with(";\n") {
            role_bodies.truncate(role_bodies.len() - 2);
            role_bodies.push_str(".\n\n");
        } else {
            role_bodies.push_str(&format!("{indent}0.\n\n"));
        }
    }

    // Build queries & mandatory reachability sanity checks (Guard P4 + RT-6-6 honesty guard)
    let mut expected_obligations: Vec<(String, ObligationKind)> = Vec::new();
    let rev_guard_hosts = |hosts: &[String]| -> String {
        let mut parts = Vec::new();
        if has_pk_rev {
            for h in hosts {
                parts.push(format!("event(RevLtk({h}))"));
            }
        }
        if has_shk_rev {
            for i in 0..hosts.len() {
                for j in (i + 1)..hosts.len() {
                    parts.push(format!("event(RevShk({}, {}))", hosts[i], hosts[j]));
                    parts.push(format!("event(RevShk({}, {}))", hosts[j], hosts[i]));
                }
            }
        }
        parts.join(" || ")
    };

    if diff_mode {
        expected_obligations.push((
            "Observational equivalence".to_string(),
            ObligationKind::Equivalence,
        ));
    } else {
        for role in &model.roles {
            if !emitted_complete_roles.contains(&role.name) {
                continue;
            }
            let (comp, arity) = &complete_events[&role.name];
            let vars: Vec<String> = if *arity == 2 {
                vec!["x".to_string(), "y".to_string()]
            } else {
                (0..*arity).map(|i| format!("h{i}")).collect()
            };
            let decls = vars
                .iter()
                .map(|v| format!("{v}: host"))
                .collect::<Vec<_>>()
                .join(", ");
            let args_spaced = vars.join(", ");
            let args_tight = vars.join(",");
            let rg = rev_guard_hosts(&vars);
            if rg.is_empty() {
                out.push_str(&format!("query {decls}; event({comp}({args_spaced})).\n"));
                expected_obligations.push((
                    format!("event({comp}({args_tight}))"),
                    ObligationKind::ReachabilityQuery,
                ));
            } else {
                out.push_str(&format!(
                    "query {decls}; event({comp}({args_spaced})) ==> {rg}.\n"
                ));
                expected_obligations.push((
                    format!("event({comp}({args_tight})) ==> {rg}"),
                    ObligationKind::ReachabilityQuery,
                ));
            }
        }

        let mut sanity_events_done = BTreeSet::new();
        for ob in &model.obligations {
            match ob {
                SecurityObligation::Secrecy { id, .. } => {
                    if !emitted_sec_ids.contains(id) {
                        return Err(ModelError::UnsupportedConstruct(format!(
                            "failed to emit Secrecy obligation `{id}` in ProVerif model"
                        )));
                    }
                    let ev = &sec_events[id];
                    let rg = rev_guard_hosts(&["a".to_string(), "b".to_string()]);
                    if sanity_events_done.insert(ev.clone()) {
                        if rg.is_empty() {
                            out.push_str(&format!(
                                "query a: host, b: host, s: bitstring; event({ev}(a, b, s)).\n"
                            ));
                            expected_obligations.push((
                                format!("event({ev}(a,b,s))"),
                                ObligationKind::ReachabilityQuery,
                            ));
                        } else {
                            out.push_str(&format!(
                                "query a: host, b: host, s: bitstring; event({ev}(a, b, s)) ==> {rg}.\n"
                            ));
                            expected_obligations.push((
                                format!("event({ev}(a,b,s)) ==> {rg}"),
                                ObligationKind::ReachabilityQuery,
                            ));
                        }
                    }
                    if rg.is_empty() {
                        out.push_str(&format!(
                            "query a: host, b: host, s: bitstring; event({ev}(a, b, s)) && attacker(s).\n"
                        ));
                    } else {
                        out.push_str(&format!(
                            "query a: host, b: host, s: bitstring; event({ev}(a, b, s)) && attacker(s) ==> {rg}.\n"
                        ));
                    }
                    expected_obligations.push((
                        if rg.is_empty() {
                            format!("event({ev}(a,b,s)) && attacker(s)")
                        } else {
                            format!("event({ev}(a,b,s)) && attacker(s) ==> {rg}")
                        },
                        ObligationKind::SecurityAllTraces,
                    ));
                }
                SecurityObligation::InjectiveAgreement {
                    id,
                    commit_role,
                    running_role,
                    ..
                } => {
                    let pair = (commit_role.clone(), running_role.clone());
                    if !emitted_commit_pairs.contains(&pair)
                        || !emitted_running_pairs.contains(&pair)
                    {
                        return Err(ModelError::UnsupportedConstruct(format!(
                            "failed to emit InjectiveAgreement obligation `{id}` in ProVerif model (commit_emitted={}, running_emitted={})",
                            emitted_commit_pairs.contains(&pair),
                            emitted_running_pairs.contains(&pair)
                        )));
                    }
                    let cev = &commit_events[&pair];
                    let rev = &running_events[&pair];
                    let rg = rev_guard_hosts(&["a".to_string(), "b".to_string()]);
                    if sanity_events_done.insert(cev.clone()) {
                        if rg.is_empty() {
                            out.push_str(&format!(
                                "query a: host, b: host, t: bitstring; event({cev}(a, b, t)).\n"
                            ));
                            expected_obligations.push((
                                format!("event({cev}(a,b,t))"),
                                ObligationKind::ReachabilityQuery,
                            ));
                        } else {
                            out.push_str(&format!(
                                "query a: host, b: host, t: bitstring; event({cev}(a, b, t)) ==> {rg}.\n"
                            ));
                            expected_obligations.push((
                                format!("event({cev}(a,b,t)) ==> {rg}"),
                                ObligationKind::ReachabilityQuery,
                            ));
                        }
                    }
                    let rhs = if rg.is_empty() {
                        format!("inj-event({rev}(b, a, t))")
                    } else {
                        format!("inj-event({rev}(b, a, t)) || {rg}")
                    };
                    out.push_str(&format!(
                        "query a: host, b: host, t: bitstring; inj-event({cev}(a, b, t)) ==> {rhs}.\n"
                    ));
                    expected_obligations.push((
                        format!("inj-event({cev}(a,b,t)) ==> {rhs}"),
                        ObligationKind::SecurityAllTraces,
                    ));
                }
                SecurityObligation::KeystreamUnique { .. } => {
                    return Err(ModelError::UnsupportedConstruct(
                        "KeystreamUnique unsupported in ProVerif".to_string(),
                    ));
                }
                SecurityObligation::DiffEquiv { id } => {
                    if !model.has_diff {
                        return Err(ModelError::UnsupportedConstruct(format!(
                            "DiffEquiv obligation `{id}` cannot be emitted in non-diff ProVerif model"
                        )));
                    }
                }
            }
        }
    }
    out.push('\n');
    out.push_str(&role_bodies);

    // Emit main process instantiating distinct honest & dishonest hosts
    out.push_str("process\n");
    if model.has_pke {
        let mut sk_names: BTreeMap<String, String> = BTreeMap::new();
        for role in &model.roles {
            let sk = format!("sk_{}", role_slugs[&role.name]);
            sk_names.insert(role.name.clone(), sk.clone());
            out.push_str(&format!("  new {sk}: skey;\n"));
        }
        for role in &model.roles {
            let hn = &host_names[&role.name];
            let sk = &sk_names[&role.name];
            out.push_str(&format!(
                "  insert pkTable({hn}, pk({sk})); out(ov_net_ch, pk({sk}));\n"
            ));
        }
        if malicious {
            out.push_str("  new skI: skey;\n");
            out.push_str("  insert pkTable(dishI, pk(skI)); out(ov_net_ch, pk(skI));\n");
            out.push_str("  event RevLtk(dishI); out(ov_net_ch, skI);\n");
        }
        let kargs = if !model.shared_keys.is_empty() {
            for k in &model.shared_keys {
                out.push_str(&format!("  new {k}_ab: bitstring;\n"));
            }
            model
                .shared_keys
                .iter()
                .map(|k| format!(", {k}_ab"))
                .collect::<String>()
        } else {
            String::new()
        };
        let mut procs = Vec::new();
        if is_multi_peer {
            for role in &model.roles {
                let hn = &host_names[&role.name];
                let sk = &sk_names[&role.name];
                procs.push(format!("(!Role_{}({hn}, {sk}{kargs}))", role.safe_name));
            }
        } else {
            for role in &model.roles {
                for host_role in &model.roles {
                    let hn = &host_names[&host_role.name];
                    let sk = &sk_names[&host_role.name];
                    procs.push(format!("(!Role_{}({hn}, {sk}{kargs}))", role.safe_name));
                }
            }
        }
        out.push_str(&format!("  {}\n", procs.join(" | ")));
    } else if !model.shared_keys.is_empty() {
        for k in &model.shared_keys {
            out.push_str(&format!("  new {k}_ab: bitstring;\n"));
        }
        let kargs = model
            .shared_keys
            .iter()
            .map(|k| format!("{k}_ab"))
            .collect::<Vec<_>>()
            .join(", ");
        let mut procs = Vec::new();
        for role in &model.roles {
            let self_h = &host_names[&role.name];
            if is_multi_peer {
                let mut args = vec![self_h.clone()];
                for p in role_peer_params.get(&role.name).into_iter().flatten() {
                    args.push(host_names.get(p).unwrap_or(self_h).clone());
                }
                args.push(kargs.clone());
                procs.push(format!("(!Role_{}({}))", role.safe_name, args.join(", ")));
            } else if role.knows_peer_initially {
                let peer_h = model
                    .roles
                    .iter()
                    .find(|r| r.name != role.name)
                    .map(|r| host_names[&r.name].as_str())
                    .unwrap_or(self_h.as_str());
                procs.push(format!(
                    "(!Role_{}({self_h}, {peer_h}, {kargs}))",
                    role.safe_name
                ));
            } else {
                procs.push(format!("(!Role_{}({self_h}, {kargs}))", role.safe_name));
            }
        }
        out.push_str(&format!("  {}\n", procs.join(" | ")));
    } else {
        let mut procs = Vec::new();
        for role in &model.roles {
            let self_h = &host_names[&role.name];
            if is_multi_peer {
                let mut args = vec![self_h.clone()];
                for p in role_peer_params.get(&role.name).into_iter().flatten() {
                    args.push(host_names.get(p).unwrap_or(self_h).clone());
                }
                procs.push(format!("(!Role_{}({}))", role.safe_name, args.join(", ")));
            } else if role.knows_peer_initially {
                let peer_h = model
                    .roles
                    .iter()
                    .find(|r| r.name != role.name)
                    .map(|r| host_names[&r.name].as_str())
                    .unwrap_or(self_h.as_str());
                procs.push(format!("(!Role_{}({self_h}, {peer_h}))", role.safe_name));
            } else {
                procs.push(format!("(!Role_{}({self_h}))", role.safe_name));
            }
        }
        out.push_str(&format!("  {}\n", procs.join(" | ")));
    }

    Ok(TranslatedProVerif {
        model_name: model.safe_name.clone(),
        source: out,
        expected_obligations,
        model_digest: model.model_digest(),
        is_equiv: diff_mode,
        swap_choice,
    })
}

fn build_role_slugs(roles: &[ProtocolRole]) -> BTreeMap<String, String> {
    let mut used = BTreeSet::new();
    let mut slugs = BTreeMap::new();
    for role in roles {
        let base = role.safe_name.to_ascii_lowercase();
        let mut candidate = base.clone();
        if !used.insert(candidate.clone()) {
            candidate = format!("{base}_{}", role.index);
            let mut n = 0usize;
            while !used.insert(candidate.clone()) {
                n += 1;
                candidate = format!("{base}_{}_{n}", role.index);
            }
        }
        slugs.insert(role.name.clone(), candidate);
    }
    slugs
}

fn build_peer_var_map(
    peers: &[String],
    role_slugs: &BTreeMap<String, String>,
    is_multi_peer: bool,
) -> Result<BTreeMap<String, (String, String)>, ModelError> {
    let mut map = BTreeMap::new();
    let mut used = BTreeSet::new();
    for p in peers {
        if !is_multi_peer {
            map.insert(p.clone(), ("peer_h".to_string(), "pk_peer".to_string()));
            continue;
        }
        let base = match role_slugs.get(p) {
            Some(s) => s.clone(),
            None => sanitize_ident(p)?.to_ascii_lowercase(),
        };
        let mut slug = base.clone();
        let mut n = 0usize;
        while !used.insert(slug.clone()) {
            n += 1;
            slug = format!("{base}_{n}");
        }
        map.insert(p.clone(), (format!("peer_{slug}"), format!("pk_{slug}")));
    }
    Ok(map)
}

fn collect_role_peers(role: &ProtocolRole, obligations: &[SecurityObligation]) -> Vec<String> {
    let mut peers: Vec<String> = Vec::new();
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut push = |name: &str| {
        if name != role.name && seen.insert(name.to_string()) {
            peers.push(name.to_string());
        }
    };
    if let Some(p) = &role.peer_role {
        push(p);
    }
    for step in &role.steps {
        collect_step_peers(step, &mut push);
    }
    for ob in obligations {
        match ob {
            SecurityObligation::Secrecy { role: r, peer, .. } if r == &role.name => push(peer),
            SecurityObligation::InjectiveAgreement {
                commit_role,
                running_role,
                ..
            } => {
                if commit_role == &role.name {
                    push(running_role);
                }
                if running_role == &role.name {
                    push(commit_role);
                }
            }
            SecurityObligation::Secrecy { .. }
            | SecurityObligation::KeystreamUnique { .. }
            | SecurityObligation::DiffEquiv { .. } => {}
        }
    }
    peers
}

fn collect_step_peers(step: &RoleStep, push: &mut impl FnMut(&str)) {
    match step {
        RoleStep::FreshNonce { .. }
        | RoleStep::FreshSessionKey { .. }
        | RoleStep::KeystreamUse { .. } => {}
        RoleStep::Send { to_role, msg, .. } => {
            push(to_role);
            collect_term_peers(msg, push);
        }
        RoleStep::Recv { from_role, .. } => push(from_role),
        RoleStep::Bind { term, .. } | RoleStep::Output { term } => collect_term_peers(term, push),
        RoleStep::AssertEq { lhs, rhs } => {
            collect_term_peers(lhs, push);
            collect_term_peers(rhs, push);
        }
        RoleStep::Verify { cond } => collect_term_peers(cond, push),
        RoleStep::If {
            cond,
            then_steps,
            else_steps,
        } => {
            collect_term_peers(cond, push);
            for s in then_steps {
                collect_step_peers(s, push);
            }
            for s in else_steps {
                collect_step_peers(s, push);
            }
        }
    }
}

fn collect_term_peers(term: &SymTerm, push: &mut impl FnMut(&str)) {
    match term {
        SymTerm::PartyId(pid) => push(pid),
        SymTerm::PubKey { role } => push(role),
        SymTerm::Var(_)
        | SymTerm::Const(_)
        | SymTerm::SecKey { .. }
        | SymTerm::SymKey(_)
        | SymTerm::PublicMsg(_)
        | SymTerm::Gen => {}
        SymTerm::Tuple(items) => items.iter().for_each(|i| collect_term_peers(i, push)),
        SymTerm::Aenc { msg, pk } => {
            collect_term_peers(msg, push);
            collect_term_peers(pk, push);
        }
        SymTerm::Adec { ct, sk } => {
            collect_term_peers(ct, push);
            collect_term_peers(sk, push);
        }
        SymTerm::Senc { msg, key } => {
            collect_term_peers(msg, push);
            collect_term_peers(key, push);
        }
        SymTerm::Sdec { ct, key } => {
            collect_term_peers(ct, push);
            collect_term_peers(key, push);
        }
        SymTerm::Hash(x) => collect_term_peers(x, push),
        SymTerm::Hmac { key, msg } => {
            collect_term_peers(key, push);
            collect_term_peers(msg, push);
        }
        SymTerm::Sign { msg, sk } => {
            collect_term_peers(msg, push);
            collect_term_peers(sk, push);
        }
        SymTerm::DhExp { base, exp } => {
            collect_term_peers(base, push);
            collect_term_peers(exp, push);
        }
        SymTerm::Xor { lhs, rhs } => {
            collect_term_peers(lhs, push);
            collect_term_peers(rhs, push);
        }
        SymTerm::Diff { left, right } => {
            collect_term_peers(left, push);
            collect_term_peers(right, push);
        }
        SymTerm::Eq { lhs, rhs } => {
            collect_term_peers(lhs, push);
            collect_term_peers(rhs, push);
        }
        SymTerm::FuncApp { args, .. } => args.iter().for_each(|a| collect_term_peers(a, push)),
    }
}

fn peer_needs_prebind(steps: &[RoleStep], peer: &str) -> bool {
    for step in steps {
        if let RoleStep::Recv {
            from_role, expect, ..
        } = step
        {
            if from_role == peer && recv_expect_binds_peer(expect) {
                return false;
            }
        }
        // A `Send { to_role }` or `Recv { from_role }` without a `BindPeer` does not require
        // reading the peer's host variable in terms, unless a term inside references it.
        let mut term_used = false;
        match step {
            RoleStep::Send { msg, .. } => {
                collect_term_peers(msg, &mut |name| {
                    if name == peer {
                        term_used = true;
                    }
                });
            }
            RoleStep::Bind { term, .. } | RoleStep::Output { term } => {
                collect_term_peers(term, &mut |name| {
                    if name == peer {
                        term_used = true;
                    }
                });
            }
            RoleStep::AssertEq { lhs, rhs } => {
                collect_term_peers(lhs, &mut |name| {
                    if name == peer {
                        term_used = true;
                    }
                });
                collect_term_peers(rhs, &mut |name| {
                    if name == peer {
                        term_used = true;
                    }
                });
            }
            RoleStep::Verify { cond } => {
                collect_term_peers(cond, &mut |name| {
                    if name == peer {
                        term_used = true;
                    }
                });
            }
            RoleStep::If { .. }
            | RoleStep::FreshNonce { .. }
            | RoleStep::FreshSessionKey { .. }
            | RoleStep::Recv { .. }
            | RoleStep::KeystreamUse { .. } => {}
        }
        if term_used || matches!(step, RoleStep::Recv { from_role, expect, .. } if from_role == peer && recv_expect_checks_peer(expect))
        {
            return true;
        }
    }
    true
}

fn recv_expect_binds_peer(expect: &RecvExpect) -> bool {
    match expect {
        RecvExpect::RawVar => false,
        RecvExpect::AencSingle { item } => matches!(item, RecvPatternItem::BindPeer),
        RecvExpect::AencTuple { items } | RecvExpect::PlainTuple { items } => {
            items.iter().any(|it| matches!(it, RecvPatternItem::BindPeer))
        }
    }
}

fn recv_expect_checks_peer(expect: &RecvExpect) -> bool {
    match expect {
        RecvExpect::RawVar => false,
        RecvExpect::AencSingle { item } => matches!(item, RecvPatternItem::CheckPeer),
        RecvExpect::AencTuple { items } | RecvExpect::PlainTuple { items } => {
            items.iter().any(|it| matches!(it, RecvPatternItem::CheckPeer))
        }
    }
}

fn collect_step_consts(step: &RoleStep, out: &mut BTreeSet<String>) {
    match step {
        RoleStep::FreshNonce { .. }
        | RoleStep::FreshSessionKey { .. }
        | RoleStep::Recv { .. }
        | RoleStep::KeystreamUse { .. } => {}
        RoleStep::Bind { term, .. } | RoleStep::Output { term } => collect_term_consts(term, out),
        RoleStep::Send { msg, .. } => collect_term_consts(msg, out),
        RoleStep::AssertEq { lhs, rhs } => {
            collect_term_consts(lhs, out);
            collect_term_consts(rhs, out);
        }
        RoleStep::Verify { cond } => collect_term_consts(cond, out),
        RoleStep::If {
            cond,
            then_steps,
            else_steps,
        } => {
            collect_term_consts(cond, out);
            for s in then_steps {
                collect_step_consts(s, out);
            }
            for s in else_steps {
                collect_step_consts(s, out);
            }
        }
    }
}

fn is_total_pure_hoistable_term(term: &SymTerm) -> bool {
    match term {
        SymTerm::Var(_)
        | SymTerm::Const(_)
        | SymTerm::SymKey(_)
        | SymTerm::PublicMsg(_)
        | SymTerm::Gen => true,
        SymTerm::Tuple(vs) => vs.iter().all(is_total_pure_hoistable_term),
        SymTerm::Aenc { msg, pk } => {
            is_total_pure_hoistable_term(msg) && is_total_pure_hoistable_term(pk)
        }
        SymTerm::Senc { msg, key } => {
            is_total_pure_hoistable_term(msg) && is_total_pure_hoistable_term(key)
        }
        SymTerm::Hash(x) => is_total_pure_hoistable_term(x),
        SymTerm::Hmac { key, msg } => {
            is_total_pure_hoistable_term(key) && is_total_pure_hoistable_term(msg)
        }
        SymTerm::Sign { msg, sk } => {
            is_total_pure_hoistable_term(msg) && is_total_pure_hoistable_term(sk)
        }
        SymTerm::DhExp { base, exp } => {
            is_total_pure_hoistable_term(base) && is_total_pure_hoistable_term(exp)
        }
        SymTerm::Xor { lhs, rhs } => {
            is_total_pure_hoistable_term(lhs) && is_total_pure_hoistable_term(rhs)
        }
        SymTerm::PartyId(_)
        | SymTerm::PubKey { .. }
        | SymTerm::SecKey { .. }
        | SymTerm::Adec { .. }
        | SymTerm::Sdec { .. }
        | SymTerm::Diff { .. }
        | SymTerm::Eq { .. }
        | SymTerm::FuncApp { .. } => false,
    }
}

fn collect_term_vars(term: &SymTerm, out: &mut BTreeSet<String>) {
    match term {
        SymTerm::Var(v) => {
            out.insert(v.clone());
        }
        SymTerm::Const(_)
        | SymTerm::PartyId(_)
        | SymTerm::PubKey { .. }
        | SymTerm::SecKey { .. }
        | SymTerm::SymKey(_)
        | SymTerm::PublicMsg(_)
        | SymTerm::Gen => {}
        SymTerm::Tuple(vs) => vs.iter().for_each(|v| collect_term_vars(v, out)),
        SymTerm::Aenc { msg, pk } => {
            collect_term_vars(msg, out);
            collect_term_vars(pk, out);
        }
        SymTerm::Adec { ct, sk } => {
            collect_term_vars(ct, out);
            collect_term_vars(sk, out);
        }
        SymTerm::Senc { msg, key } => {
            collect_term_vars(msg, out);
            collect_term_vars(key, out);
        }
        SymTerm::Sdec { ct, key } => {
            collect_term_vars(ct, out);
            collect_term_vars(key, out);
        }
        SymTerm::Hash(x) => collect_term_vars(x, out),
        SymTerm::Hmac { key, msg } => {
            collect_term_vars(key, out);
            collect_term_vars(msg, out);
        }
        SymTerm::Sign { msg, sk } => {
            collect_term_vars(msg, out);
            collect_term_vars(sk, out);
        }
        SymTerm::DhExp { base, exp } => {
            collect_term_vars(base, out);
            collect_term_vars(exp, out);
        }
        SymTerm::Xor { lhs, rhs } => {
            collect_term_vars(lhs, out);
            collect_term_vars(rhs, out);
        }
        SymTerm::Diff { left, right } => {
            collect_term_vars(left, out);
            collect_term_vars(right, out);
        }
        SymTerm::Eq { lhs, rhs } => {
            collect_term_vars(lhs, out);
            collect_term_vars(rhs, out);
        }
        SymTerm::FuncApp { args, .. } => {
            args.iter().for_each(|a| collect_term_vars(a, out));
        }
    }
}

fn recv_referenced_or_bound_vars(msg_var: &str, expect: &RecvExpect) -> BTreeSet<String> {
    let mut vars = BTreeSet::new();
    vars.insert(msg_var.to_string());
    match expect {
        RecvExpect::RawVar => {}
        RecvExpect::AencSingle { item } => match item {
            RecvPatternItem::CheckVar(v) | RecvPatternItem::BindVar(v) => {
                vars.insert(v.clone());
            }
            RecvPatternItem::CheckPeer | RecvPatternItem::BindPeer => {}
        },
        RecvExpect::AencTuple { items } | RecvExpect::PlainTuple { items } => {
            for item in items {
                match item {
                    RecvPatternItem::CheckVar(v) | RecvPatternItem::BindVar(v) => {
                        vars.insert(v.clone());
                    }
                    RecvPatternItem::CheckPeer | RecvPatternItem::BindPeer => {}
                }
            }
        }
    }
    vars
}

fn collect_term_consts(term: &SymTerm, out: &mut BTreeSet<String>) {
    match term {
        SymTerm::Const(c) | SymTerm::PublicMsg(c) => {
            out.insert(c.clone());
        }
        SymTerm::Var(_)
        | SymTerm::PartyId(_)
        | SymTerm::PubKey { .. }
        | SymTerm::SecKey { .. }
        | SymTerm::SymKey(_)
        | SymTerm::Gen => {}
        SymTerm::Tuple(vs) => vs.iter().for_each(|v| collect_term_consts(v, out)),
        SymTerm::Aenc { msg, pk } => {
            collect_term_consts(msg, out);
            collect_term_consts(pk, out);
        }
        SymTerm::Adec { ct, sk } => {
            collect_term_consts(ct, out);
            collect_term_consts(sk, out);
        }
        SymTerm::Senc { msg, key } => {
            collect_term_consts(msg, out);
            collect_term_consts(key, out);
        }
        SymTerm::Sdec { ct, key } => {
            collect_term_consts(ct, out);
            collect_term_consts(key, out);
        }
        SymTerm::Hash(x) => collect_term_consts(x, out),
        SymTerm::Hmac { key, msg } => {
            collect_term_consts(key, out);
            collect_term_consts(msg, out);
        }
        SymTerm::Sign { msg, sk } => {
            collect_term_consts(msg, out);
            collect_term_consts(sk, out);
        }
        SymTerm::DhExp { base, exp } => {
            collect_term_consts(base, out);
            collect_term_consts(exp, out);
        }
        SymTerm::Xor { lhs, rhs } => {
            collect_term_consts(lhs, out);
            collect_term_consts(rhs, out);
        }
        SymTerm::Diff { left, right } => {
            collect_term_consts(left, out);
            collect_term_consts(right, out);
        }
        SymTerm::Eq { lhs, rhs } => {
            collect_term_consts(lhs, out);
            collect_term_consts(rhs, out);
        }
        SymTerm::FuncApp { args, .. } => {
            args.iter().for_each(|a| collect_term_consts(a, out));
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn render_pv_term(
    term: &SymTerm,
    role: &ProtocolRole,
    peer_map: &BTreeMap<String, (String, String)>,
    env: &BTreeMap<String, String>,
    typed_dh: &BTreeSet<String>,
    msg_tag: Option<&str>,
    swap_choice: bool,
    diff_mode: bool,
) -> Result<String, ModelError> {
    Ok(match term {
        SymTerm::Var(v) => pv_lookup_var(v, env).unwrap_or_else(|| v.clone()),
        SymTerm::Const(c) | SymTerm::PublicMsg(c) => c.clone(),
        SymTerm::SymKey(k) => k.clone(),
        SymTerm::Gen => "g".to_string(),
        SymTerm::PartyId(pid) => {
            if pid == &role.name {
                "self_h".to_string()
            } else {
                peer_map
                    .get(pid)
                    .map(|(pvar, _)| pvar.clone())
                    .unwrap_or_else(|| "peer_h".to_string())
            }
        }
        SymTerm::PubKey { role: owner } => {
            if owner == &role.name {
                "pk(sk_self)".to_string()
            } else {
                peer_map
                    .get(owner)
                    .map(|(_, pkvar)| pkvar.clone())
                    .unwrap_or_else(|| "pk_peer".to_string())
            }
        }
        SymTerm::SecKey { .. } => "sk_self".to_string(),
        SymTerm::Tuple(items) => {
            let mut parts = Vec::with_capacity(items.len());
            for i in items {
                parts.push(render_pv_term(
                    i,
                    role,
                    peer_map,
                    env,
                    typed_dh,
                    None,
                    swap_choice,
                    diff_mode,
                )?);
            }
            format!("({})", parts.join(", "))
        }
        SymTerm::Aenc { msg, pk } => {
            let m = match (msg_tag, msg.as_ref()) {
                (Some(tag), SymTerm::Tuple(items)) => {
                    let mut parts = vec![tag.to_string()];
                    for i in items {
                        parts.push(render_pv_term(
                            i,
                            role,
                            peer_map,
                            env,
                            typed_dh,
                            None,
                            swap_choice,
                            diff_mode,
                        )?);
                    }
                    format!("({})", parts.join(", "))
                }
                (Some(tag), other) => format!(
                    "({tag}, {})",
                    render_pv_term(
                        other,
                        role,
                        peer_map,
                        env,
                        typed_dh,
                        None,
                        swap_choice,
                        diff_mode
                    )?
                ),
                (None, other) => render_pv_term(
                    other,
                    role,
                    peer_map,
                    env,
                    typed_dh,
                    None,
                    swap_choice,
                    diff_mode,
                )?,
            };
            let k = render_pv_term(pk, role, peer_map, env, typed_dh, None, swap_choice, diff_mode)?;
            format!("aenc({m}, {k})")
        }
        SymTerm::Adec { ct, sk } => format!(
            "adec({}, {})",
            render_pv_term(ct, role, peer_map, env, typed_dh, None, swap_choice, diff_mode)?,
            render_pv_term(sk, role, peer_map, env, typed_dh, None, swap_choice, diff_mode)?
        ),
        SymTerm::Senc { msg, key } => format!(
            "senc({}, {})",
            render_pv_term(msg, role, peer_map, env, typed_dh, None, swap_choice, diff_mode)?,
            render_pv_term(key, role, peer_map, env, typed_dh, None, swap_choice, diff_mode)?
        ),
        SymTerm::Sdec { ct, key } => format!(
            "sdec({}, {})",
            render_pv_term(ct, role, peer_map, env, typed_dh, None, swap_choice, diff_mode)?,
            render_pv_term(key, role, peer_map, env, typed_dh, None, swap_choice, diff_mode)?
        ),
        SymTerm::Hash(x) => {
            let rendered_x =
                render_pv_term(x, role, peer_map, env, typed_dh, None, swap_choice, diff_mode)?;
            let inner = if matches!(x.as_ref(), SymTerm::DhExp { .. })
                || matches!(x.as_ref(), SymTerm::Var(v) if typed_dh.contains(v))
            {
                format!("g2b({rendered_x})")
            } else {
                rendered_x
            };
            format!("hash({inner})")
        }
        SymTerm::Hmac { key, msg } => format!(
            "hmac({}, {})",
            render_pv_term(key, role, peer_map, env, typed_dh, None, swap_choice, diff_mode)?,
            render_pv_term(msg, role, peer_map, env, typed_dh, None, swap_choice, diff_mode)?
        ),
        SymTerm::Sign { msg, sk } => format!(
            "sign({}, {})",
            render_pv_term(msg, role, peer_map, env, typed_dh, None, swap_choice, diff_mode)?,
            render_pv_term(sk, role, peer_map, env, typed_dh, None, swap_choice, diff_mode)?
        ),
        SymTerm::DhExp { base, exp } => format!(
            "exp({}, {})",
            render_pv_term(base, role, peer_map, env, typed_dh, None, swap_choice, diff_mode)?,
            render_pv_term(exp, role, peer_map, env, typed_dh, None, swap_choice, diff_mode)?
        ),
        SymTerm::Xor { .. } => {
            return Err(ModelError::UnsupportedConstruct(
                "ProVerif does not faithfully support associative-commutative XOR; use Tamarin for XOR protocols"
                    .to_string(),
            ));
        }
        SymTerm::Diff { left, right } => {
            if !diff_mode {
                render_pv_term(
                    left,
                    role,
                    peer_map,
                    env,
                    typed_dh,
                    None,
                    swap_choice,
                    diff_mode,
                )?
            } else {
                let (a, b) = if swap_choice {
                    (right, left)
                } else {
                    (left, right)
                };
                format!(
                    "choice[{}, {}]",
                    render_pv_term(a, role, peer_map, env, typed_dh, None, swap_choice, diff_mode)?,
                    render_pv_term(b, role, peer_map, env, typed_dh, None, swap_choice, diff_mode)?
                )
            }
        }
        SymTerm::Eq { lhs, rhs } => format!(
            "({} = {})",
            render_pv_term(lhs, role, peer_map, env, typed_dh, None, swap_choice, diff_mode)?,
            render_pv_term(rhs, role, peer_map, env, typed_dh, None, swap_choice, diff_mode)?
        ),
        SymTerm::FuncApp { name, args } => {
            let mut parts = Vec::with_capacity(args.len());
            for a in args {
                parts.push(render_pv_term(
                    a,
                    role,
                    peer_map,
                    env,
                    typed_dh,
                    None,
                    swap_choice,
                    diff_mode,
                )?);
            }
            format!("{name}({})", parts.join(", "))
        }
    })
}

fn pv_lookup_var(var: &str, env: &BTreeMap<String, String>) -> Option<String> {
    if let Some(v) = env.get(var) {
        return Some(v.clone());
    }
    if let Some(stem) = var.strip_suffix("_rec") {
        if let Some(v) = env.get(stem) {
            return Some(v.clone());
        }
    }
    if let Some(stem) = var.strip_suffix("i_rec") {
        if let Some(v) = env.get(&format!("{stem}_i")) {
            return Some(v.clone());
        }
    }
    if let Some(stem) = var.strip_suffix("r_rec") {
        if let Some(v) = env.get(&format!("{stem}_r")) {
            return Some(v.clone());
        }
    }
    None
}

fn pv_agree_tuple(vars: &[String], env: &BTreeMap<String, String>) -> Option<String> {
    let mut parts = Vec::with_capacity(vars.len());
    for v in vars {
        parts.push(pv_lookup_var(v, env)?);
    }
    if parts.len() == 1 {
        Some(parts.remove(0))
    } else {
        Some(format!("({})", parts.join(", ")))
    }
}

struct PvTempDir(PathBuf);

impl PvTempDir {
    fn create() -> Result<Self, String> {
        let seq = PV_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("proofoven_proverif_{}_{}", std::process::id(), seq));
        std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
        Ok(Self(dir))
    }
}

impl Drop for PvTempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Execute `proverif` on a `.pv` model and return a fail-closed parsed report.
pub fn run_proverif(
    pv_source: &str,
    expected_obligations: &[(String, ObligationKind)],
    opts: &ProVerifRunOptions,
) -> Result<ParsedEngineReport, ProVerifExecError> {
    if !opts.allow_axioms {
        validate_proverif_model(pv_source).map_err(ProVerifExecError::GuardRejected)?;
    }

    let (bin_path, detected_version) = if let Some(ov) = &opts.binary_override {
        if !ov.exists() {
            return Err(ProVerifExecError::Unavailable {
                binary: ov.display().to_string(),
                install_hint: "Install ProVerif 2.05 via opam (`opam install proverif.2.05`) or place binary in PATH / ~/.local/bin.".to_string(),
            });
        }
        let mut ver_cmd = Command::new(ov);
        ver_cmd
            .arg("-help")
            .env("PATH", augmented_path_env())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        let (stdout_v, stderr_v, _exit_v, timed_out_v) =
            run_command_with_timeout(ver_cmd, Duration::from_secs(5)).map_err(|e| {
                ProVerifExecError::Unavailable {
                    binary: ov.display().to_string(),
                    install_hint: format!("Failed to probe ProVerif version: {e}"),
                }
            })?;
        if timed_out_v {
            return Err(ProVerifExecError::Unavailable {
                binary: format!("{} (version probe timed out)", ov.display()),
                install_hint: "Install ProVerif 2.05 via opam (`opam install proverif.2.05`) or place binary in PATH / ~/.local/bin.".to_string(),
            });
        }
        let combined_v = format!("{stdout_v}\n{stderr_v}");
        let parsed = crate::registry::parse_proverif_version(&combined_v);
        match parsed {
            Some((maj, min)) if (maj, min) >= (2, 5) => {
                let banner = combined_v
                    .lines()
                    .find(|l| crate::registry::parse_proverif_version(l).is_some())
                    .or_else(|| {
                        combined_v
                            .lines()
                            .find(|l| l.to_ascii_lowercase().contains("proverif"))
                    })
                    .map(|l| l.trim().to_string());
                (ov.clone(), banner)
            }
            Some((maj, min)) => {
                return Err(ProVerifExecError::Unavailable {
                    binary: format!("proverif ({maj}.{min:02}, need >= 2.05)"),
                    install_hint: "Install ProVerif 2.05 via opam (`opam install proverif.2.05`) or place binary in PATH / ~/.local/bin.".to_string(),
                });
            }
            None => {
                return Err(ProVerifExecError::Unavailable {
                    binary: format!("{} (missing or unparseable version banner)", ov.display()),
                    install_hint: "Install ProVerif 2.05 via opam (`opam install proverif.2.05`) or place binary in PATH / ~/.local/bin.".to_string(),
                });
            }
        }
    } else {
        let reg = EngineRegistry::new();
        let avail = match &opts.search_dirs {
            Some(dirs) => reg.probe_tool_in_dirs("proverif", dirs),
            None => reg.probe_tool("proverif"),
        };
        match avail {
            EngineAvailability::Available {
                path,
                detected_version,
            } => {
                let ver = if detected_version.is_empty() || detected_version == "unknown" {
                    None
                } else {
                    Some(detected_version)
                };
                (path, ver)
            }
            EngineAvailability::Unavailable {
                binary,
                install_hint,
            } => {
                return Err(ProVerifExecError::Unavailable {
                    binary,
                    install_hint,
                })
            }
            EngineAvailability::VersionMismatch {
                detected_version,
                required_version,
                install_hint,
                ..
            } => {
                return Err(ProVerifExecError::Unavailable {
                    binary: format!("proverif ({detected_version}, need {required_version})"),
                    install_hint,
                })
            }
            EngineAvailability::BuiltIn => unreachable!(),
        }
    };

    let tmp = PvTempDir::create().map_err(ProVerifExecError::Io)?;
    let pv_path = tmp.0.join("model.pv");
    std::fs::write(&pv_path, pv_source).map_err(|e| ProVerifExecError::Io(e.to_string()))?;

    let mut cmd = Command::new(&bin_path);
    cmd.arg(&pv_path)
        .env("PATH", augmented_path_env())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());

    let (stdout, stderr, exit_code, timed_out) = run_command_with_timeout(cmd, opts.timeout)
        .map_err(ProVerifExecError::Io)?;

    let mut report = parse_proverif_status(
        &stdout,
        &stderr,
        exit_code,
        timed_out,
        expected_obligations,
        opts.allow_axioms,
    );
    report.version = detected_version;
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn guard_p4_rejects_unverified_axiom() {
        let bad = "free c: channel.\naxiom x: bitstring; event(Foo(x)).\nprocess 0\n";
        assert!(validate_proverif_model(bad).is_err());

        let commented = "(* axiom x: bitstring; event(Foo(x)). *)\nfree c: channel.\nprocess 0\n";
        assert!(validate_proverif_model(commented).is_ok());
    }

    #[test]
    fn rt_w5_06_token_axiom_scanner_catches_midline_newline_comment_and_nesting() {
        assert!(validate_proverif_model("free c: channel. axiom x: bitstring; event(F(x)).\n").is_err());
        assert!(validate_proverif_model("axiom\nx: bitstring; event(F(x)).\n").is_err());
        assert!(validate_proverif_model("axiom(*c*)x: bitstring; event(F(x)).\n").is_err());
        assert!(validate_proverif_model("(* outer (* inner *) *) axiom x: bitstring.\n").is_err());
        assert!(validate_proverif_model("let s = \"(*\" in axiom x: bitstring.\n").is_err());
        assert!(validate_proverif_model("(* outer (* inner axiom *) still comment *)\nfree c: channel.\nprocess 0\n").is_ok());
        assert!(validate_proverif_model("free c: channel. let x = \"axiom\" in out(c, x).\n").is_ok());
    }

    #[test]
    fn collect_term_consts_exhaustive_includes_xor_and_all_nested_variants() {
        let mut consts = BTreeSet::new();
        let xor_term = SymTerm::Xor {
            lhs: Box::new(SymTerm::Const("c_xor_l".to_string())),
            rhs: Box::new(SymTerm::Const("c_xor_r".to_string())),
        };
        collect_term_consts(&xor_term, &mut consts);
        let adec_term = SymTerm::Adec {
            ct: Box::new(SymTerm::Const("c_adec_ct".to_string())),
            sk: Box::new(SymTerm::Const("c_adec_sk".to_string())),
        };
        collect_term_consts(&adec_term, &mut consts);
        let eq_term = SymTerm::Eq {
            lhs: Box::new(SymTerm::Const("c_eq_l".to_string())),
            rhs: Box::new(SymTerm::Const("c_eq_r".to_string())),
        };
        collect_term_consts(&eq_term, &mut consts);
        let if_step = RoleStep::If {
            cond: SymTerm::Const("c_if_cond".to_string()),
            then_steps: vec![RoleStep::Verify {
                cond: SymTerm::Const("c_verify".to_string()),
            }],
            else_steps: vec![RoleStep::Output {
                term: SymTerm::Const("c_else_out".to_string()),
            }],
        };
        collect_step_consts(&if_step, &mut consts);
        for expected in [
            "c_xor_l",
            "c_xor_r",
            "c_adec_ct",
            "c_adec_sk",
            "c_eq_l",
            "c_eq_r",
            "c_if_cond",
            "c_verify",
            "c_else_out",
        ] {
            assert!(consts.contains(expected), "missing {expected} in {consts:?}");
        }
    }
}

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

/// Translate an audited `SymbolicProtocolModel` into a ProVerif `2.05` `.pv` script.
///
/// When `swap_choice` is `true`, every `diff(L, R)` is emitted as `choice[R, L]`
/// for O12 equivalence symmetry verification.
pub fn translate_to_proverif(
    model: &SymbolicProtocolModel,
    swap_choice: bool,
) -> Result<TranslatedProVerif, ModelError> {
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
    out.push_str("free c: channel.\n");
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
    let mut running_events: BTreeMap<String, String> = BTreeMap::new();
    let mut commit_events: BTreeMap<String, String> = BTreeMap::new();
    let mut complete_events: BTreeMap<String, String> = BTreeMap::new();

    for role in &model.roles {
        let comp = format!("ProtoComplete_{}", role.safe_name);
        out.push_str(&format!("event {comp}(host, host).\n"));
        complete_events.insert(role.name.clone(), comp);
    }
    for ob in &model.obligations {
        match ob {
            SecurityObligation::Secrecy { id, .. } => {
                let ev = format!("Secret_{}", sanitize_ident(id)?);
                out.push_str(&format!("event {ev}(host, host, bitstring).\n"));
                sec_events.insert(id.clone(), ev);
            }
            SecurityObligation::InjectiveAgreement {
                commit_role,
                running_role,
                ..
            } => {
                if !running_events.contains_key(running_role) {
                    let ev = format!("Running_{}", sanitize_ident(running_role)?);
                    out.push_str(&format!("event {ev}(host, host, bitstring).\n"));
                    running_events.insert(running_role.clone(), ev);
                }
                if !commit_events.contains_key(commit_role) {
                    let ev = format!("Commit_{}", sanitize_ident(commit_role)?);
                    out.push_str(&format!("event {ev}(host, host, bitstring).\n"));
                    commit_events.insert(commit_role.clone(), ev);
                }
            }
            SecurityObligation::KeystreamUnique { .. } => {
                out.push_str("event UseKeystream(bitstring, bitstring).\n");
            }
            SecurityObligation::DiffEquiv { .. } => {}
        }
    }
    out.push('\n');

    // Declare honest hosts and dishonest insider
    out.push_str("free honestA: host.\n");
    out.push_str("free honestB: host.\n");
    if malicious {
        out.push_str("free dishI: host.\n");
    }
    out.push('\n');

    // Track which secrecy/running/commit events are actually emitted inside role processes.
    let mut role_bodies = String::new();
    let mut emitted_sec_ids: BTreeSet<String> = BTreeSet::new();
    let mut emitted_running_roles: BTreeSet<String> = BTreeSet::new();
    let mut emitted_commit_roles: BTreeSet<String> = BTreeSet::new();
    let mut emitted_complete_roles: BTreeSet<String> = BTreeSet::new();

    let mut sec_by_role: BTreeMap<String, Vec<(String, String)>> = BTreeMap::new();
    for ob in &model.obligations {
        if let SecurityObligation::Secrecy { id, role, var, .. } = ob {
            sec_by_role
                .entry(role.clone())
                .or_default()
                .push((id.clone(), var.clone()));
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
        let mut params = vec!["self_h: host".to_string()];
        if model.has_pke {
            params.push("sk_self: skey".to_string());
        }
        if role.knows_peer_initially && !model.has_pke && model.shared_keys.is_empty() {
            params.push("peer_h: host".to_string());
        }
        if !model.shared_keys.is_empty() {
            if role.knows_peer_initially {
                params.push("peer_h: host".to_string());
            }
            for k in &model.shared_keys {
                params.push(format!("{k}: bitstring"));
            }
        }
        role_bodies.push_str(&format!("let Role_{}({}) =\n", role.safe_name, params.join(", ")));

        let mut env: BTreeMap<String, String> = BTreeMap::new();
        let mut typed_dh_vars: BTreeSet<String> = BTreeSet::new();
        let mut knows_peer = !model.has_pke && (role.knows_peer_initially || !model.shared_keys.is_empty());
        let mut peer_pk_fetched = false;
        let mut indent = "  ".to_string();

        if model.has_pke && role.knows_peer_initially {
            role_bodies.push_str(&format!("{indent}in(c, peer_h: host);\n"));
            role_bodies.push_str(&format!("{indent}get pkTable(=peer_h, pk_peer) in\n"));
            knows_peer = true;
            peer_pk_fetched = true;
        }

        let mut emitted_sec_here = BTreeSet::new();
        // Semantics-preserving pi-calculus commute: hoist `Recv` ahead of immediately
        // preceding `FreshNonce`/`FreshSessionKey` steps that do not appear in the `Recv`
        // pattern. Prevents ProVerif 2.05 Horn-clause non-termination when `new b` precedes
        // `in(c, A)` on DH key-exchange queries.
        let mut ordered_steps = role.steps.clone();
        let mut idx = 1usize;
        while idx < ordered_steps.len() {
            if let RoleStep::Recv { expect, .. } = ordered_steps[idx].clone() {
                let mut j = idx;
                while j > 0 {
                    let prev_fresh_var = match &ordered_steps[j - 1] {
                        RoleStep::FreshNonce { var, .. } | RoleStep::FreshSessionKey { var } => {
                            Some(var.as_str())
                        }
                        _ => None,
                    };
                    let Some(fv) = prev_fresh_var else {
                        break;
                    };
                    let recv_mentions_fv = match &expect {
                        RecvExpect::RawVar => false,
                        RecvExpect::AencSingle { item } => matches!(item, RecvPatternItem::CheckVar(v) if v == fv),
                        RecvExpect::AencTuple { items } | RecvExpect::PlainTuple { items } => {
                            items.iter().any(|it| matches!(it, RecvPatternItem::CheckVar(v) if v == fv))
                        }
                    };
                    if recv_mentions_fv {
                        break;
                    }
                    ordered_steps.swap(j - 1, j);
                    j -= 1;
                }
            }
            idx += 1;
        }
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
                    if knows_peer {
                        if let Some(secs) = sec_by_role.get(&role.name) {
                            for (ob_id, svar) in secs {
                                if svar == var && emitted_sec_here.insert(ob_id.clone()) {
                                    let ev = &sec_events[ob_id];
                                    role_bodies.push_str(&format!(
                                        "{indent}event {ev}(self_h, peer_h, {var});\n"
                                    ));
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
                    msg_var, expect, ..
                } => {
                    let tag = send_tags.get(&(role.name.clone(), msg_var.clone())).cloned();
                    match expect {
                        RecvExpect::RawVar => {
                            let ty = if model.has_dh { "G" } else { "bitstring" };
                            role_bodies.push_str(&format!("{indent}in(c, {msg_var}: {ty});\n"));
                            env.insert(msg_var.clone(), msg_var.clone());
                            if model.has_dh {
                                typed_dh_vars.insert(msg_var.clone());
                            }
                        }
                        RecvExpect::AencTuple { items } => {
                            role_bodies.push_str(&format!("{indent}in(c, {msg_var}: bitstring);\n"));
                            let mut pats = Vec::new();
                            if let Some(t) = &tag {
                                pats.push(format!("={t}"));
                            }
                            for it in items {
                                match it {
                                    RecvPatternItem::CheckVar(v) => {
                                        let mapped = env.get(v).cloned().unwrap_or_else(|| v.clone());
                                        pats.push(format!("={mapped}"));
                                    }
                                    RecvPatternItem::CheckPeer => {
                                        pats.push("=peer_h".to_string());
                                    }
                                    RecvPatternItem::BindPeer => {
                                        knows_peer = true;
                                        pats.push("peer_h: host".to_string());
                                    }
                                    RecvPatternItem::BindVar(v) => {
                                        pats.push(format!("{v}: bitstring"));
                                        env.insert(v.clone(), v.clone());
                                    }
                                }
                            }
                            role_bodies.push_str(&format!(
                                "{indent}let ({}) = adec({msg_var}, sk_self) in\n",
                                pats.join(", ")
                            ));
                            if model.has_pke && !peer_pk_fetched && knows_peer {
                                role_bodies.push_str(&format!(
                                    "{indent}get pkTable(=peer_h, pk_peer) in\n"
                                ));
                                peer_pk_fetched = true;
                            }
                        }
                        RecvExpect::AencSingle { item } => {
                            role_bodies.push_str(&format!("{indent}in(c, {msg_var}: bitstring);\n"));
                            let inner = match item {
                                RecvPatternItem::CheckVar(v) => {
                                    let mapped = env.get(v).cloned().unwrap_or_else(|| v.clone());
                                    format!("={mapped}")
                                }
                                RecvPatternItem::CheckPeer => "=peer_h".to_string(),
                                RecvPatternItem::BindPeer => {
                                    knows_peer = true;
                                    "peer_h: host".to_string()
                                }
                                RecvPatternItem::BindVar(v) => {
                                    env.insert(v.clone(), v.clone());
                                    format!("{v}: bitstring")
                                }
                            };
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
                            role_bodies.push_str(&format!("{indent}in(c, {msg_var}: bitstring);\n"));
                            let mut pats = Vec::new();
                            for it in items {
                                match it {
                                    RecvPatternItem::CheckVar(v) => {
                                        let mapped = env.get(v).cloned().unwrap_or_else(|| v.clone());
                                        pats.push(format!("={mapped}"));
                                    }
                                    RecvPatternItem::CheckPeer => pats.push("=peer_h".to_string()),
                                    RecvPatternItem::BindPeer => {
                                        knows_peer = true;
                                        pats.push("peer_h: host".to_string());
                                    }
                                    RecvPatternItem::BindVar(v) => {
                                        pats.push(format!("{v}: bitstring"));
                                        env.insert(v.clone(), v.clone());
                                    }
                                }
                            }
                            role_bodies.push_str(&format!(
                                "{indent}let ({}) = {msg_var} in\n",
                                pats.join(", ")
                            ));
                        }
                    }
                    // Emit pending Running event for responder right after `BindPeer` + nonces known
                    for (_id, _cr, rr, _vars, run_vars) in &agree_obs {
                        if &role.name == rr && knows_peer && !emitted_running_roles.contains(rr) {
                            if let Some(tup) = pv_agree_tuple(run_vars, &env) {
                                role_bodies.push_str(&format!(
                                    "{indent}event {}(self_h, peer_h, {tup});\n",
                                    running_events[rr]
                                ));
                                emitted_running_roles.insert(rr.clone());
                            }
                        }
                    }
                }
                RoleStep::Bind { var, term } => {
                    if matches!(term, SymTerm::Adec { .. }) {
                        continue;
                    }
                    let tag = send_tags.get(&(role.name.clone(), var.clone())).map(String::as_str);
                    let rendered = render_pv_term(term, role, &env, &typed_dh_vars, tag, swap_choice);
                    let is_g = matches!(term, SymTerm::DhExp { .. });
                    if is_g {
                        typed_dh_vars.insert(var.clone());
                    }
                    role_bodies.push_str(&format!("{indent}let {var} = {rendered} in\n"));
                    env.insert(var.clone(), var.clone());
                }
                RoleStep::AssertEq { lhs, rhs } => {
                    let l = render_pv_term(lhs, role, &env, &typed_dh_vars, None, swap_choice);
                    let r = render_pv_term(rhs, role, &env, &typed_dh_vars, None, swap_choice);
                    role_bodies.push_str(&format!("{indent}if {l} = {r} then\n"));
                    indent.push_str("  ");
                }
                RoleStep::Send { msg_var, msg, .. } => {
                    // Emit Running before sending message if all agreed vars are bound!
                    for (_id, _cr, rr, _vars, run_vars) in &agree_obs {
                        if &role.name == rr && knows_peer && !emitted_running_roles.contains(rr) {
                            if let Some(tup) = pv_agree_tuple(run_vars, &env) {
                                role_bodies.push_str(&format!(
                                    "{indent}event {}(self_h, peer_h, {tup});\n",
                                    running_events[rr]
                                ));
                                emitted_running_roles.insert(rr.clone());
                            }
                        }
                    }
                    // Emit Secrecy before sending if var is already bound and peer known
                    if knows_peer {
                        if let Some(secs) = sec_by_role.get(&role.name) {
                            for (ob_id, svar) in secs {
                                if !emitted_sec_here.contains(ob_id) {
                                    if let Some(expr) = pv_lookup_var(svar, &env) {
                                        let ev = &sec_events[ob_id];
                                        role_bodies.push_str(&format!(
                                            "{indent}event {ev}(self_h, peer_h, {expr});\n"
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
                        &env,
                        &typed_dh_vars,
                        tag.as_deref(),
                        swap_choice,
                    );
                    role_bodies.push_str(&format!("{indent}out(c, {rendered});\n"));
                }
                RoleStep::Output { .. } => {}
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
                if knows_peer {
                    if let Some(secs) = sec_by_role.get(&role.name) {
                        for (ob_id, svar) in secs {
                            if !emitted_sec_here.contains(ob_id) {
                                if let Some(expr) = pv_lookup_var(svar, &env) {
                                    let ev = &sec_events[ob_id];
                                    role_bodies.push_str(&format!(
                                        "{indent}event {ev}(self_h, peer_h, {expr});\n"
                                    ));
                                    emitted_sec_here.insert(ob_id.clone());
                                    emitted_sec_ids.insert(ob_id.clone());
                                }
                            }
                        }
                    }
                    for (_id, _cr, rr, _vars, run_vars) in &agree_obs {
                        if &role.name == rr && !emitted_running_roles.contains(rr) {
                            if let Some(tup) = pv_agree_tuple(run_vars, &env) {
                                role_bodies.push_str(&format!(
                                    "{indent}event {}(self_h, peer_h, {tup});\n",
                                    running_events[rr]
                                ));
                                emitted_running_roles.insert(rr.clone());
                            }
                        }
                    }
                    for (_id, cr, _rr, vars, _run_vars) in &agree_obs {
                        if &role.name == cr && !emitted_commit_roles.contains(cr) {
                            if let Some(tup) = pv_agree_tuple(vars, &env) {
                                role_bodies.push_str(&format!(
                                    "{indent}event {}(self_h, peer_h, {tup});\n",
                                    commit_events[cr]
                                ));
                                emitted_commit_roles.insert(cr.clone());
                            }
                        }
                    }
                    role_bodies.push_str(&format!(
                        "{indent}event {}(self_h, peer_h);\n",
                        complete_events[&role.name]
                    ));
                } else {
                    role_bodies.push_str(&format!(
                        "{indent}event {}(self_h, self_h);\n",
                        complete_events[&role.name]
                    ));
                }
                emitted_complete_roles.insert(role.name.clone());
            }
        }
        // ProVerif terminates final action with `0` (not `;`).
        if role_bodies.ends_with(";\n") {
            role_bodies.truncate(role_bodies.len() - 2);
            role_bodies.push_str(".\n\n");
        } else {
            role_bodies.push_str(&format!("{indent}0.\n\n"));
        }
    }

    // Build queries & mandatory reachability sanity checks (Guard P4)
    let mut expected_obligations: Vec<(String, ObligationKind)> = Vec::new();
    let rev_guard_disj = |a: &str, b: &str| -> String {
        let mut parts = Vec::new();
        if has_pk_rev {
            parts.push(format!("event(RevLtk({a}))"));
            parts.push(format!("event(RevLtk({b}))"));
        }
        if has_shk_rev {
            parts.push(format!("event(RevShk({a}, {b}))"));
            parts.push(format!("event(RevShk({b}, {a}))"));
        }
        parts.join(" || ")
    };

    if model.has_diff {
        expected_obligations.push((
            "Observational equivalence".to_string(),
            ObligationKind::Equivalence,
        ));
    } else {
        for role in &model.roles {
            if !emitted_complete_roles.contains(&role.name) {
                continue;
            }
            let comp = &complete_events[&role.name];
            out.push_str(&format!("query x: host, y: host; event({comp}(x, y)).\n"));
            expected_obligations.push((
                format!("event({comp}(x,y))"),
                ObligationKind::ReachabilityQuery,
            ));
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
                    if sanity_events_done.insert(ev.clone()) {
                        out.push_str(&format!(
                            "query a: host, b: host, s: bitstring; event({ev}(a, b, s)).\n"
                        ));
                        expected_obligations.push((
                            format!("event({ev}(a,b,s))"),
                            ObligationKind::ReachabilityQuery,
                        ));
                    }
                    let rg = rev_guard_disj("a", "b");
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
                    if !emitted_commit_roles.contains(commit_role)
                        || !emitted_running_roles.contains(running_role)
                    {
                        return Err(ModelError::UnsupportedConstruct(format!(
                            "failed to emit InjectiveAgreement obligation `{id}` in ProVerif model (commit_emitted={}, running_emitted={})",
                            emitted_commit_roles.contains(commit_role),
                            emitted_running_roles.contains(running_role)
                        )));
                    }
                    let cev = &commit_events[commit_role];
                    let rev = &running_events[running_role];
                    if sanity_events_done.insert(cev.clone()) {
                        out.push_str(&format!(
                            "query a: host, b: host, t: bitstring; event({cev}(a, b, t)).\n"
                        ));
                        expected_obligations.push((
                            format!("event({cev}(a,b,t))"),
                            ObligationKind::ReachabilityQuery,
                        ));
                    }
                    let rg = rev_guard_disj("a", "b");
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
                    return Err(ModelError::UnsupportedConstruct(format!(
                        "DiffEquiv obligation `{id}` cannot be emitted in non-diff ProVerif model"
                    )));
                }
            }
        }
    }
    out.push('\n');
    out.push_str(&role_bodies);

    // Emit main process instantiating honest & dishonest hosts
    out.push_str("process\n");
    if model.has_pke {
        out.push_str("  new skA: skey; new skB: skey;\n");
        out.push_str("  insert pkTable(honestA, pk(skA)); out(c, pk(skA));\n");
        out.push_str("  insert pkTable(honestB, pk(skB)); out(c, pk(skB));\n");
        if malicious {
            out.push_str("  new skI: skey;\n");
            out.push_str("  insert pkTable(dishI, pk(skI)); out(c, pk(skI));\n");
            out.push_str("  event RevLtk(dishI); out(c, skI);\n");
        }
        let mut procs = Vec::new();
        for role in &model.roles {
            procs.push(format!("(!Role_{}(honestA, skA))", role.safe_name));
            procs.push(format!("(!Role_{}(honestB, skB))", role.safe_name));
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
            let (self_h, peer_h) = if role.index == 0 {
                ("honestA", "honestB")
            } else {
                ("honestB", "honestA")
            };
            if role.knows_peer_initially {
                procs.push(format!("(!Role_{}({self_h}, {peer_h}, {kargs}))", role.safe_name));
            } else {
                procs.push(format!("(!Role_{}({self_h}, {kargs}))", role.safe_name));
            }
        }
        out.push_str(&format!("  {}\n", procs.join(" | ")));
    } else {
        let mut procs = Vec::new();
        for role in &model.roles {
            if role.knows_peer_initially {
                let (self_h, peer_h) = if role.index == 0 {
                    ("honestA", "honestB")
                } else {
                    ("honestB", "honestA")
                };
                procs.push(format!("(!Role_{}({self_h}, {peer_h}))", role.safe_name));
            } else {
                procs.push(format!("(!Role_{}(honestB))", role.safe_name));
            }
        }
        out.push_str(&format!("  {}\n", procs.join(" | ")));
    }

    Ok(TranslatedProVerif {
        model_name: model.safe_name.clone(),
        source: out,
        expected_obligations,
        model_digest: model.model_digest(),
        is_equiv: model.has_diff,
        swap_choice,
    })
}

fn collect_step_consts(step: &RoleStep, out: &mut BTreeSet<String>) {
    match step {
        RoleStep::Bind { term, .. } | RoleStep::Output { term } => collect_term_consts(term, out),
        RoleStep::Send { msg, .. } => collect_term_consts(msg, out),
        RoleStep::AssertEq { lhs, rhs } => {
            collect_term_consts(lhs, out);
            collect_term_consts(rhs, out);
        }
        _ => {}
    }
}

fn collect_term_consts(term: &SymTerm, out: &mut BTreeSet<String>) {
    match term {
        SymTerm::Const(c) => {
            out.insert(c.clone());
        }
        SymTerm::Tuple(vs) => vs.iter().for_each(|v| collect_term_consts(v, out)),
        SymTerm::Aenc { msg, pk } => {
            collect_term_consts(msg, out);
            collect_term_consts(pk, out);
        }
        SymTerm::Senc { msg, key } => {
            collect_term_consts(msg, out);
            collect_term_consts(key, out);
        }
        SymTerm::Hash(x) => collect_term_consts(x, out),
        SymTerm::Hmac { key, msg } => {
            collect_term_consts(key, out);
            collect_term_consts(msg, out);
        }
        SymTerm::Diff { left, right } => {
            collect_term_consts(left, out);
            collect_term_consts(right, out);
        }
        _ => {}
    }
}

fn render_pv_term(
    term: &SymTerm,
    role: &ProtocolRole,
    env: &BTreeMap<String, String>,
    typed_dh: &BTreeSet<String>,
    msg_tag: Option<&str>,
    swap_choice: bool,
) -> String {
    match term {
        SymTerm::Var(v) => pv_lookup_var(v, env).unwrap_or_else(|| v.clone()),
        SymTerm::Const(c) | SymTerm::PublicMsg(c) => c.clone(),
        SymTerm::SymKey(k) => k.clone(),
        SymTerm::Gen => "g".to_string(),
        SymTerm::PartyId(pid) => {
            if pid == &role.name {
                "self_h".to_string()
            } else {
                "peer_h".to_string()
            }
        }
        SymTerm::PubKey { role: owner } => {
            if owner == &role.name {
                "pk(sk_self)".to_string()
            } else {
                "pk_peer".to_string()
            }
        }
        SymTerm::SecKey { .. } => "sk_self".to_string(),
        SymTerm::Tuple(items) => {
            let parts: Vec<String> = items
                .iter()
                .map(|i| render_pv_term(i, role, env, typed_dh, None, swap_choice))
                .collect();
            format!("({})", parts.join(", "))
        }
        SymTerm::Aenc { msg, pk } => {
            let m = match (msg_tag, msg.as_ref()) {
                (Some(tag), SymTerm::Tuple(items)) => {
                    let mut parts = vec![tag.to_string()];
                    parts.extend(
                        items
                            .iter()
                            .map(|i| render_pv_term(i, role, env, typed_dh, None, swap_choice)),
                    );
                    format!("({})", parts.join(", "))
                }
                (Some(tag), other) => format!(
                    "({tag}, {})",
                    render_pv_term(other, role, env, typed_dh, None, swap_choice)
                ),
                (None, other) => render_pv_term(other, role, env, typed_dh, None, swap_choice),
            };
            let k = render_pv_term(pk, role, env, typed_dh, None, swap_choice);
            format!("aenc({m}, {k})")
        }
        SymTerm::Adec { ct, sk } => format!(
            "adec({}, {})",
            render_pv_term(ct, role, env, typed_dh, None, swap_choice),
            render_pv_term(sk, role, env, typed_dh, None, swap_choice)
        ),
        SymTerm::Senc { msg, key } => format!(
            "senc({}, {})",
            render_pv_term(msg, role, env, typed_dh, None, swap_choice),
            render_pv_term(key, role, env, typed_dh, None, swap_choice)
        ),
        SymTerm::Sdec { ct, key } => format!(
            "sdec({}, {})",
            render_pv_term(ct, role, env, typed_dh, None, swap_choice),
            render_pv_term(key, role, env, typed_dh, None, swap_choice)
        ),
        SymTerm::Hash(x) => {
            let inner = if matches!(x.as_ref(), SymTerm::DhExp { .. })
                || matches!(x.as_ref(), SymTerm::Var(v) if typed_dh.contains(v))
            {
                format!(
                    "g2b({})",
                    render_pv_term(x, role, env, typed_dh, None, swap_choice)
                )
            } else {
                render_pv_term(x, role, env, typed_dh, None, swap_choice)
            };
            format!("hash({inner})")
        }
        SymTerm::Hmac { key, msg } => format!(
            "hmac({}, {})",
            render_pv_term(key, role, env, typed_dh, None, swap_choice),
            render_pv_term(msg, role, env, typed_dh, None, swap_choice)
        ),
        SymTerm::Sign { msg, sk } => format!(
            "sign({}, {})",
            render_pv_term(msg, role, env, typed_dh, None, swap_choice),
            render_pv_term(sk, role, env, typed_dh, None, swap_choice)
        ),
        SymTerm::DhExp { base, exp } => format!(
            "exp({}, {})",
            render_pv_term(base, role, env, typed_dh, None, swap_choice),
            render_pv_term(exp, role, env, typed_dh, None, swap_choice)
        ),
        SymTerm::Xor { lhs, rhs } => format!(
            "xor_unsupported({}, {})",
            render_pv_term(lhs, role, env, typed_dh, None, swap_choice),
            render_pv_term(rhs, role, env, typed_dh, None, swap_choice)
        ),
        SymTerm::Diff { left, right } => {
            let (a, b) = if swap_choice {
                (right, left)
            } else {
                (left, right)
            };
            format!(
                "choice[{}, {}]",
                render_pv_term(a, role, env, typed_dh, None, swap_choice),
                render_pv_term(b, role, env, typed_dh, None, swap_choice)
            )
        }
        SymTerm::Eq { lhs, rhs } => format!(
            "({} = {})",
            render_pv_term(lhs, role, env, typed_dh, None, swap_choice),
            render_pv_term(rhs, role, env, typed_dh, None, swap_choice)
        ),
        SymTerm::FuncApp { name, args } => {
            let parts: Vec<String> = args
                .iter()
                .map(|a| render_pv_term(a, role, env, typed_dh, None, swap_choice))
                .collect();
            format!("{name}({})", parts.join(", "))
        }
    }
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

    let bin_path = if let Some(ov) = &opts.binary_override {
        if !ov.exists() {
            return Err(ProVerifExecError::Unavailable {
                binary: ov.display().to_string(),
                install_hint: "Install ProVerif 2.05 via opam (`opam install proverif.2.05`) or place binary in PATH / ~/.local/bin.".to_string(),
            });
        }
        ov.clone()
    } else {
        let reg = EngineRegistry::new();
        let avail = match &opts.search_dirs {
            Some(dirs) => reg.probe_tool_in_dirs("proverif", dirs),
            None => reg.probe_tool("proverif"),
        };
        match avail {
            EngineAvailability::Available { path, .. } => path,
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

    Ok(parse_proverif_status(
        &stdout,
        &stderr,
        exit_code,
        timed_out,
        expected_obligations,
        opts.allow_axioms,
    ))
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
}

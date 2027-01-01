//! Independent deterministic symbolic Dolev–Yao attack-trace replay verifier.
//!
//! Per `plan/engines.md` §2.2, every candidate `BURNT` witness returned by
//! Tamarin, ProVerif, SMT, or native cryptanalysis MUST be independently
//! replayed before ProofOven reports `EngineVerdictKind::Burnt`.
//!
//! Executes a concrete, bounded Dolev–Yao trace simulator directly over
//! `model.roles` with role/session-tagged fresh values (zero cross-role
//! variable-name collisions), honest-peer accounting with dishonest insider `I`
//! key reveal ONLY, and full intruder deduction closure.
//!
//! Never sets `reexecuted_verified = true` unless the witness matches an exact
//! obligation with non-empty trace lines and matching witness kind, AND the
//! independent simulation confirms the violation.

use crate::ir_model::{
    sanitize_ident, ProtocolRole, RecvExpect, RecvPatternItem, RoleStep, SecurityObligation,
    SymTerm, SymbolicProtocolModel, ThreatModel,
};
use crate::status::{ParsedAttackWitness, WitnessKind};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

const DISHONEST_I: &str = "DishonestI";
const MAX_DFS_NODES: usize = 4096;
const MAX_KNOW_SIZE: usize = 512;
const MAX_DERIVE_DEPTH: usize = 5;

/// Result of independently replaying a single candidate attack witness.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReplayVerification {
    pub engine: String,
    pub property: String,
    pub reexecuted_verified: bool,
    pub replay_steps: Vec<String>,
    pub derived_term: Option<String>,
    pub failure_reason: Option<String>,
}

/// Independent canonical symbolic Dolev–Yao term used during replay.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum DTerm {
    Const(String),
    /// Fresh nonce/key uniquely scoped to `(role, session, var)` so identically
    /// named secrets in different roles or sessions NEVER collide.
    Fresh {
        role: String,
        session: usize,
        var: String,
    },
    Agent(String),
    Pk(Box<DTerm>),
    Sk(String),
    Shk {
        key_name: String,
        a: String,
        b: String,
    },
    Tuple(Vec<DTerm>),
    Aenc {
        msg: Box<DTerm>,
        pk: Box<DTerm>,
    },
    Senc {
        msg: Box<DTerm>,
        key: Box<DTerm>,
    },
    Hash(Box<DTerm>),
    Hmac {
        key: Box<DTerm>,
        msg: Box<DTerm>,
    },
    Sign {
        msg: Box<DTerm>,
        sk: Box<DTerm>,
    },
    /// DH group element `g^(prod exps)` with canonical sorted exponent multiset
    /// (captures abelian commutativity `(g^a)^b == (g^b)^a`).
    Dh {
        exps: Vec<DTerm>,
    },
    /// AC XOR canonical term list (pairs cancel out: `x XOR x = 0`).
    Xor(Vec<DTerm>),
    FuncApp {
        name: String,
        args: Vec<DTerm>,
    },
}

impl DTerm {
    fn render(&self) -> String {
        match self {
            Self::Const(c) => c.clone(),
            Self::Fresh { role, session, var } => format!("~{var}[{role}#{session}]"),
            Self::Agent(a) => a.clone(),
            Self::Pk(sk) => format!("pk({})", sk.render()),
            Self::Sk(s) => format!("sk_{s}"),
            Self::Shk { key_name, a, b } => format!("shk_{key_name}({a},{b})"),
            Self::Tuple(xs) => format!(
                "({})",
                xs.iter().map(Self::render).collect::<Vec<_>>().join(", ")
            ),
            Self::Aenc { msg, pk } => format!("aenc({}, {})", msg.render(), pk.render()),
            Self::Senc { msg, key } => format!("senc({}, {})", msg.render(), key.render()),
            Self::Hash(x) => format!("H({})", x.render()),
            Self::Hmac { key, msg } => format!("HMAC({}, {})", key.render(), msg.render()),
            Self::Sign { msg, sk } => format!("Sign({}, {})", msg.render(), sk.render()),
            Self::Dh { exps } => {
                if exps.is_empty() {
                    "g".to_string()
                } else {
                    format!(
                        "g^({})",
                        exps.iter().map(Self::render).collect::<Vec<_>>().join("*")
                    )
                }
            }
            Self::Xor(xs) => {
                if xs.is_empty() {
                    "0".to_string()
                } else {
                    xs.iter().map(Self::render).collect::<Vec<_>>().join(" XOR ")
                }
            }
            Self::FuncApp { name, args } => format!(
                "{name}({})",
                args.iter().map(Self::render).collect::<Vec<_>>().join(", ")
            ),
        }
    }

    fn dh_exp(base: DTerm, exp: DTerm) -> DTerm {
        match base {
            Self::Dh { mut exps } => {
                exps.push(exp);
                exps.sort();
                Self::Dh { exps }
            }
            other => {
                let mut exps = vec![other, exp];
                exps.sort();
                Self::Dh { exps }
            }
        }
    }

    fn xor_canonical(a: DTerm, b: DTerm) -> DTerm {
        let mut counts: BTreeMap<DTerm, usize> = BTreeMap::new();
        let mut push_one = |t: DTerm| match t {
            Self::Xor(items) => {
                for it in items {
                    *counts.entry(it).or_insert(0) += 1;
                }
            }
            other => {
                *counts.entry(other).or_insert(0) += 1;
            }
        };
        push_one(a);
        push_one(b);
        let mut remaining: Vec<DTerm> = counts
            .into_iter()
            .filter_map(|(k, c)| if c % 2 == 1 { Some(k) } else { None })
            .collect();
        remaining.sort();
        if remaining.len() == 1 {
            remaining.remove(0)
        } else {
            Self::Xor(remaining)
        }
    }
}

/// Check whether `sub` is a sub-multiset of `sup` and return the remaining items.
fn multiset_diff(sup: &[DTerm], sub: &[DTerm]) -> Option<Vec<DTerm>> {
    let mut rem: Vec<DTerm> = sup.to_vec();
    for item in sub {
        if let Some(pos) = rem.iter().position(|x| x == item) {
            rem.remove(pos);
        } else {
            return None;
        }
    }
    Some(rem)
}

/// Decide whether the Dolev–Yao intruder can construct `target` from saturated knowledge `know`.
fn can_derive(know: &BTreeSet<DTerm>, target: &DTerm, depth: usize) -> bool {
    // Kimi:RT-6-15: check direct membership and public base atoms BEFORE the depth cutoff
    // so leaves at `depth == 0` are never falsely rejected as underivable.
    if know.contains(target) || matches!(target, DTerm::Const(_) | DTerm::Agent(_)) {
        return true;
    }
    if depth == 0 {
        return false;
    }
    match target {
        DTerm::Const(_) | DTerm::Agent(_) => true,
        DTerm::Fresh { .. } | DTerm::Sk(_) | DTerm::Shk { .. } => false,
        DTerm::Pk(sk) => can_derive(know, sk, depth - 1),
        DTerm::Tuple(items) => items.iter().all(|it| can_derive(know, it, depth - 1)),
        DTerm::Aenc { msg, pk } => {
            can_derive(know, msg, depth - 1) && can_derive(know, pk, depth - 1)
        }
        DTerm::Senc { msg, key } => {
            can_derive(know, msg, depth - 1) && can_derive(know, key, depth - 1)
        }
        DTerm::Hash(inner) => can_derive(know, inner, depth - 1),
        DTerm::Hmac { key, msg } => {
            can_derive(know, key, depth - 1) && can_derive(know, msg, depth - 1)
        }
        DTerm::Sign { msg, sk } => {
            can_derive(know, msg, depth - 1) && can_derive(know, sk, depth - 1)
        }
        DTerm::Dh { exps } => {
            if exps.is_empty() {
                return true;
            }
            if exps.iter().all(|e| can_derive(know, e, depth - 1)) {
                return true;
            }
            for known in know {
                if let DTerm::Dh { exps: base } = known {
                    if !base.is_empty() {
                        if let Some(rem) = multiset_diff(exps, base) {
                            if rem.iter().all(|e| can_derive(know, e, depth - 1)) {
                                return true;
                            }
                        }
                    }
                }
            }
            false
        }
        DTerm::Xor(items) => {
            items.is_empty() || items.iter().all(|it| can_derive(know, it, depth - 1))
        }
        DTerm::FuncApp { args, .. } => args.iter().all(|a| can_derive(know, a, depth - 1)),
    }
}

/// Saturate Dolev–Yao intruder analysis closure:
/// `Unpair`, `Adec`, `Sdec` (using full `can_derive` for derived keys such as DH/HMAC),
/// `Sign` message extraction (when `pk(sk)` is known), and AC `Xor` cancellation.
///
/// Kimi:RT-6-9: decomposes all tuples/pairs/ciphertexts/signatures first and tracks the
/// `MAX_KNOW_SIZE` cap against non-`Const` protocol terms so filler `Const` atoms can
/// never crowd out cleartext nonces, keys, or compound terms.
/// Kimi:RT-6-8: cancels known/derivable constituent terms out of `DTerm::Xor` in addition
/// to pairwise XOR cancellation.
fn saturate_intruder(initial: &BTreeSet<DTerm>) -> BTreeSet<DTerm> {
    let mut know = initial.clone();
    for _round in 0..10 {
        let before = know.len();
        let snapshot: Vec<DTerm> = know.iter().cloned().collect();
        let mut priority_add: Vec<DTerm> = Vec::new();
        let mut const_add: Vec<DTerm> = Vec::new();
        let mut push_derived = |t: DTerm| {
            if matches!(t, DTerm::Const(_)) {
                const_add.push(t);
            } else {
                priority_add.push(t);
            }
        };

        // 1. Decompose all tuples/pairs/ciphertexts/signatures first.
        for term in &snapshot {
            match term {
                DTerm::Tuple(items) => {
                    for it in items {
                        push_derived(it.clone());
                    }
                }
                DTerm::Aenc { msg, pk } => {
                    if let DTerm::Pk(sk_box) = pk.as_ref() {
                        if can_derive(&know, sk_box, MAX_DERIVE_DEPTH) {
                            push_derived(msg.as_ref().clone());
                        }
                    }
                }
                DTerm::Senc { msg, key } => {
                    if can_derive(&know, key, MAX_DERIVE_DEPTH) {
                        push_derived(msg.as_ref().clone());
                    }
                }
                DTerm::Sign { msg, sk } => {
                    let pk = DTerm::Pk(sk.clone());
                    if can_derive(&know, &pk, 2) {
                        push_derived(msg.as_ref().clone());
                    }
                }
                _ => {}
            }
        }

        // 2. Single-term XOR cancellation against all known/derivable non-XOR and XOR items
        //    (e.g. `Xor(a, b)` + `b` => `a`, `Xor(a, b, c)` + `b` + `c` => `a`).
        let xors: Vec<DTerm> = snapshot
            .iter()
            .filter(|t| matches!(t, DTerm::Xor(_)))
            .cloned()
            .collect();
        for xor_term in &xors {
            if let DTerm::Xor(items) = xor_term {
                let mut rem = Vec::new();
                let mut removed_any = false;
                for it in items {
                    if can_derive(&know, it, MAX_DERIVE_DEPTH) {
                        removed_any = true;
                    } else {
                        rem.push(it.clone());
                    }
                }
                if removed_any {
                    let reduced = if rem.len() == 1 {
                        rem.remove(0)
                    } else {
                        DTerm::Xor(rem)
                    };
                    push_derived(reduced);
                }
            }
        }

        // 3. Pairwise XOR cancellation (bounded to avoid combinatorial blowup).
        for i in 0..xors.len().min(24) {
            for j in (i + 1)..xors.len().min(24) {
                let c = DTerm::xor_canonical(xors[i].clone(), xors[j].clone());
                push_derived(c);
            }
        }

        // Insert non-Const protocol terms first, bounding only non-Const count by MAX_KNOW_SIZE
        // so filler Const atoms can never starve derived protocol secrets/keys/terms.
        let mut non_const_len = know
            .iter()
            .filter(|t| !matches!(t, DTerm::Const(_)))
            .count();
        for t in priority_add {
            if non_const_len >= MAX_KNOW_SIZE {
                break;
            }
            if know.insert(t) {
                non_const_len += 1;
            }
        }
        for t in const_add {
            if know.len() >= MAX_KNOW_SIZE {
                break;
            }
            know.insert(t);
        }
        if know.len() == before {
            break;
        }
    }
    know
}

/// Independently verify a candidate symbolic attack witness against `model`.
pub fn replay_symbolic_attack(
    model: &SymbolicProtocolModel,
    witness: &ParsedAttackWitness,
) -> ReplayVerification {
    let fail = |steps: Vec<String>, reason: String| ReplayVerification {
        engine: witness.engine.clone(),
        property: witness.property.clone(),
        reexecuted_verified: false,
        replay_steps: steps,
        derived_term: None,
        failure_reason: Some(reason),
    };

    // Guard 1: Reject empty/missing trace lines (RT-W5-05).
    if witness.trace_lines.is_empty() {
        return fail(
            Vec::new(),
            "rejected witness with empty trace_lines".to_string(),
        );
    }

    // Guard 2: Exact obligation ID match (never substring `.contains()`).
    let Some(ob) = find_obligation(model, witness) else {
        return fail(
            Vec::new(),
            format!(
                "forged or unknown property `{}` does not match any obligation in `{}`",
                witness.property, model.name
            ),
        );
    };

    // Guard 3: Witness kind must match obligation class (RT-W5-05).
    if !witness_kind_matches(ob, &witness.kind) {
        return fail(
            Vec::new(),
            format!(
                "witness kind `{:?}` does not match obligation `{}`",
                witness.kind,
                ob.id()
            ),
        );
    }

    match ob {
        SecurityObligation::KeystreamUnique {
            role,
            key_var,
            nonce_var,
            ..
        } => replay_keystream_unique(model, witness, role, key_var, nonce_var),
        SecurityObligation::Secrecy {
            role, var, ..
        } => replay_secrecy_violation(model, witness, role, var),
        SecurityObligation::InjectiveAgreement {
            commit_role,
            running_role,
            agree_vars,
            running_agree_vars,
            ..
        } => {
            let run_vars = if running_agree_vars.is_empty() {
                agree_vars.as_slice()
            } else {
                running_agree_vars.as_slice()
            };
            replay_agreement_violation(model, witness, commit_role, running_role, agree_vars, run_vars)
        }
        SecurityObligation::DiffEquiv { .. } => replay_diff_divergence(model, witness),
    }
}

fn witness_kind_matches(ob: &SecurityObligation, kind: &WitnessKind) -> bool {
    match ob {
        SecurityObligation::Secrecy { .. } => matches!(kind, WitnessKind::Secrecy { .. }),
        SecurityObligation::InjectiveAgreement { .. } => {
            matches!(kind, WitnessKind::Agreement { .. })
        }
        SecurityObligation::KeystreamUnique { .. } => {
            matches!(kind, WitnessKind::KeystreamReuse { .. })
        }
        SecurityObligation::DiffEquiv { .. } => {
            matches!(kind, WitnessKind::EquivalenceDivergence)
        }
    }
}

/// Exact obligation matcher (zero substring `.contains()` on obligation IDs).
fn find_obligation<'a>(
    model: &'a SymbolicProtocolModel,
    witness: &ParsedAttackWitness,
) -> Option<&'a SecurityObligation> {
    // 1. Exact ID match (Tamarin lemma names & direct obligation IDs).
    if let Some(ob) = model.obligations.iter().find(|o| o.id() == witness.property) {
        return Some(ob);
    }

    // 2. Exact ProVerif query-form matches.
    if witness.property == "Observational equivalence" {
        return model
            .obligations
            .iter()
            .find(|o| matches!(o, SecurityObligation::DiffEquiv { .. }));
    }

    if let Some(sec_ev) = extract_pv_secrecy_event(&witness.property) {
        for ob in &model.obligations {
            if let SecurityObligation::Secrecy { id, .. } = ob {
                if let Ok(safe) = sanitize_ident(id) {
                    if sec_ev == format!("Secret_{safe}") {
                        return Some(ob);
                    }
                }
            }
        }
        return None;
    }

    if let Some((commit_ev, run_ev)) = extract_pv_agreement_events(&witness.property) {
        for ob in &model.obligations {
            if let SecurityObligation::InjectiveAgreement {
                commit_role,
                running_role,
                ..
            } = ob
            {
                if let (Ok(sc), Ok(sr)) = (sanitize_ident(commit_role), sanitize_ident(running_role))
                {
                    if commit_ev == format!("Commit_{sc}") && run_ev == format!("Running_{sr}") {
                        return Some(ob);
                    }
                }
            }
        }
        return None;
    }

    None
}

fn extract_pv_secrecy_event(prop: &str) -> Option<&str> {
    let s = prop.trim();
    let s = s.strip_prefix("not ").unwrap_or(s).trim();
    let rest = s.strip_prefix("event(")?;
    let end = rest.find(|c: char| c == '(' || c == ')')?;
    let ev_name = &rest[..end];
    if ev_name.is_empty() {
        return None;
    }
    let after_ev = &rest[end..];
    if after_ev.contains("&& attacker(") {
        Some(ev_name)
    } else {
        None
    }
}

fn extract_pv_agreement_events(prop: &str) -> Option<(&str, &str)> {
    let (lhs, rhs) = prop.trim().split_once("==>")?;
    let l_rest = lhs.trim().strip_prefix("inj-event(")?;
    let l_end = l_rest.find(|c: char| c == '(' || c == ')')?;
    let commit_ev = &l_rest[..l_end];

    let r_rest = rhs.trim().strip_prefix("inj-event(")?;
    let r_end = r_rest.find(|c: char| c == '(' || c == ')')?;
    let run_ev = &r_rest[..r_end];

    if commit_ev.is_empty() || run_ev.is_empty() {
        None
    } else {
        Some((commit_ev, run_ev))
    }
}

#[derive(Debug, Clone)]
struct SessionState {
    id: usize,
    role_idx: usize,
    self_agent: String,
    peer_agent: Option<String>,
    pc: usize,
    env: BTreeMap<String, DTerm>,
    recv_unpacked_vars: BTreeSet<String>,
    emitted_running: bool,
    emitted_commit: bool,
    honest_session: bool,
    /// Kimi:RT-3-2: permanently tainted once this session is initialized with or binds a
    /// dishonest peer (e.g. `DishonestI`) or runs as `DishonestI`.
    interacted_with_dishonest: bool,
}

#[derive(Debug, Clone)]
struct EmittedEvent {
    is_commit: bool,
    role_name: String,
    self_agent: String,
    peer_agent: String,
    interacted_with_dishonest: bool,
    tuple: DTerm,
}

#[derive(Debug, Clone)]
struct KsRecord {
    role_name: String,
    session: usize,
    key: DTerm,
    nonce: DTerm,
    label: String,
    plaintext: Option<String>,
}

#[derive(Debug, Clone)]
struct SimState {
    sessions: Vec<SessionState>,
    know: BTreeSet<DTerm>,
    events: Vec<EmittedEvent>,
    ks_events: Vec<KsRecord>,
    trace: Vec<String>,
}

#[derive(Debug, Clone)]
enum ReplayGoal<'a> {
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

enum EvalOutcome {
    Ok(DTerm),
    Fail,
}

fn honest_agents(model: &SymbolicProtocolModel) -> Vec<String> {
    let mut out: Vec<String> = model.roles.iter().map(|r| r.name.clone()).collect();
    if out.len() == 1 {
        out.push("Peer".to_string());
    }
    out
}

fn initial_knowledge(model: &SymbolicProtocolModel) -> BTreeSet<DTerm> {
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

fn canonical_shk(model: &SymbolicProtocolModel, key_name: &str, p1: &str, p2: &str) -> DTerm {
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

fn lookup_env_var<'a>(env: &'a BTreeMap<String, DTerm>, var: &str) -> Option<&'a DTerm> {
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

fn resolve_tuple(vars: &[String], env: &BTreeMap<String, DTerm>) -> Option<DTerm> {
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

/// Evaluate a `SymTerm` inside a concrete role session.
/// Returns `EvalOutcome::Fail` on failed decryption (`adec`/`sdec`) or failed
/// signature verification (`verify`/`checksign`).
fn eval_term(
    term: &SymTerm,
    role: &ProtocolRole,
    sess: &SessionState,
    model: &SymbolicProtocolModel,
    diff_left: Option<bool>,
) -> EvalOutcome {
    match term {
        SymTerm::Var(v) => match lookup_env_var(&sess.env, v) {
            Some(val) => EvalOutcome::Ok(val.clone()),
            None => EvalOutcome::Ok(DTerm::Const(v.clone())),
        },
        SymTerm::Const(c) | SymTerm::PublicMsg(c) => EvalOutcome::Ok(DTerm::Const(c.clone())),
        SymTerm::SymKey(k) => {
            if let Some(val) = sess.env.get(k) {
                return EvalOutcome::Ok(val.clone());
            }
            if model.shared_keys.contains(k) {
                let Some(peer) = sess.peer_agent.as_deref() else {
                    return EvalOutcome::Fail;
                };
                return EvalOutcome::Ok(canonical_shk(model, k, &sess.self_agent, peer));
            }
            EvalOutcome::Ok(DTerm::Const(k.clone()))
        }
        SymTerm::PartyId(pid) => {
            if pid == &role.name {
                EvalOutcome::Ok(DTerm::Agent(sess.self_agent.clone()))
            } else if role.peer_role.as_deref() == Some(pid.as_str()) {
                match &sess.peer_agent {
                    Some(p) => EvalOutcome::Ok(DTerm::Agent(p.clone())),
                    None => EvalOutcome::Fail,
                }
            } else {
                EvalOutcome::Ok(DTerm::Agent(pid.clone()))
            }
        }
        SymTerm::PubKey { role: owner } => {
            if owner == &role.name {
                EvalOutcome::Ok(DTerm::Pk(Box::new(DTerm::Sk(sess.self_agent.clone()))))
            } else if role.peer_role.as_deref() == Some(owner.as_str()) {
                match &sess.peer_agent {
                    Some(p) => EvalOutcome::Ok(DTerm::Pk(Box::new(DTerm::Sk(p.clone())))),
                    None => EvalOutcome::Fail,
                }
            } else {
                EvalOutcome::Ok(DTerm::Pk(Box::new(DTerm::Sk(owner.clone()))))
            }
        }
        SymTerm::SecKey { role: owner } => {
            if owner == &role.name {
                EvalOutcome::Ok(DTerm::Sk(sess.self_agent.clone()))
            } else {
                EvalOutcome::Ok(DTerm::Sk(owner.clone()))
            }
        }
        SymTerm::Gen => EvalOutcome::Ok(DTerm::Dh { exps: Vec::new() }),
        SymTerm::Tuple(xs) => {
            let mut items = Vec::with_capacity(xs.len());
            for x in xs {
                match eval_term(x, role, sess, model, diff_left) {
                    EvalOutcome::Ok(v) => items.push(v),
                    EvalOutcome::Fail => return EvalOutcome::Fail,
                }
            }
            EvalOutcome::Ok(DTerm::Tuple(items))
        }
        SymTerm::Aenc { msg, pk } => {
            let EvalOutcome::Ok(m) = eval_term(msg, role, sess, model, diff_left) else {
                return EvalOutcome::Fail;
            };
            let EvalOutcome::Ok(k) = eval_term(pk, role, sess, model, diff_left) else {
                return EvalOutcome::Fail;
            };
            EvalOutcome::Ok(DTerm::Aenc {
                msg: Box::new(m),
                pk: Box::new(k),
            })
        }
        SymTerm::Adec { ct, sk } => {
            let EvalOutcome::Ok(c) = eval_term(ct, role, sess, model, diff_left) else {
                return EvalOutcome::Fail;
            };
            let EvalOutcome::Ok(k) = eval_term(sk, role, sess, model, diff_left) else {
                return EvalOutcome::Fail;
            };
            match c {
                DTerm::Aenc { msg, pk } => {
                    if *pk == DTerm::Pk(Box::new(k)) {
                        EvalOutcome::Ok(*msg)
                    } else {
                        EvalOutcome::Fail
                    }
                }
                _ => EvalOutcome::Fail,
            }
        }
        SymTerm::Senc { msg, key } => {
            let EvalOutcome::Ok(m) = eval_term(msg, role, sess, model, diff_left) else {
                return EvalOutcome::Fail;
            };
            let EvalOutcome::Ok(k) = eval_term(key, role, sess, model, diff_left) else {
                return EvalOutcome::Fail;
            };
            EvalOutcome::Ok(DTerm::Senc {
                msg: Box::new(m),
                key: Box::new(k),
            })
        }
        SymTerm::Sdec { ct, key } => {
            let EvalOutcome::Ok(c) = eval_term(ct, role, sess, model, diff_left) else {
                return EvalOutcome::Fail;
            };
            let EvalOutcome::Ok(k) = eval_term(key, role, sess, model, diff_left) else {
                return EvalOutcome::Fail;
            };
            match c {
                DTerm::Senc { msg, key: enc_k } if *enc_k == k => EvalOutcome::Ok(*msg),
                _ => EvalOutcome::Fail,
            }
        }
        SymTerm::Hash(x) => {
            let EvalOutcome::Ok(v) = eval_term(x, role, sess, model, diff_left) else {
                return EvalOutcome::Fail;
            };
            EvalOutcome::Ok(DTerm::Hash(Box::new(v)))
        }
        SymTerm::Hmac { key, msg } => {
            let EvalOutcome::Ok(k) = eval_term(key, role, sess, model, diff_left) else {
                return EvalOutcome::Fail;
            };
            let EvalOutcome::Ok(m) = eval_term(msg, role, sess, model, diff_left) else {
                return EvalOutcome::Fail;
            };
            EvalOutcome::Ok(DTerm::Hmac {
                key: Box::new(k),
                msg: Box::new(m),
            })
        }
        SymTerm::Sign { msg, sk } => {
            let EvalOutcome::Ok(m) = eval_term(msg, role, sess, model, diff_left) else {
                return EvalOutcome::Fail;
            };
            let EvalOutcome::Ok(k) = eval_term(sk, role, sess, model, diff_left) else {
                return EvalOutcome::Fail;
            };
            EvalOutcome::Ok(DTerm::Sign {
                msg: Box::new(m),
                sk: Box::new(k),
            })
        }
        SymTerm::DhExp { base, exp } => {
            let EvalOutcome::Ok(b) = eval_term(base, role, sess, model, diff_left) else {
                return EvalOutcome::Fail;
            };
            let EvalOutcome::Ok(e) = eval_term(exp, role, sess, model, diff_left) else {
                return EvalOutcome::Fail;
            };
            EvalOutcome::Ok(DTerm::dh_exp(b, e))
        }
        SymTerm::Xor { lhs, rhs } => {
            let EvalOutcome::Ok(l) = eval_term(lhs, role, sess, model, diff_left) else {
                return EvalOutcome::Fail;
            };
            let EvalOutcome::Ok(r) = eval_term(rhs, role, sess, model, diff_left) else {
                return EvalOutcome::Fail;
            };
            EvalOutcome::Ok(DTerm::xor_canonical(l, r))
        }
        SymTerm::Diff { left, right } => match diff_left {
            Some(true) | None => eval_term(left, role, sess, model, diff_left),
            Some(false) => eval_term(right, role, sess, model, diff_left),
        },
        SymTerm::Eq { lhs, rhs } => {
            let EvalOutcome::Ok(l) = eval_term(lhs, role, sess, model, diff_left) else {
                return EvalOutcome::Fail;
            };
            let EvalOutcome::Ok(r) = eval_term(rhs, role, sess, model, diff_left) else {
                return EvalOutcome::Fail;
            };
            if l == r {
                EvalOutcome::Ok(DTerm::Const("c_true".to_string()))
            } else {
                EvalOutcome::Ok(DTerm::Const("c_false".to_string()))
            }
        }
        SymTerm::FuncApp { name, args } => {
            let mut vals = Vec::with_capacity(args.len());
            for a in args {
                match eval_term(a, role, sess, model, diff_left) {
                    EvalOutcome::Ok(v) => vals.push(v),
                    EvalOutcome::Fail => return EvalOutcome::Fail,
                }
            }
            // Signature verification primitives: Verify/checksign
            if (name == "verify" || name == "Verify") && vals.len() == 3 {
                // verify(sig, msg, pk)
                if let (DTerm::Sign { msg, sk }, expected_msg, pk) = (&vals[0], &vals[1], &vals[2]) {
                    if msg.as_ref() == expected_msg && &DTerm::Pk(sk.clone()) == pk {
                        return EvalOutcome::Ok(DTerm::Const("c_true".to_string()));
                    }
                }
                return EvalOutcome::Fail;
            }
            if name == "checksign" && vals.len() == 2 {
                if let (DTerm::Sign { msg, sk }, pk) = (&vals[0], &vals[1]) {
                    if &DTerm::Pk(sk.clone()) == pk {
                        return EvalOutcome::Ok(msg.as_ref().clone());
                    }
                }
                return EvalOutcome::Fail;
            }
            EvalOutcome::Ok(DTerm::FuncApp {
                name: name.clone(),
                args: vals,
            })
        }
    }
}

/// Try matching a concrete `DTerm` against `RecvExpect`, returning updated
/// `(peer_agent, bound_vars)` on match.
fn match_recv_pattern(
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
fn recv_candidates(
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

impl SessionState {
    fn role_idx_matches_name(&self) -> String {
        self.env
            .get("__role_name")
            .and_then(|t| match t {
                DTerm::Const(s) => Some(s.clone()),
                _ => None,
            })
            .unwrap_or_default()
    }
}

fn make_session(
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

enum ScheduleOutcome {
    Found(String, Vec<String>),
    NotFound { budget_exhausted: bool },
}

fn run_schedules(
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

fn honest_peer_for<'a>(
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

fn build_attack_schedules(model: &SymbolicProtocolModel) -> Vec<Vec<SessionState>> {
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

fn replay_keystream_unique(
    model: &SymbolicProtocolModel,
    witness: &ParsedAttackWitness,
    _target_role: &str,
    _key_var: &str,
    _nonce_var: &str,
) -> ReplayVerification {
    let schedules = build_attack_schedules(model);
    match run_schedules(model, schedules, &ReplayGoal::KeystreamUnique) {
        ScheduleOutcome::Found(derived, steps) => ReplayVerification {
            engine: witness.engine.clone(),
            property: witness.property.clone(),
            reexecuted_verified: true,
            replay_steps: steps,
            derived_term: Some(derived),
            failure_reason: None,
        },
        ScheduleOutcome::NotFound { budget_exhausted } => {
            let reason = if budget_exhausted {
                format!(
                    "replay DFS budget exhausted ({MAX_DFS_NODES} nodes/schedule); no (key, nonce) keystream reuse observed during concrete replay"
                )
            } else {
                "no (key, nonce) keystream reuse observed during concrete replay".to_string()
            };
            ReplayVerification {
                engine: witness.engine.clone(),
                property: witness.property.clone(),
                reexecuted_verified: false,
                replay_steps: Vec::new(),
                derived_term: None,
                failure_reason: Some(reason),
            }
        }
    }
}

fn replay_secrecy_violation(
    model: &SymbolicProtocolModel,
    witness: &ParsedAttackWitness,
    target_role: &str,
    target_var: &str,
) -> ReplayVerification {
    let goal = ReplayGoal::Secrecy {
        target_role,
        target_var,
    };
    let schedules = build_attack_schedules(model);
    match run_schedules(model, schedules, &goal) {
        ScheduleOutcome::Found(derived, steps) => ReplayVerification {
            engine: witness.engine.clone(),
            property: witness.property.clone(),
            reexecuted_verified: true,
            replay_steps: steps,
            derived_term: Some(derived),
            failure_reason: None,
        },
        ScheduleOutcome::NotFound { budget_exhausted } => {
            let reason = if budget_exhausted {
                format!(
                    "replay DFS budget exhausted ({MAX_DFS_NODES} nodes/schedule); concrete Dolev-Yao replay could not derive `{target_var}` for honest `{target_role}` in `{}`",
                    model.name
                )
            } else {
                format!(
                    "concrete Dolev-Yao replay could not derive `{target_var}` for honest `{target_role}` in `{}`",
                    model.name
                )
            };
            ReplayVerification {
                engine: witness.engine.clone(),
                property: witness.property.clone(),
                reexecuted_verified: false,
                replay_steps: Vec::new(),
                derived_term: None,
                failure_reason: Some(reason),
            }
        }
    }
}

fn replay_agreement_violation(
    model: &SymbolicProtocolModel,
    witness: &ParsedAttackWitness,
    commit_role: &str,
    running_role: &str,
    commit_vars: &[String],
    run_vars: &[String],
) -> ReplayVerification {
    let goal = ReplayGoal::InjectiveAgreement {
        commit_role,
        running_role,
        commit_vars,
        run_vars,
    };
    let schedules = build_attack_schedules(model);
    match run_schedules(model, schedules, &goal) {
        ScheduleOutcome::Found(derived, steps) => ReplayVerification {
            engine: witness.engine.clone(),
            property: witness.property.clone(),
            reexecuted_verified: true,
            replay_steps: steps,
            derived_term: Some(derived),
            failure_reason: None,
        },
        ScheduleOutcome::NotFound { budget_exhausted } => {
            let reason = if budget_exhausted {
                format!(
                    "replay DFS budget exhausted ({MAX_DFS_NODES} nodes/schedule); concrete Dolev-Yao replay did not find an injective agreement violation ({commit_role} -> {running_role}) in `{}`",
                    model.name
                )
            } else {
                format!(
                    "concrete Dolev-Yao replay did not find an injective agreement violation ({commit_role} -> {running_role}) in `{}`",
                    model.name
                )
            };
            ReplayVerification {
                engine: witness.engine.clone(),
                property: witness.property.clone(),
                reexecuted_verified: false,
                replay_steps: Vec::new(),
                derived_term: None,
                failure_reason: Some(reason),
            }
        }
    }
}

/// Concretely execute Left (`diff(L, R) -> L`) and Right (`diff(L, R) -> R`) projections
/// of `model.roles` and check whether an adversary distinguisher test separates them.
fn replay_diff_divergence(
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

/// Adversary observational distinguisher comparing Left and Right output sequences
/// under Dolev–Yao intruder knowledge `know_l` / `know_r`.
fn distinguish_worlds(
    outs_l: &[DTerm],
    know_l: &BTreeSet<DTerm>,
    outs_r: &[DTerm],
    know_r: &BTreeSet<DTerm>,
) -> Option<String> {
    if outs_l.len() != outs_r.len() {
        return Some(format!(
            "output count differs ({} vs {})",
            outs_l.len(),
            outs_r.len()
        ));
    }

    // 1. Recursive observable frame test on each output term.
    for (idx, (l, r)) in outs_l.iter().zip(outs_r.iter()).enumerate() {
        if let Some(msg) = distinguish_term(l, know_l, r, know_r, MAX_DERIVE_DEPTH) {
            return Some(format!("output[{idx}]: {msg}"));
        }
    }

    // 2. Pairwise equality-pattern test across outputs (static equivalence).
    for i in 0..outs_l.len() {
        for j in (i + 1)..outs_l.len() {
            let eq_l = outs_l[i] == outs_l[j];
            let eq_r = outs_r[i] == outs_r[j];
            if eq_l != eq_r {
                return Some(format!(
                    "equality test out[{i}] == out[{j}] yields {eq_l} on Left vs {eq_r} on Right"
                ));
            }
        }
    }

    // 2b. Flattened tuple-component equality-pattern test across outputs (catches nested and
    //     cross-tuple equalities such as `((H(m0), a), (H(m0), b))` vs `((H(m1), a), (H(m0), b))`).
    let mut flat_l = Vec::new();
    let mut flat_r = Vec::new();
    for o in outs_l {
        flatten_tuple_components(o, &mut flat_l, MAX_DERIVE_DEPTH, 64);
    }
    for o in outs_r {
        flatten_tuple_components(o, &mut flat_r, MAX_DERIVE_DEPTH, 64);
    }
    if flat_l.len() == flat_r.len() {
        for i in 0..flat_l.len() {
            for j in (i + 1)..flat_l.len() {
                let eq_l = flat_l[i] == flat_l[j];
                let eq_r = flat_r[i] == flat_r[j];
                if eq_l != eq_r {
                    return Some(format!(
                        "flattened component equality comp[{i}] == comp[{j}] yields {eq_l} on Left vs {eq_r} on Right"
                    ));
                }
            }
        }
    }

    // 3. Distinguisher checks whether a public/previously known term appears in one world's outputs.
    for (idx, (l, r)) in outs_l.iter().zip(outs_r.iter()).enumerate() {
        let l_is_pub = is_attacker_distinguishable_atom(l);
        let r_is_pub = is_attacker_distinguishable_atom(r);
        if l_is_pub != r_is_pub {
            return Some(format!(
                "output[{idx}] visibility differs ({} vs {})",
                l.render(),
                r.render()
            ));
        }
    }

    None
}

fn flatten_tuple_components<'a>(
    term: &'a DTerm,
    out: &mut Vec<&'a DTerm>,
    depth: usize,
    limit: usize,
) {
    if out.len() >= limit {
        return;
    }
    if depth > 0 {
        if let DTerm::Tuple(xs) = term {
            for x in xs {
                flatten_tuple_components(x, out, depth - 1, limit);
            }
            return;
        }
    }
    out.push(term);
}

fn is_attacker_distinguishable_atom(t: &DTerm) -> bool {
    matches!(t, DTerm::Const(_) | DTerm::Agent(_))
        || matches!(t, DTerm::Sk(s) if s == DISHONEST_I)
}

fn distinguish_term(
    l: &DTerm,
    know_l: &BTreeSet<DTerm>,
    r: &DTerm,
    know_r: &BTreeSet<DTerm>,
    depth: usize,
) -> Option<String> {
    if depth == 0 {
        return None;
    }
    match (l, r) {
        (DTerm::Fresh { .. }, DTerm::Fresh { .. }) => None,
        (DTerm::Const(a), DTerm::Const(b)) => {
            if a != b {
                Some(format!("distinct public constants `{a}` vs `{b}`"))
            } else {
                None
            }
        }
        (DTerm::Agent(a), DTerm::Agent(b)) => {
            if a != b {
                Some(format!("distinct public agents `{a}` vs `{b}`"))
            } else {
                None
            }
        }
        (DTerm::Tuple(xs), DTerm::Tuple(ys)) => {
            if xs.len() != ys.len() {
                return Some(format!("tuple arity differs ({} vs {})", xs.len(), ys.len()));
            }
            // Kimi:RT-6-11: intra-tuple equality-pattern distinguisher
            // (catches `(H(m0), H(m0))` vs `(H(m1), H(m0))`).
            for i in 0..xs.len() {
                for j in (i + 1)..xs.len() {
                    let eq_l = xs[i] == xs[j];
                    let eq_r = ys[i] == ys[j];
                    if eq_l != eq_r {
                        return Some(format!(
                            "intra-tuple equality test tuple[{i}] == tuple[{j}] yields {eq_l} on Left vs {eq_r} on Right"
                        ));
                    }
                }
            }
            for (i, (x, y)) in xs.iter().zip(ys.iter()).enumerate() {
                if let Some(m) = distinguish_term(x, know_l, y, know_r, depth - 1) {
                    return Some(format!("tuple[{i}]: {m}"));
                }
            }
            None
        }
        (DTerm::Aenc { msg: ml, pk: pkl }, DTerm::Aenc { msg: mr, pk: pkr }) => {
            let dec_l = matches!(pkl.as_ref(), DTerm::Pk(sk) if can_derive(know_l, sk, MAX_DERIVE_DEPTH));
            let dec_r = matches!(pkr.as_ref(), DTerm::Pk(sk) if can_derive(know_r, sk, MAX_DERIVE_DEPTH));
            if dec_l != dec_r {
                return Some(format!("asymmetric decryption succeeds on Left={dec_l} vs Right={dec_r}"));
            }
            if dec_l && dec_r {
                return distinguish_term(ml, know_l, mr, know_r, depth - 1);
            }
            None
        }
        (DTerm::Senc { msg: ml, key: kl }, DTerm::Senc { msg: mr, key: kr }) => {
            let dec_l = can_derive(know_l, kl, MAX_DERIVE_DEPTH);
            let dec_r = can_derive(know_r, kr, MAX_DERIVE_DEPTH);
            if dec_l != dec_r {
                return Some(format!("symmetric decryption succeeds on Left={dec_l} vs Right={dec_r}"));
            }
            if dec_l && dec_r {
                return distinguish_term(ml, know_l, mr, know_r, depth - 1);
            }
            None
        }
        (DTerm::Hash(xl), DTerm::Hash(xr)) => {
            let l_known = can_derive(know_l, xl, depth - 1);
            let r_known = can_derive(know_r, xr, depth - 1);
            if l_known != r_known {
                return Some(format!("hash preimage derivable Left={l_known} vs Right={r_known}"));
            }
            if l_known && r_known {
                return distinguish_term(xl, know_l, xr, know_r, depth - 1);
            }
            None
        }
        (DTerm::Sign { msg: ml, sk: skl }, DTerm::Sign { msg: mr, sk: skr }) => {
            if let Some(m) = distinguish_term(ml, know_l, mr, know_r, depth - 1) {
                return Some(format!("signed msg: {m}"));
            }
            let pk_match = DTerm::Pk(skl.clone()) == DTerm::Pk(skr.clone());
            if !pk_match {
                return Some("signatures verify under different public keys".to_string());
            }
            None
        }
        (DTerm::Dh { exps: el }, DTerm::Dh { exps: er }) => {
            if el.len() != er.len() {
                return Some("DH exponent count differs".to_string());
            }
            None
        }
        (DTerm::Xor(_), DTerm::Xor(_)) => {
            if l != r {
                let l_der = can_derive(know_l, l, depth - 1);
                let r_der = can_derive(know_r, r, depth - 1);
                if l_der != r_der {
                    return Some("XOR term derivability differs".to_string());
                }
            }
            None
        }
        _ => {
            let tag = |t: &DTerm| match t {
                DTerm::Const(_) => "Const",
                DTerm::Fresh { .. } => "Fresh",
                DTerm::Agent(_) => "Agent",
                DTerm::Pk(_) => "Pk",
                DTerm::Sk(_) => "Sk",
                DTerm::Shk { .. } => "Shk",
                DTerm::Tuple(_) => "Tuple",
                DTerm::Aenc { .. } => "Aenc",
                DTerm::Senc { .. } => "Senc",
                DTerm::Hash(_) => "Hash",
                DTerm::Hmac { .. } => "Hmac",
                DTerm::Sign { .. } => "Sign",
                DTerm::Dh { .. } => "Dh",
                DTerm::Xor(_) => "Xor",
                DTerm::FuncApp { .. } => "FuncApp",
            };
            if tag(l) != tag(r) {
                Some(format!(
                    "observable term shape differs ({} vs {})",
                    tag(l),
                    tag(r)
                ))
            } else {
                None
            }
        }
    }
}

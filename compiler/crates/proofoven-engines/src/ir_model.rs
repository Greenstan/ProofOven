//! Audited symbolic protocol IR (`SymbolicProtocolModel`) lowered from
//! `(&SourceFile, &TypedIr)`.
//!
//! Includes strict identifier sanitization and string escaping to eliminate
//! Tamarin/ProVerif translator-injection attacks, explicit fragment
//! classification (fail-closed on unsupported constructs), and automatic
//! derivation of secrecy, injective-agreement, keystream-uniqueness, and
//! `diff`-equivalence obligations.

use proofoven_ir::TypedIr;
use proofoven_syntax::{
    BinOp, CallArg, Expr, Pattern, ProtoStmt, SourceFile, Spanned, Stmt, TopDecl, UnaryOp,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Errors produced when lowering or sanitizing an `.oven` protocol model.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ModelError {
    NoProtocolFound,
    ProtocolNotFound(String),
    UnsafeIdentifier { raw: String, reason: String },
    UnsupportedConstruct(String),
}

impl std::fmt::Display for ModelError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NoProtocolFound => write!(f, "no protocol declaration found in .oven source"),
            Self::ProtocolNotFound(n) => write!(f, "protocol `{n}` not found"),
            Self::UnsafeIdentifier { raw, reason } => {
                write!(f, "unsafe identifier `{raw}` rejected: {reason}")
            }
            Self::UnsupportedConstruct(msg) => write!(f, "unsupported construct: {msg}"),
        }
    }
}

impl std::error::Error for ModelError {}

/// Threat model governing adversary power in the symbolic lowering.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ThreatModel {
    MaliciousActive,
    PassiveSemiHonest,
}

/// Supported symbolic fragment classifier (`plan/engines.md` §1–§2).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "fragment", content = "detail", rename_all = "snake_case")]
pub enum SymbolicFragment {
    /// Subterm-convergent theory without DH or AC XOR: run BOTH Tamarin & ProVerif.
    SharedSubterm,
    /// Basic DH (no exponent inverses/multiplication) + subterm primitives:
    /// run Tamarin (full DH) and ProVerif (basic DH equation).
    SharedDH,
    /// Contains AC XOR or bilinear pairings: route to Tamarin primary only
    /// (ProVerif lacks native AC theories — guard P5).
    TamarinOnlyXorOrPairing,
    /// Contains constructs outside the audited symbolic translator fragment.
    Unsupported(String),
}

impl SymbolicFragment {
    pub fn runs_tamarin(&self) -> bool {
        !matches!(self, Self::Unsupported(_))
    }

    pub fn runs_proverif(&self) -> bool {
        matches!(self, Self::SharedSubterm | Self::SharedDH)
    }
}

/// Symbolic Dolev–Yao term representation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SymTerm {
    Var(String),
    Const(String),
    PartyId(String),
    PubKey { role: String },
    SecKey { role: String },
    SymKey(String),
    PublicMsg(String),
    Gen,
    Tuple(Vec<SymTerm>),
    Aenc { msg: Box<SymTerm>, pk: Box<SymTerm> },
    Adec { ct: Box<SymTerm>, sk: Box<SymTerm> },
    Senc { msg: Box<SymTerm>, key: Box<SymTerm> },
    Sdec { ct: Box<SymTerm>, key: Box<SymTerm> },
    Hash(Box<SymTerm>),
    Hmac { key: Box<SymTerm>, msg: Box<SymTerm> },
    Sign { msg: Box<SymTerm>, sk: Box<SymTerm> },
    DhExp { base: Box<SymTerm>, exp: Box<SymTerm> },
    Xor { lhs: Box<SymTerm>, rhs: Box<SymTerm> },
    Diff { left: Box<SymTerm>, right: Box<SymTerm> },
    Eq { lhs: Box<SymTerm>, rhs: Box<SymTerm> },
    FuncApp { name: String, args: Vec<SymTerm> },
}

/// Expected pattern matched on a received message (derived from decryption or tuple shape).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RecvPatternItem {
    /// Must equal a value already known by the receiver (e.g. echoed nonce `na`).
    CheckVar(String),
    /// Must equal the receiver's intended peer variable (e.g. Lowe's `$B` in Msg2).
    CheckPeer,
    /// Binds the receiver's peer variable on first contact (e.g. Bob learning `$A` in Msg1).
    BindPeer,
    /// Binds a fresh receiver-local variable.
    BindVar(String),
}

/// Structured receive expectation attached to a `RoleStep::Recv`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RecvExpect {
    RawVar,
    AencTuple { items: Vec<RecvPatternItem> },
    AencSingle { item: RecvPatternItem },
    PlainTuple { items: Vec<RecvPatternItem> },
}

/// One sequential step inside a lowered protocol role.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum RoleStep {
    FreshNonce {
        var: String,
        is_dh_exp: bool,
    },
    FreshSessionKey {
        var: String,
    },
    Bind {
        var: String,
        term: SymTerm,
    },
    Send {
        to_role: String,
        msg_var: String,
        msg: SymTerm,
    },
    Recv {
        from_role: String,
        msg_var: String,
        expect: RecvExpect,
    },
    AssertEq {
        lhs: SymTerm,
        rhs: SymTerm,
    },
    Verify {
        cond: SymTerm,
    },
    KeystreamUse {
        key: String,
        nonce: String,
        label: String,
        plaintext: Option<String>,
    },
    Output {
        term: SymTerm,
    },
    If {
        cond: SymTerm,
        then_steps: Vec<RoleStep>,
        else_steps: Vec<RoleStep>,
    },
}

/// Lowered protocol role (e.g., `Alice`, `Bob`, `AP`, `Supplicant`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProtocolRole {
    pub name: String,
    pub safe_name: String,
    pub index: usize,
    pub peer_role: Option<String>,
    pub uses_own_sk: bool,
    pub uses_peer_pk: bool,
    pub knows_peer_initially: bool,
    pub steps: Vec<RoleStep>,
}

/// Security obligation automatically derived from the lowered protocol model.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SecurityObligation {
    Secrecy {
        id: String,
        role: String,
        peer: String,
        var: String,
        is_session_key: bool,
    },
    InjectiveAgreement {
        id: String,
        commit_role: String,
        running_role: String,
        agree_vars: Vec<String>,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        running_agree_vars: Vec<String>,
    },
    KeystreamUnique {
        id: String,
        role: String,
        key_var: String,
        nonce_var: String,
    },
    DiffEquiv {
        id: String,
    },
}

impl SecurityObligation {
    pub fn id(&self) -> &str {
        match self {
            Self::Secrecy { id, .. }
            | Self::InjectiveAgreement { id, .. }
            | Self::KeystreamUnique { id, .. }
            | Self::DiffEquiv { id } => id,
        }
    }
}

/// Complete audited symbolic protocol model passed to Tamarin, ProVerif, and replay.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SymbolicProtocolModel {
    pub name: String,
    pub safe_name: String,
    pub threat: ThreatModel,
    pub roles: Vec<ProtocolRole>,
    pub shared_keys: Vec<String>,
    pub session_keys: Vec<String>,
    pub public_msgs: Vec<String>,
    pub obligations: Vec<SecurityObligation>,
    pub fragment: SymbolicFragment,
    pub has_pke: bool,
    pub has_senc: bool,
    pub has_hash: bool,
    pub has_hmac: bool,
    pub has_sign: bool,
    pub has_dh: bool,
    pub has_xor: bool,
    pub has_diff: bool,
    pub has_pairing: bool,
    pub extra_functions: Vec<(String, usize)>,
}

impl SymbolicProtocolModel {
    /// Deterministic BLAKE3 digest of this lowered symbolic model (used in bug
    /// bundles and combined verdict provenance).
    pub fn model_digest(&self) -> String {
        let bytes = serde_json::to_vec(self)
            .expect("SymbolicProtocolModel must serialize deterministically");
        blake3::hash(&bytes).to_hex().to_string()
    }
}

/// Reserved keywords/identifiers across Tamarin and ProVerif that must never
/// appear unprefixed as generated identifiers (prevents translator injection).
const RESERVED_KEYWORDS: &[&str] = &[
    // Tamarin
    "theory",
    "begin",
    "end",
    "builtins",
    "functions",
    "equations",
    "rule",
    "lemma",
    "difflemma",
    "restriction",
    "axiom",
    "predicates",
    "tactic",
    "process",
    "export",
    "let",
    "in",
    "out",
    "new",
    "if",
    "then",
    "else",
    "event",
    "insert",
    "lookup",
    "delete",
    "lock",
    "unlock",
    "all",
    "ex",
    "not",
    "last",
    "diff",
    "fr",
    "ku",
    "kd",
    "k",
    // ProVerif
    "free",
    "fun",
    "reduc",
    "equation",
    "forall",
    "query",
    "noninterf",
    "weaksecret",
    "choice",
    "channel",
    "bitstring",
    "bool",
    "nat",
    "table",
    "get",
    "suchthat",
    "phase",
    "sync",
    "set",
    "param",
    "type",
    "const",
    "true",
    "false",
    "otherwise",
    "attacker",
    "mess",
    "inj",
    "pk",
    "sk",
    "aenc",
    "adec",
    "senc",
    "sdec",
    "h",
    "hash",
    "hmac",
    "sign",
    "checksign",
    "exp",
    "g",
    "pair",
    "fst",
    "snd",
    "xor",
    "zero",
    "one",
];

/// Strictly validate and sanitize an identifier destined for `.spthy` / `.pv`.
///
/// Rejects any non-`[A-Za-z0-9_]` characters (quotes, newlines, comment tokens,
/// parens, semicolons, colons, whitespace) so crafted `.oven` identifiers cannot
/// inject raw Tamarin/ProVerif syntax. Prefixes reserved keywords (`axiom`,
/// `restriction`, `last`, `lemma`, etc.) with `ov_`.
pub fn sanitize_ident(raw: &str) -> Result<String, ModelError> {
    if raw.is_empty() {
        return Err(ModelError::UnsafeIdentifier {
            raw: raw.to_string(),
            reason: "empty identifier".to_string(),
        });
    }
    if !raw
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return Err(ModelError::UnsafeIdentifier {
            raw: raw.to_string(),
            reason: "contains characters outside ASCII [A-Za-z0-9_]".to_string(),
        });
    }
    let mut s = if raw.as_bytes()[0].is_ascii_digit() {
        format!("id_{raw}")
    } else {
        raw.to_string()
    };
    let lower = s.to_ascii_lowercase();
    if RESERVED_KEYWORDS.contains(&lower.as_str()) {
        s = format!("ov_{s}");
    }
    // Never emit identifiers matching internal fact/reserved prefixes
    if s.eq_ignore_ascii_case("last") {
        s = format!("ov_{s}");
    }
    Ok(s)
}

/// Convert an arbitrary string constant into a strictly safe alphanumeric tag
/// (`str_<blake3_8>`), preventing comment/quote/axiom injection from string literals.
pub fn escape_string_tag(raw: &str) -> String {
    if !raw.is_empty()
        && raw.len() <= 16
        && raw
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        && !RESERVED_KEYWORDS.contains(&raw.to_ascii_lowercase().as_str())
    {
        return format!("c_{raw}");
    }
    let h = blake3::hash(raw.as_bytes()).to_hex();
    format!("str_{}", &h[..10])
}

/// Lower the first `protocol` declaration from `(&SourceFile, &TypedIr)`.
pub fn lower_to_symbolic_model(
    source: &SourceFile,
    _ir: &TypedIr,
) -> Result<SymbolicProtocolModel, ModelError> {
    for item in &source.items {
        if let TopDecl::Protocol { .. } = &item.node {
            return lower_protocol_decl(&item.node);
        }
    }
    Err(ModelError::NoProtocolFound)
}

/// Lower a named `protocol` declaration from `(&SourceFile, &TypedIr)`.
pub fn lower_named_protocol(
    source: &SourceFile,
    _ir: &TypedIr,
    name: &str,
) -> Result<SymbolicProtocolModel, ModelError> {
    for item in &source.items {
        if let TopDecl::Protocol { name: pname, .. } = &item.node {
            if pname == name {
                return lower_protocol_decl(&item.node);
            }
        }
    }
    Err(ModelError::ProtocolNotFound(name.to_string()))
}

#[derive(Debug, Clone)]
struct FlatEvent {
    kind: FlatEventKind,
}

#[derive(Debug, Clone)]
enum FlatEventKind {
    PartyStmt { party: String, stmt: Stmt },
    SendArrow { from: String, to: String, msg: Expr },
}

fn flatten_proto_stmts(
    body: &[Spanned<ProtoStmt>],
    out: &mut Vec<FlatEvent>,
    unsupported: &mut Vec<String>,
) {
    let mut current_party: Option<String> = None;
    for ps in body {
        match &ps.node {
            ProtoStmt::ManualRound { body, .. } | ProtoStmt::Phase { body, .. } => {
                flatten_proto_stmts(body, out, unsupported);
            }
            ProtoStmt::LoopRound { var, range, body } => {
                if let Some(iters) = eval_concrete_range(&range.node) {
                    if iters > 8 {
                        unsupported.push(format!("LoopRound `{var}` bound {iters} exceeds limit 8"));
                    } else {
                        for _ in 0..iters {
                            flatten_proto_stmts(body, out, unsupported);
                        }
                    }
                } else {
                    unsupported.push(format!("unbounded LoopRound `{var}`"));
                }
            }
            ProtoStmt::PartyBlock { party, body } => {
                current_party = Some(party.clone());
                for st in body {
                    out.push(FlatEvent {
                        kind: FlatEventKind::PartyStmt {
                            party: party.clone(),
                            stmt: st.node.clone(),
                        },
                    });
                }
            }
            ProtoStmt::SendArrow { from, to, msg } => {
                out.push(FlatEvent {
                    kind: FlatEventKind::SendArrow {
                        from: from.clone(),
                        to: to.clone(),
                        msg: msg.node.clone(),
                    },
                });
            }
            ProtoStmt::OnHandler { trigger, .. } => {
                unsupported.push(format!("OnHandler `{trigger}`"));
            }
            ProtoStmt::State(_) => {
                unsupported.push("mutable protocol `state` block".to_string());
            }
            ProtoStmt::Stmt(st) => {
                if let Some(p) = &current_party {
                    out.push(FlatEvent {
                        kind: FlatEventKind::PartyStmt {
                            party: p.clone(),
                            stmt: st.clone(),
                        },
                    });
                } else {
                    unsupported.push("top-level protocol statement outside party block".to_string());
                }
            }
        }
    }
}

fn eval_concrete_range(expr: &Expr) -> Option<usize> {
    match expr {
        Expr::Range {
            start,
            end,
            inclusive,
        } => {
            if let (Expr::Int(a), Expr::Int(b)) = (&start.node, &end.node) {
                let end_val = if *inclusive { b + 1 } else { *b };
                if end_val >= *a {
                    return usize::try_from(end_val - a).ok();
                }
            }
            None
        }
        _ => None,
    }
}

/// Match `pk_B` / `sk_A` / `pk_Bob` / `sk_Initiator` to a declared party name.
///
/// Only accepts an exact case-insensitive party match, or an unambiguous
/// single-letter initial match (e.g. `pk_B` -> `Bob`, `sk_I` -> `Initiator`).
/// Multi-character prefixes (e.g. `pk_auth` -> `Authenticator`) are rejected.
fn match_key_owner(ident: &str, prefix: &str, parties: &[String]) -> Option<String> {
    let suffix = ident.strip_prefix(prefix)?;
    if suffix.is_empty() {
        return None;
    }
    // Exact match (case-insensitive)
    for p in parties {
        if p.eq_ignore_ascii_case(suffix) {
            return Some(p.clone());
        }
    }
    // Unambiguous single-letter initial match ONLY (e.g. `pk_B` -> `Bob`, `sk_I` -> `Initiator`)
    if suffix.len() == 1 && suffix.as_bytes()[0].is_ascii_alphabetic() {
        let suf_lower = suffix.to_ascii_lowercase();
        let mut matches = Vec::new();
        for p in parties {
            if p.to_ascii_lowercase().starts_with(&suf_lower) {
                matches.push(p.clone());
            }
        }
        if matches.len() == 1 {
            return Some(matches.remove(0));
        }
    }
    None
}

fn lower_protocol_decl(decl: &TopDecl) -> Result<SymbolicProtocolModel, ModelError> {
    let TopDecl::Protocol {
        name,
        parties: decl_parties,
        threat,
        body,
        ..
    } = decl
    else {
        return Err(ModelError::NoProtocolFound);
    };

    let safe_name = sanitize_ident(name)?;
    let threat_model = match threat.as_deref() {
        Some(t) => {
            let tl = t.to_ascii_lowercase();
            if tl.contains("semi-honest") || tl.contains("semihonest") || tl.contains("passive") {
                ThreatModel::PassiveSemiHonest
            } else {
                ThreatModel::MaliciousActive
            }
        }
        None => ThreatModel::MaliciousActive,
    };

    let mut flat = Vec::new();
    let mut unsupported_reasons = Vec::new();
    flatten_proto_stmts(body, &mut flat, &mut unsupported_reasons);

    let mut parties = decl_parties.clone();
    if parties.is_empty() {
        for ev in &flat {
            match &ev.kind {
                FlatEventKind::PartyStmt { party, .. } => {
                    if !parties.contains(party) {
                        parties.push(party.clone());
                    }
                }
                FlatEventKind::SendArrow { from, to, .. } => {
                    if !parties.contains(from) {
                        parties.push(from.clone());
                    }
                    if !parties.contains(to) {
                        parties.push(to.clone());
                    }
                }
            }
        }
    }
    if parties.is_empty() {
        return Err(ModelError::UnsupportedConstruct(
            "protocol declares no parties".to_string(),
        ));
    }

    // Validate all party identifiers upfront.
    let mut safe_party_names = BTreeMap::new();
    for p in &parties {
        safe_party_names.insert(p.clone(), sanitize_ident(p)?);
    }

    // Pass 1: discover variable definitions, key references, and `SendArrow` wire shapes.
    let mut defined_by_party: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut sampled_nonces: BTreeMap<String, Vec<(String, bool)>> = BTreeMap::new();
    let mut used_idents_by_party: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut party_uses_own_sk: BTreeSet<String> = BTreeSet::new();
    let mut party_uses_peer_pk: BTreeSet<String> = BTreeSet::new();
    let mut var_rhs_by_party: BTreeMap<(String, String), Expr> = BTreeMap::new();

    for ev in &flat {
        match &ev.kind {
            FlatEventKind::PartyStmt { party, stmt } => {
                collect_stmt_refs(
                    party,
                    stmt,
                    &parties,
                    &mut defined_by_party,
                    &mut sampled_nonces,
                    &mut used_idents_by_party,
                    &mut party_uses_own_sk,
                    &mut party_uses_peer_pk,
                    &mut var_rhs_by_party,
                    &mut unsupported_reasons,
                );
            }
            FlatEventKind::SendArrow { from, msg, .. } => {
                let mut refs = BTreeSet::new();
                collect_expr_idents(msg, &mut refs);
                used_idents_by_party
                    .entry(from.clone())
                    .or_default()
                    .extend(refs);
            }
        }
    }

    // Identify long-term shared symmetric keys (`k_bs`, `pmk`, `psk`) referenced by >= 2 parties
    // without being defined locally, and per-session keys (`k_ab`) referenced without being sampled.
    let mut all_defined: BTreeSet<String> = BTreeSet::new();
    for defs in defined_by_party.values() {
        all_defined.extend(defs.iter().cloned());
    }
    let mut ref_party_count: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (p, refs) in &used_idents_by_party {
        for r in refs {
            ref_party_count
                .entry(r.clone())
                .or_default()
                .insert(p.clone());
        }
    }

    let mut shared_keys = BTreeSet::new();
    let mut session_keys = BTreeSet::new();
    let mut public_msgs = BTreeSet::new();
    let mut all_defined_plus_parties: BTreeSet<String> = all_defined.clone();
    all_defined_plus_parties.extend(parties.iter().cloned());

    // Pre-pass: detect unbound identifiers
    let mut sent_idents = BTreeSet::new();
    for ev in &flat {
        if let FlatEventKind::SendArrow { msg, .. } = &ev.kind {
            collect_expr_idents(msg, &mut sent_idents);
        }
    }
    for (ident, users) in &ref_party_count {
        if all_defined_plus_parties.contains(ident)
            || matches!(ident.as_str(), "g" | "Z_q" | "Bits")
            || match_key_owner(ident, "pk_", &parties).is_some()
            || match_key_owner(ident, "sk_", &parties).is_some()
            || is_builtin_fn_name(ident)
        {
            continue;
        }
        let lower = ident.to_ascii_lowercase();
        let is_lt_shared = lower == "pmk"
            || lower == "psk"
            || (lower.starts_with("k_") && !sent_idents.contains(ident) && users.len() >= 2);
        let is_sess_key = lower.starts_with("k_") && sent_idents.contains(ident);
        if is_lt_shared {
            shared_keys.insert(sanitize_ident(ident)?);
        } else if is_sess_key {
            session_keys.insert(sanitize_ident(ident)?);
        } else if !lower.starts_with("pk_") && !lower.starts_with("sk_") {
            public_msgs.insert(sanitize_ident(ident)?);
        }
    }

    // Track `known_vars` per party sequentially as we lower rounds, plus `pending_sends`
    // so receiver decryption patterns reflect the exact wire tuple constructed by the sender.
    let mut role_steps: BTreeMap<String, Vec<RoleStep>> = BTreeMap::new();
    for p in &parties {
        role_steps.insert(p.clone(), Vec::new());
    }
    let mut known_by_role: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut raw_env_by_role: BTreeMap<String, BTreeMap<String, SymTerm>> = BTreeMap::new();
    let mut role_first_event: BTreeMap<String, usize> = BTreeMap::new();
    let mut first_sender: Option<String> = None;
    let mut role_learns_peer_from_msg: BTreeSet<String> = BTreeSet::new();
    let mut flags = FeatureFlags::default();
    let mut extra_fns: BTreeMap<String, usize> = BTreeMap::new();
    let mut pending_sends: Vec<(String, String, String, SymTerm, SymTerm, Option<Expr>)> =
        Vec::new();
    let mut emitted_session_keys: BTreeSet<String> = BTreeSet::new();
    let mut received_from_sender: BTreeSet<(String, usize)> = BTreeSet::new();
    let mut ks_counter = 0usize;

    // First determine `first_sender` and whether the responder learns `A` from an encrypted Msg1.
    for ev in &flat {
        if let FlatEventKind::SendArrow { from, to, msg } = &ev.kind {
            if first_sender.is_none() {
                first_sender = Some(from.clone());
                // Check if `msg` is an asymmetric encryption containing `from` (sender id)
                if let Some(raw_rhs) = resolve_expr_ident(from, msg, &var_rhs_by_party) {
                    if let Some((_, elems)) = extract_aenc_payload(raw_rhs) {
                        if elems
                            .iter()
                            .any(|e| matches!(e, Expr::Ident(id) if id == from))
                        {
                            role_learns_peer_from_msg.insert(to.clone());
                        }
                    }
                }
                // Check plain tuple containing `from` (e.g. `C13`: `(k_ab, Alice, ticket)`)
                if let Expr::Tuple(elems) = msg {
                    if elems
                        .iter()
                        .any(|e| matches!(&e.node, Expr::Ident(id) if id == from))
                    {
                        role_learns_peer_from_msg.insert(to.clone());
                    }
                }
            }
        }
    }

    let mut ctx = LowerCtx {
        parties: &parties,
        shared_keys: &shared_keys,
        session_keys: &session_keys,
        public_msgs: &public_msgs,
        flags: &mut flags,
        extra_fns: &mut extra_fns,
        unsupported: &mut unsupported_reasons,
    };

    for (idx, ev) in flat.iter().enumerate() {
        match &ev.kind {
            FlatEventKind::PartyStmt { party, stmt } => {
                role_first_event.entry(party.clone()).or_insert(idx);
                // Ensure any pending send directed to `party` is inserted as `Recv` before
                // the statement consumes that message variable!
                let mut referenced = BTreeSet::new();
                collect_stmt_only_reads(stmt, &mut referenced);
                let mut consumed_indices = Vec::new();
                for (si, (from, to, msg_var, raw_msg_term, msg_term, raw_payload)) in
                    pending_sends.iter().enumerate()
                {
                    if to == party
                        && !received_from_sender.contains(&(to.clone(), si))
                        && (referenced.contains(msg_var)
                            || msg_var == "__tuple__"
                            || contains_any_ref(raw_payload.as_ref(), &referenced))
                    {
                        let peer_known = !role_learns_peer_from_msg.contains(party);
                        let expect = derive_recv_expect(
                            party,
                            from,
                            raw_msg_term,
                            msg_term,
                            known_by_role.get(party),
                            peer_known,
                        )?;
                        let safe_msg_var = if msg_var == "__tuple__" {
                            format!("in_msg_{si}")
                        } else {
                            sanitize_ident(msg_var)?
                        };
                        // If plain tuple, mark all tuple vars as bound/known for this role.
                        match &expect {
                            RecvExpect::PlainTuple { items } => {
                                let kset = known_by_role.entry(party.clone()).or_default();
                                for it in items {
                                    if let RecvPatternItem::BindVar(v) = it {
                                        kset.insert(v.clone());
                                    }
                                }
                            }
                            _ => {
                                known_by_role
                                    .entry(party.clone())
                                    .or_default()
                                    .insert(safe_msg_var.clone());
                            }
                        }
                        role_steps.entry(party.clone()).or_default().push(RoleStep::Recv {
                            from_role: from.clone(),
                            msg_var: safe_msg_var,
                            expect,
                        });
                        received_from_sender.insert((to.clone(), si));
                        consumed_indices.push(si);
                    }
                }
                let _ = consumed_indices;

                let mut lowered = ctx.lower_stmt(
                    party,
                    stmt,
                    &mut known_by_role,
                    &mut raw_env_by_role,
                    &mut emitted_session_keys,
                    &mut ks_counter,
                    &pending_sends,
                )?;
                role_steps.entry(party.clone()).or_default().append(&mut lowered);
            }
            FlatEventKind::SendArrow { from, to, msg } => {
                role_first_event.entry(from.clone()).or_insert(idx);
                // If `msg` references any unbound session key (e.g. `k_ab` in C13), ensure
                // `from` generates it as a fresh session key before using it!
                let mut refs = BTreeSet::new();
                collect_expr_idents(msg, &mut refs);
                for r in refs {
                    let sr = sanitize_ident(&r)?;
                    if session_keys.contains(&sr) && emitted_session_keys.insert(sr.clone()) {
                        let steps = role_steps.entry(from.clone()).or_default();
                        // Insert right before the first step in `from` that uses `sr`, or at start.
                        let pos = steps
                            .iter()
                            .position(|s| step_mentions_var(s, &sr))
                            .unwrap_or(steps.len());
                        steps.insert(pos, RoleStep::FreshSessionKey { var: sr.clone() });
                        known_by_role
                            .entry(from.clone())
                            .or_default()
                            .insert(sr);
                    }
                }

                let env = raw_env_by_role.get(from).cloned().unwrap_or_default();
                let lowered_msg = ctx.lower_expr(from, msg, &env)?;
                let msg_var = match msg {
                    Expr::Ident(id) => sanitize_ident(id)?,
                    _ => "__tuple__".to_string(),
                };
                let raw_payload = resolve_expr_ident(from, msg, &var_rhs_by_party).cloned();
                // Substitute known local bindings so `pending_sends` holds the wire structure
                let expanded_msg = inline_sym_env(&lowered_msg, &env);
                pending_sends.push((
                    from.clone(),
                    to.clone(),
                    msg_var.clone(),
                    lowered_msg.clone(),
                    expanded_msg,
                    raw_payload,
                ));
                role_steps.entry(from.clone()).or_default().push(RoleStep::Send {
                    to_role: to.clone(),
                    msg_var: if msg_var == "__tuple__" {
                        format!("out_msg_{}", pending_sends.len() - 1)
                    } else {
                        msg_var
                    },
                    msg: lowered_msg,
                });
            }
        }
    }

    // Build `ProtocolRole` structs
    let mut roles = Vec::new();
    for (i, p) in parties.iter().enumerate() {
        let peer_role = if parties.len() == 2 {
            Some(parties[1 - i].clone())
        } else {
            parties.iter().find(|other| *other != p).cloned()
        };
        let steps = role_steps.remove(p).unwrap_or_default();
        roles.push(ProtocolRole {
            name: p.clone(),
            safe_name: safe_party_names[p].clone(),
            index: i,
            peer_role,
            uses_own_sk: party_uses_own_sk.contains(p),
            uses_peer_pk: party_uses_peer_pk.contains(p),
            knows_peer_initially: !role_learns_peer_from_msg.contains(p),
            steps,
        });
    }

    // Reject any lowered `RoleStep::If` or unlowered `RoleStep::Verify` fail-closed (RT-W5-01).
    for role in &roles {
        scan_unsupported_role_steps(&role.steps, &mut unsupported_reasons);
    }

    // Derive security obligations
    let obligations = derive_obligations(&roles, &sampled_nonces, &session_keys, flags.has_diff)?;

    // Classify symbolic fragment (fail closed on unsupported constructs)
    let fragment = if !unsupported_reasons.is_empty() {
        SymbolicFragment::Unsupported(unsupported_reasons.join("; "))
    } else if flags.has_xor || flags.has_pairing {
        SymbolicFragment::TamarinOnlyXorOrPairing
    } else if flags.has_dh {
        SymbolicFragment::SharedDH
    } else {
        SymbolicFragment::SharedSubterm
    };

    Ok(SymbolicProtocolModel {
        name: name.clone(),
        safe_name,
        threat: threat_model,
        roles,
        shared_keys: shared_keys.into_iter().collect(),
        session_keys: session_keys.into_iter().collect(),
        public_msgs: public_msgs.into_iter().collect(),
        obligations,
        fragment,
        has_pke: flags.has_pke,
        has_senc: flags.has_senc,
        has_hash: flags.has_hash,
        has_hmac: flags.has_hmac,
        has_sign: flags.has_sign,
        has_dh: flags.has_dh,
        has_xor: flags.has_xor,
        has_diff: flags.has_diff,
        has_pairing: flags.has_pairing,
        extra_functions: extra_fns.into_iter().collect(),
    })
}

#[derive(Default)]
struct FeatureFlags {
    has_pke: bool,
    has_senc: bool,
    has_hash: bool,
    has_hmac: bool,
    has_sign: bool,
    has_dh: bool,
    has_xor: bool,
    has_diff: bool,
    has_pairing: bool,
}

struct LowerCtx<'a> {
    parties: &'a [String],
    shared_keys: &'a BTreeSet<String>,
    session_keys: &'a BTreeSet<String>,
    public_msgs: &'a BTreeSet<String>,
    flags: &'a mut FeatureFlags,
    extra_fns: &'a mut BTreeMap<String, usize>,
    unsupported: &'a mut Vec<String>,
}

impl<'a> LowerCtx<'a> {
    #[allow(clippy::too_many_arguments)]
    fn lower_stmt(
        &mut self,
        party: &str,
        stmt: &Stmt,
        known_by_role: &mut BTreeMap<String, BTreeSet<String>>,
        raw_env_by_role: &mut BTreeMap<String, BTreeMap<String, SymTerm>>,
        emitted_session_keys: &mut BTreeSet<String>,
        ks_counter: &mut usize,
        pending_sends: &[(String, String, String, SymTerm, SymTerm, Option<Expr>)],
    ) -> Result<Vec<RoleStep>, ModelError> {
        let mut out = Vec::new();
        match stmt {
            Stmt::Sample { pattern, dist } => {
                let var = pattern_single_ident(pattern)?;
                let safe_var = sanitize_ident(&var)?;
                let is_dh_exp = is_dh_exponent_dist(&dist.node);
                if is_dh_exp {
                    self.flags.has_dh = true;
                }
                known_by_role
                    .entry(party.to_string())
                    .or_default()
                    .insert(safe_var.clone());
                out.push(RoleStep::FreshNonce {
                    var: safe_var,
                    is_dh_exp,
                });
            }
            Stmt::Assign { pattern, value, .. } => {
                let var = pattern_single_ident(pattern)?;
                let safe_var = sanitize_ident(&var)?;

                // If RHS uses any session key not yet emitted, generate it in `party`.
                let mut refs = BTreeSet::new();
                collect_expr_idents(&value.node, &mut refs);
                for r in refs {
                    let sr = sanitize_ident(&r)?;
                    if self.session_keys.contains(&sr) && emitted_session_keys.insert(sr.clone()) {
                        out.push(RoleStep::FreshSessionKey { var: sr.clone() });
                        known_by_role
                            .entry(party.to_string())
                            .or_default()
                            .insert(sr);
                    }
                }

                let env = raw_env_by_role.get(party).cloned().unwrap_or_default();
                let term = self.lower_expr(party, &value.node, &env)?;

                // If this is `x = PKE_Dec(sk_party, m)` matching a previously received `m`,
                // propagate the tuple's freshly bound fields into `known_by_role` and `raw_env`.
                if let SymTerm::Adec { ct, .. } = &term {
                    if let SymTerm::Var(ct_var) = ct.as_ref() {
                        if let Some((_, _, _, _, sent_msg, _)) =
                            pending_sends.iter().find(|(_, to, mv, _, _, _)| {
                                to == party && sanitize_ident(mv).ok().as_deref() == Some(ct_var)
                            })
                        {
                            if let SymTerm::Aenc { msg: inner, .. } = sent_msg {
                                match inner.as_ref() {
                                    SymTerm::Tuple(elems) => {
                                        for e in elems {
                                            if let SymTerm::Var(v) = e {
                                                // Do not overwrite already known vars
                                                let _ = v;
                                            }
                                        }
                                    }
                                    SymTerm::Var(_) => {}
                                    _ => {}
                                }
                            }
                        }
                    }
                }

                // Detect keystream encryption: `c = msg xor ks` where `ks = H(key || nonce)`
                if let SymTerm::Xor { lhs, rhs } = &term {
                    let env_ref = raw_env_by_role.entry(party.to_string()).or_default();
                    if let Some((key, nonce, plaintext)) =
                        detect_keystream_use(lhs, rhs, env_ref)
                    {
                        *ks_counter += 1;
                        let label = match rhs.as_ref() {
                            SymTerm::Var(v) => v.clone(),
                            _ => format!("ks_{}", *ks_counter),
                        };
                        out.push(RoleStep::KeystreamUse {
                            key,
                            nonce,
                            label,
                            plaintext,
                        });
                    }
                }

                raw_env_by_role
                    .entry(party.to_string())
                    .or_default()
                    .insert(safe_var.clone(), term.clone());
                known_by_role
                    .entry(party.to_string())
                    .or_default()
                    .insert(safe_var.clone());
                out.push(RoleStep::Bind {
                    var: safe_var,
                    term,
                });
            }
            Stmt::Assert { cond, .. } | Stmt::Verify { cond, .. } => {
                let env = raw_env_by_role.get(party).cloned().unwrap_or_default();
                let lowered = self.lower_expr(party, &cond.node, &env)?;
                if let SymTerm::Eq { lhs, rhs } = lowered {
                    out.push(RoleStep::AssertEq { lhs: *lhs, rhs: *rhs });
                } else {
                    self.unsupported
                        .push("unlowered non-equality `verify`/`assert` condition in symbolic protocol".to_string());
                    out.push(RoleStep::Verify { cond: lowered });
                }
            }
            Stmt::Output(expr) => {
                let env = raw_env_by_role.get(party).cloned().unwrap_or_default();
                let lowered = self.lower_expr(party, &expr.node, &env)?;
                out.push(RoleStep::Output { term: lowered });
            }
            Stmt::Send { msg, to } => {
                let env = raw_env_by_role.get(party).cloned().unwrap_or_default();
                let lowered = self.lower_expr(party, &msg.node, &env)?;
                let mv = match &msg.node {
                    Expr::Ident(id) => sanitize_ident(id)?,
                    _ => "out_msg".to_string(),
                };
                out.push(RoleStep::Send {
                    to_role: to.clone(),
                    msg_var: mv,
                    msg: lowered,
                });
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let env = raw_env_by_role.get(party).cloned().unwrap_or_default();
                let lowered_cond = self.lower_expr(party, &cond.node, &env)?;
                let mut then_steps = Vec::new();
                for s in then_branch {
                    then_steps.append(&mut self.lower_stmt(
                        party,
                        &s.node,
                        known_by_role,
                        raw_env_by_role,
                        emitted_session_keys,
                        ks_counter,
                        pending_sends,
                    )?);
                }
                let mut else_steps = Vec::new();
                if let Some(eb) = else_branch {
                    for s in eb {
                        else_steps.append(&mut self.lower_stmt(
                            party,
                            &s.node,
                            known_by_role,
                            raw_env_by_role,
                            emitted_session_keys,
                            ks_counter,
                            pending_sends,
                        )?);
                    }
                }
                self.unsupported
                    .push("conditional branch (`if`) unsupported in symbolic protocol".to_string());
                out.push(RoleStep::If {
                    cond: lowered_cond,
                    then_steps,
                    else_steps,
                });
            }
            Stmt::For { iter, body, .. } => {
                if let Some(n) = eval_concrete_range(&iter.node) {
                    if n > 8 {
                        self.unsupported
                            .push(format!("for loop bound {n} exceeds concrete limit 8"));
                    } else {
                        for _ in 0..n {
                            for s in body {
                                out.append(&mut self.lower_stmt(
                                    party,
                                    &s.node,
                                    known_by_role,
                                    raw_env_by_role,
                                    emitted_session_keys,
                                    ks_counter,
                                    pending_sends,
                                )?);
                            }
                        }
                    }
                } else {
                    self.unsupported
                        .push("non-concrete `for` loop in symbolic protocol".to_string());
                }
            }
            Stmt::While { .. } => {
                self.unsupported
                    .push("unbounded `while` loop in symbolic protocol".to_string());
            }
            Stmt::Loop { .. } => {
                self.unsupported
                    .push("unbounded `loop` in symbolic protocol".to_string());
            }
            Stmt::Match { .. } => {
                self.unsupported
                    .push("`match` statement in symbolic protocol".to_string());
            }
            other => {
                self.unsupported
                    .push(format!("unsupported statement in symbolic protocol: {other:?}"));
            }
        }
        Ok(out)
    }

    fn lower_expr(
        &mut self,
        party: &str,
        expr: &Expr,
        _env: &BTreeMap<String, SymTerm>,
    ) -> Result<SymTerm, ModelError> {
        match expr {
            Expr::Int(n) => Ok(SymTerm::Const(escape_string_tag(&n.to_string()))),
            Expr::BigInt(s) => Ok(SymTerm::Const(escape_string_tag(s))),
            Expr::Bool(b) => Ok(SymTerm::Const(if *b { "c_true".to_string() } else { "c_false".to_string() })),
            Expr::Str(s) => Ok(SymTerm::Const(escape_string_tag(s))),
            Expr::Ident(id) => {
                if id == "g" {
                    self.flags.has_dh = true;
                    return Ok(SymTerm::Gen);
                }
                if let Some(owner) = match_key_owner(id, "pk_", self.parties) {
                    self.flags.has_pke = true;
                    return Ok(SymTerm::PubKey { role: owner });
                }
                if let Some(owner) = match_key_owner(id, "sk_", self.parties) {
                    self.flags.has_pke = true;
                    return Ok(SymTerm::SecKey { role: owner });
                }
                if self.parties.iter().any(|p| p == id) {
                    return Ok(SymTerm::PartyId(id.clone()));
                }
                let safe = sanitize_ident(id)?;
                if self.shared_keys.contains(&safe) {
                    return Ok(SymTerm::SymKey(safe));
                }
                if self.public_msgs.contains(&safe) {
                    return Ok(SymTerm::PublicMsg(safe));
                }
                Ok(SymTerm::Var(safe))
            }
            Expr::Tuple(items) => {
                let mut lowered = Vec::with_capacity(items.len());
                for it in items {
                    lowered.push(self.lower_expr(party, &it.node, _env)?);
                }
                Ok(SymTerm::Tuple(lowered))
            }
            Expr::Unary { op, expr } => {
                let inner = self.lower_expr(party, &expr.node, _env)?;
                match op {
                    UnaryOp::Neg => Ok(SymTerm::FuncApp {
                        name: "ov_neg".to_string(),
                        args: vec![inner],
                    }),
                    UnaryOp::Not => Ok(SymTerm::FuncApp {
                        name: "ov_not".to_string(),
                        args: vec![inner],
                    }),
                    _ => {
                        self.unsupported.push(format!("unsupported unary op {op:?}"));
                        Ok(inner)
                    }
                }
            }
            Expr::Binary { op, lhs, rhs } => {
                let l = self.lower_expr(party, &lhs.node, _env)?;
                let r = self.lower_expr(party, &rhs.node, _env)?;
                match op {
                    BinOp::Pow => {
                        self.flags.has_dh = true;
                        Ok(SymTerm::DhExp {
                            base: Box::new(l),
                            exp: Box::new(r),
                        })
                    }
                    BinOp::Xor => {
                        self.flags.has_xor = true;
                        Ok(SymTerm::Xor {
                            lhs: Box::new(l),
                            rhs: Box::new(r),
                        })
                    }
                    BinOp::Concat => Ok(flatten_tuple(l, r)),
                    BinOp::Eq => Ok(SymTerm::Eq {
                        lhs: Box::new(l),
                        rhs: Box::new(r),
                    }),
                    _ => {
                        self.unsupported.push(format!("unsupported binary op {op:?}"));
                        Ok(SymTerm::Tuple(vec![l, r]))
                    }
                }
            }
            Expr::Call { callee, args, .. } => {
                let fname = match &callee.node {
                    Expr::Ident(s) => s.as_str(),
                    _ => {
                        self.unsupported.push("indirect call expression".to_string());
                        return Ok(SymTerm::Const("c_unsupported".to_string()));
                    }
                };
                self.lower_call(party, fname, args, _env)
            }
            other => {
                self.unsupported
                    .push(format!("unsupported expression in symbolic protocol: {other:?}"));
                Ok(SymTerm::Const("c_unsupported".to_string()))
            }
        }
    }

    fn lower_call(
        &mut self,
        party: &str,
        fname: &str,
        args: &[CallArg],
        env: &BTreeMap<String, SymTerm>,
    ) -> Result<SymTerm, ModelError> {
        let mut largs = Vec::with_capacity(args.len());
        for a in args {
            largs.push(self.lower_expr(party, &a.value.node, env)?);
        }
        match fname {
            "PKE_Enc" | "aenc" => {
                self.flags.has_pke = true;
                if largs.len() != 2 {
                    return Err(ModelError::UnsupportedConstruct(format!(
                        "{fname} expects 2 args, got {}",
                        largs.len()
                    )));
                }
                let mut it = largs.into_iter();
                let pk = it.next().unwrap();
                let msg = it.next().unwrap();
                Ok(SymTerm::Aenc {
                    msg: Box::new(msg),
                    pk: Box::new(pk),
                })
            }
            "PKE_Dec" | "adec" => {
                self.flags.has_pke = true;
                if largs.len() != 2 {
                    return Err(ModelError::UnsupportedConstruct(format!(
                        "{fname} expects 2 args, got {}",
                        largs.len()
                    )));
                }
                let mut it = largs.into_iter();
                let sk = it.next().unwrap();
                let ct = it.next().unwrap();
                Ok(SymTerm::Adec {
                    ct: Box::new(ct),
                    sk: Box::new(sk),
                })
            }
            "senc" => {
                // Dolev–Yao convention: senc(msg, key)
                self.flags.has_senc = true;
                if largs.len() != 2 {
                    return Err(ModelError::UnsupportedConstruct(format!(
                        "{fname} expects 2 args (msg, key), got {}",
                        largs.len()
                    )));
                }
                let mut it = largs.into_iter();
                let msg = it.next().unwrap();
                let key = it.next().unwrap();
                Ok(SymTerm::Senc {
                    msg: Box::new(msg),
                    key: Box::new(key),
                })
            }
            "sdec" => {
                // Dolev–Yao convention: sdec(ct, key)
                self.flags.has_senc = true;
                if largs.len() != 2 {
                    return Err(ModelError::UnsupportedConstruct(format!(
                        "{fname} expects 2 args (ct, key), got {}",
                        largs.len()
                    )));
                }
                let mut it = largs.into_iter();
                let ct = it.next().unwrap();
                let key = it.next().unwrap();
                Ok(SymTerm::Sdec {
                    ct: Box::new(ct),
                    key: Box::new(key),
                })
            }
            "encrypt" | "AEAD_Enc" => {
                self.flags.has_senc = true;
                let min_args = if fname == "AEAD_Enc" { 3 } else { 2 };
                if largs.len() < min_args || largs.len() > 4 {
                    return Err(ModelError::UnsupportedConstruct(format!(
                        "{fname} expects {min_args}..=4 args, got {}",
                        largs.len()
                    )));
                }
                let mut it = largs.into_iter();
                let key = it.next().unwrap();
                if it.len() == 1 {
                    let msg = it.next().unwrap();
                    Ok(SymTerm::Senc {
                        msg: Box::new(msg),
                        key: Box::new(key),
                    })
                } else {
                    let nonce = it.next().unwrap();
                    let (ad, msg) = if it.len() == 2 {
                        (Some(it.next().unwrap()), it.next().unwrap())
                    } else {
                        (None, it.next().unwrap())
                    };
                    self.flags.has_hmac = true;
                    let ctx = match ad {
                        Some(ad_term) => SymTerm::Tuple(vec![nonce, ad_term]),
                        None => nonce,
                    };
                    let derived_key = SymTerm::Hmac {
                        key: Box::new(key),
                        msg: Box::new(ctx),
                    };
                    Ok(SymTerm::Senc {
                        msg: Box::new(msg),
                        key: Box::new(derived_key),
                    })
                }
            }
            "decrypt" | "AEAD_Dec" => {
                self.flags.has_senc = true;
                let min_args = if fname == "AEAD_Dec" { 3 } else { 2 };
                if largs.len() < min_args || largs.len() > 5 {
                    return Err(ModelError::UnsupportedConstruct(format!(
                        "{fname} expects {min_args}..=5 args, got {}",
                        largs.len()
                    )));
                }
                let mut it = largs.into_iter();
                let key = it.next().unwrap();
                if it.len() == 1 {
                    let ct = it.next().unwrap();
                    Ok(SymTerm::Sdec {
                        ct: Box::new(ct),
                        key: Box::new(key),
                    })
                } else {
                    let nonce = it.next().unwrap();
                    let (ad, ct) = if it.len() >= 2 {
                        (Some(it.next().unwrap()), it.next().unwrap())
                    } else {
                        (None, it.next().unwrap())
                    };
                    self.flags.has_hmac = true;
                    let ctx = match ad {
                        Some(ad_term) => SymTerm::Tuple(vec![nonce, ad_term]),
                        None => nonce,
                    };
                    let derived_key = SymTerm::Hmac {
                        key: Box::new(key),
                        msg: Box::new(ctx),
                    };
                    Ok(SymTerm::Sdec {
                        ct: Box::new(ct),
                        key: Box::new(derived_key),
                    })
                }
            }
            "SHA256" | "H" | "hash" => {
                self.flags.has_hash = true;
                let inner = if largs.len() == 1 {
                    largs.remove(0)
                } else {
                    SymTerm::Tuple(largs)
                };
                Ok(SymTerm::Hash(Box::new(inner)))
            }
            "HMAC_SHA256" | "HMAC" | "KDF" | "hmac" | "kdf" => {
                self.flags.has_hmac = true;
                if largs.len() != 2 {
                    return Err(ModelError::UnsupportedConstruct(format!(
                        "{fname} expects 2 args, got {}",
                        largs.len()
                    )));
                }
                let mut it = largs.into_iter();
                let key = it.next().unwrap();
                let msg = it.next().unwrap();
                Ok(SymTerm::Hmac {
                    key: Box::new(key),
                    msg: Box::new(msg),
                })
            }
            "Sign" | "sign" => {
                self.flags.has_sign = true;
                if largs.len() != 2 {
                    return Err(ModelError::UnsupportedConstruct(format!(
                        "{fname} expects 2 args, got {}",
                        largs.len()
                    )));
                }
                let mut it = largs.into_iter();
                let sk = it.next().unwrap();
                let msg = it.next().unwrap();
                Ok(SymTerm::Sign {
                    msg: Box::new(msg),
                    sk: Box::new(sk),
                })
            }
            "diff" => {
                self.flags.has_diff = true;
                if largs.len() != 2 {
                    return Err(ModelError::UnsupportedConstruct(
                        "diff expects exactly 2 arguments".to_string(),
                    ));
                }
                let mut it = largs.into_iter();
                let left = it.next().unwrap();
                let right = it.next().unwrap();
                Ok(SymTerm::Diff {
                    left: Box::new(left),
                    right: Box::new(right),
                })
            }
            "pair_e" | "pairing" | "e" => {
                self.flags.has_pairing = true;
                let safe = sanitize_ident(fname)?;
                self.extra_fns.insert(safe.clone(), largs.len());
                Ok(SymTerm::FuncApp {
                    name: safe,
                    args: largs,
                })
            }
            other => {
                let safe = sanitize_ident(other)?;
                self.extra_fns.insert(safe.clone(), largs.len());
                Ok(SymTerm::FuncApp {
                    name: safe,
                    args: largs,
                })
            }
        }
    }
}

fn flatten_tuple(lhs: SymTerm, rhs: SymTerm) -> SymTerm {
    let mut items = Vec::new();
    match lhs {
        SymTerm::Tuple(v) => items.extend(v),
        other => items.push(other),
    }
    match rhs {
        SymTerm::Tuple(v) => items.extend(v),
        other => items.push(other),
    }
    SymTerm::Tuple(items)
}

fn inline_sym_env(term: &SymTerm, env: &BTreeMap<String, SymTerm>) -> SymTerm {
    match term {
        SymTerm::Var(v) => env.get(v).cloned().unwrap_or_else(|| term.clone()),
        SymTerm::Tuple(vs) => SymTerm::Tuple(vs.iter().map(|t| inline_sym_env(t, env)).collect()),
        SymTerm::Aenc { msg, pk } => SymTerm::Aenc {
            msg: Box::new(inline_sym_env(msg, env)),
            pk: Box::new(inline_sym_env(pk, env)),
        },
        SymTerm::Adec { ct, sk } => SymTerm::Adec {
            ct: Box::new(inline_sym_env(ct, env)),
            sk: Box::new(inline_sym_env(sk, env)),
        },
        SymTerm::Senc { msg, key } => SymTerm::Senc {
            msg: Box::new(inline_sym_env(msg, env)),
            key: Box::new(inline_sym_env(key, env)),
        },
        SymTerm::Sdec { ct, key } => SymTerm::Sdec {
            ct: Box::new(inline_sym_env(ct, env)),
            key: Box::new(inline_sym_env(key, env)),
        },
        SymTerm::Hash(x) => SymTerm::Hash(Box::new(inline_sym_env(x, env))),
        SymTerm::Hmac { key, msg } => SymTerm::Hmac {
            key: Box::new(inline_sym_env(key, env)),
            msg: Box::new(inline_sym_env(msg, env)),
        },
        SymTerm::Sign { msg, sk } => SymTerm::Sign {
            msg: Box::new(inline_sym_env(msg, env)),
            sk: Box::new(inline_sym_env(sk, env)),
        },
        SymTerm::DhExp { base, exp } => SymTerm::DhExp {
            base: Box::new(inline_sym_env(base, env)),
            exp: Box::new(inline_sym_env(exp, env)),
        },
        SymTerm::Xor { lhs, rhs } => SymTerm::Xor {
            lhs: Box::new(inline_sym_env(lhs, env)),
            rhs: Box::new(inline_sym_env(rhs, env)),
        },
        SymTerm::Diff { left, right } => SymTerm::Diff {
            left: Box::new(inline_sym_env(left, env)),
            right: Box::new(inline_sym_env(right, env)),
        },
        SymTerm::Eq { lhs, rhs } => SymTerm::Eq {
            lhs: Box::new(inline_sym_env(lhs, env)),
            rhs: Box::new(inline_sym_env(rhs, env)),
        },
        SymTerm::FuncApp { name, args } => SymTerm::FuncApp {
            name: name.clone(),
            args: args.iter().map(|a| inline_sym_env(a, env)).collect(),
        },
        _ => term.clone(),
    }
}

/// Derive the exact receiver pattern for `Recv` from the wire structure sent by `from`.
fn derive_recv_expect(
    receiver: &str,
    sender: &str,
    raw_msg_term: &SymTerm,
    msg_term: &SymTerm,
    receiver_known: Option<&BTreeSet<String>>,
    receiver_knows_peer: bool,
) -> Result<RecvExpect, ModelError> {
    let known = receiver_known;
    let classify = |raw_item: Option<&SymTerm>, item: &SymTerm| -> Result<RecvPatternItem, ModelError> {
        match item {
            SymTerm::PartyId(pid) if pid == sender => {
                if receiver_knows_peer {
                    Ok(RecvPatternItem::CheckPeer)
                } else {
                    Ok(RecvPatternItem::BindPeer)
                }
            }
            SymTerm::Var(v) => {
                // If `v` matches a known variable of `receiver` OR shares the nonce stem
                // (e.g. `na_rec` echoing `Alice`'s `na`), treat as equality check!
                if let Some(k) = known {
                    if k.contains(v) {
                        return Ok(RecvPatternItem::CheckVar(v.clone()));
                    }
                    if let Some(stem) = v.strip_suffix("_rec") {
                        if k.contains(stem) {
                            return Ok(RecvPatternItem::CheckVar(stem.to_string()));
                        }
                    }
                    if let Some(stem) = v.strip_suffix("i_rec") {
                        let cand = format!("{stem}_i");
                        if k.contains(&cand) {
                            return Ok(RecvPatternItem::CheckVar(cand));
                        }
                    }
                    if let Some(stem) = v.strip_suffix("r_rec") {
                        let cand = format!("{stem}_r");
                        if k.contains(&cand) {
                            return Ok(RecvPatternItem::CheckVar(cand));
                        }
                    }
                }
                Ok(RecvPatternItem::BindVar(v.clone()))
            }
            SymTerm::PartyId(pid) if pid == receiver => Ok(RecvPatternItem::CheckVar(pid.clone())),
            SymTerm::SymKey(k) => Ok(RecvPatternItem::BindVar(k.clone())),
            _ => {
                if let Some(SymTerm::Var(raw_v)) = raw_item {
                    Ok(RecvPatternItem::BindVar(raw_v.clone()))
                } else {
                    Ok(RecvPatternItem::BindVar("recv_item".to_string()))
                }
            }
        }
    };

    let raw_elems = match raw_msg_term {
        SymTerm::Tuple(xs) => Some(xs.as_slice()),
        _ => None,
    };

    match msg_term {
        SymTerm::Aenc { msg, .. } => match msg.as_ref() {
            SymTerm::Tuple(elems) => {
                let mut items = Vec::with_capacity(elems.len());
                for e in elems {
                    items.push(classify(None, e)?);
                }
                Ok(RecvExpect::AencTuple { items })
            }
            single => Ok(RecvExpect::AencSingle {
                item: classify(None, single)?,
            }),
        },
        SymTerm::Tuple(elems) => {
            let mut items = Vec::with_capacity(elems.len());
            for (idx, e) in elems.iter().enumerate() {
                let r = raw_elems.and_then(|xs| xs.get(idx));
                items.push(classify(r, e)?);
            }
            Ok(RecvExpect::PlainTuple { items })
        }
        _ => Ok(RecvExpect::RawVar),
    }
}

fn detect_keystream_use(
    lhs: &SymTerm,
    rhs: &SymTerm,
    env: &BTreeMap<String, SymTerm>,
) -> Option<(String, String, Option<String>)> {
    let try_side = |ks_term: &SymTerm, msg_term: &SymTerm| -> Option<(String, String, Option<String>)> {
        let resolved = match ks_term {
            SymTerm::Var(v) => env.get(v)?,
            other => other,
        };
        let inner = match resolved {
            SymTerm::Hash(x) => x.as_ref(),
            SymTerm::Hmac { key, msg } => {
                let k = match key.as_ref() {
                    SymTerm::Var(v) | SymTerm::SymKey(v) => v.clone(),
                    _ => return None,
                };
                let n = match msg.as_ref() {
                    SymTerm::Var(v) => v.clone(),
                    SymTerm::Const(c) => c.clone(),
                    _ => return None,
                };
                let pt = match msg_term {
                    SymTerm::PublicMsg(m) | SymTerm::Var(m) => Some(m.clone()),
                    _ => None,
                };
                return Some((k, n, pt));
            }
            _ => return None,
        };
        if let SymTerm::Tuple(elems) = inner {
            if elems.len() >= 2 {
                let k = match &elems[0] {
                    SymTerm::Var(v) | SymTerm::SymKey(v) => v.clone(),
                    _ => return None,
                };
                let n = match &elems[1] {
                    SymTerm::Var(v) => v.clone(),
                    SymTerm::Const(c) => c.clone(),
                    _ => return None,
                };
                let pt = match msg_term {
                    SymTerm::PublicMsg(m) | SymTerm::Var(m) => Some(m.clone()),
                    _ => None,
                };
                return Some((k, n, pt));
            }
        }
        None
    };

    try_side(rhs, lhs).or_else(|| try_side(lhs, rhs))
}

fn derive_obligations(
    roles: &[ProtocolRole],
    sampled_nonces: &BTreeMap<String, Vec<(String, bool)>>,
    session_keys: &BTreeSet<String>,
    has_diff: bool,
) -> Result<Vec<SecurityObligation>, ModelError> {
    if has_diff {
        return Ok(vec![SecurityObligation::DiffEquiv {
            id: "Observational_equivalence".to_string(),
        }]);
    }

    let mut obs = Vec::new();
    let mut has_keystream_use = false;

    for role in roles {
        let peer = role.peer_role.clone().unwrap_or_else(|| "Peer".to_string());
        // Fresh secret nonces (non-DH exponents)
        if let Some(nonces) = sampled_nonces.get(&role.name) {
            for (n, is_dh_exp) in nonces {
                if !is_dh_exp {
                    let safe_n = sanitize_ident(n)?;
                    obs.push(SecurityObligation::Secrecy {
                        id: format!("sec_{}_{}", role.safe_name.to_ascii_lowercase(), safe_n),
                        role: role.name.clone(),
                        peer: peer.clone(),
                        var: safe_n,
                        is_session_key: false,
                    });
                }
            }
        }
        // Keystream uses & derived session keys
        for step in &role.steps {
            match step {
                RoleStep::KeystreamUse { key, nonce, .. } => {
                    if !has_keystream_use {
                        has_keystream_use = true;
                        obs.push(SecurityObligation::KeystreamUnique {
                            id: format!(
                                "keystream_unique_{}",
                                role.safe_name.to_ascii_lowercase()
                            ),
                            role: role.name.clone(),
                            key_var: key.clone(),
                            nonce_var: nonce.clone(),
                        });
                    }
                }
                RoleStep::FreshSessionKey { var } => {
                    obs.push(SecurityObligation::Secrecy {
                        id: format!("sec_{}_{}", role.safe_name.to_ascii_lowercase(), var),
                        role: role.name.clone(),
                        peer: peer.clone(),
                        var: var.clone(),
                        is_session_key: true,
                    });
                }
                RoleStep::Bind { var, term } => {
                    let lower = var.to_ascii_lowercase();
                    let is_derived_key = lower.starts_with("k_")
                        || lower == "ptk"
                        || session_keys.contains(var)
                        || matches!(term, SymTerm::Hash(inner) if matches!(inner.as_ref(), SymTerm::DhExp { .. }));
                    if is_derived_key && !lower.starts_with("ks") {
                        obs.push(SecurityObligation::Secrecy {
                            id: format!("sec_{}_{}", role.safe_name.to_ascii_lowercase(), var),
                            role: role.name.clone(),
                            peer: peer.clone(),
                            var: var.clone(),
                            is_session_key: true,
                        });
                    }
                }
                _ => {}
            }
        }
    }

    // Injective agreement obligations for multi-party authentication/key-exchange protocols
    // (skip pure keystream-reuse stream-cipher models unless explicit auth rounds exist).
    if roles.len() >= 2 && !has_keystream_use {
        let r0 = &roles[0];
        let r1 = &roles[1];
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
            // Mutual nonce-based agreement (e.g. NSPK / NSLPK)
            let agree = vec![r0_nonces[0].clone(), r1_nonces[0].clone()];
            obs.push(SecurityObligation::InjectiveAgreement {
                id: format!("inj_agree_{}", r1.safe_name.to_ascii_lowercase()),
                commit_role: r1.name.clone(),
                running_role: r0.name.clone(),
                agree_vars: agree.clone(),
                running_agree_vars: agree.clone(),
            });
            obs.push(SecurityObligation::InjectiveAgreement {
                id: format!("inj_agree_{}", r0.safe_name.to_ascii_lowercase()),
                commit_role: r0.name.clone(),
                running_role: r1.name.clone(),
                agree_vars: agree.clone(),
                running_agree_vars: agree,
            });
        } else {
            // Ticket / DH session-key agreement (e.g. StaleTicketProto, UnauthDH_Active)
            if let Some(sk) = session_keys.iter().next() {
                obs.push(SecurityObligation::InjectiveAgreement {
                    id: format!("inj_agree_{}", r1.safe_name.to_ascii_lowercase()),
                    commit_role: r1.name.clone(),
                    running_role: r0.name.clone(),
                    agree_vars: vec![sk.clone()],
                    running_agree_vars: vec![sk.clone()],
                });
            } else if let Some(r0_key) = r0.steps.iter().find_map(|s| match s {
                RoleStep::Bind { var, .. } if var.starts_with("k_") => Some(var.clone()),
                _ => None,
            }) {
                let r1_key = if role_binds_or_receives_var(r1, &r0_key) {
                    Some(r0_key.clone())
                } else {
                    r1.steps.iter().find_map(|s| match s {
                        RoleStep::Bind { var, term }
                            if var.starts_with("k_")
                                || matches!(term, SymTerm::Hash(inner) if matches!(inner.as_ref(), SymTerm::DhExp { .. })) =>
                        {
                            Some(var.clone())
                        }
                        _ => None,
                    })
                };
                if let Some(rk) = r1_key {
                    obs.push(SecurityObligation::InjectiveAgreement {
                        id: format!("inj_agree_{}", r0.safe_name.to_ascii_lowercase()),
                        commit_role: r0.name.clone(),
                        running_role: r1.name.clone(),
                        agree_vars: vec![r0_key],
                        running_agree_vars: vec![rk],
                    });
                }
            }
        }
    }

    // Deduplicate by obligation id while preserving deterministic order.
    let mut seen = BTreeSet::new();
    obs.retain(|o| seen.insert(o.id().to_string()));
    Ok(obs)
}

fn role_binds_or_receives_var(role: &ProtocolRole, target: &str) -> bool {
    role.steps.iter().any(|s| match s {
        RoleStep::FreshNonce { var, .. }
        | RoleStep::FreshSessionKey { var }
        | RoleStep::Bind { var, .. } => var == target,
        RoleStep::Recv { msg_var, expect, .. } => {
            msg_var == target
                || match expect {
                    RecvExpect::AencTuple { items } | RecvExpect::PlainTuple { items } => {
                        items.iter().any(|it| match it {
                            RecvPatternItem::BindVar(v) | RecvPatternItem::CheckVar(v) => v == target,
                            _ => false,
                        })
                    }
                    RecvExpect::AencSingle { item } => match item {
                        RecvPatternItem::BindVar(v) | RecvPatternItem::CheckVar(v) => v == target,
                        _ => false,
                    },
                    RecvExpect::RawVar => false,
                }
        }
        _ => false,
    })
}

pub(crate) fn scan_unsupported_role_steps(steps: &[RoleStep], out: &mut Vec<String>) {
    for step in steps {
        match step {
            RoleStep::If {
                then_steps,
                else_steps,
                ..
            } => {
                let msg = "conditional branch (`if`) unsupported in symbolic protocol".to_string();
                if !out.contains(&msg) {
                    out.push(msg);
                }
                scan_unsupported_role_steps(then_steps, out);
                scan_unsupported_role_steps(else_steps, out);
            }
            RoleStep::Verify { .. } => {
                let msg = "unlowered non-equality `verify`/`assert` condition in symbolic protocol"
                    .to_string();
                if !out.contains(&msg) {
                    out.push(msg);
                }
            }
            _ => {}
        }
    }
}

fn pattern_single_ident(pat: &Pattern) -> Result<String, ModelError> {
    match pat {
        Pattern::Ident(s) => Ok(s.clone()),
        other => Err(ModelError::UnsupportedConstruct(format!(
            "unsupported LHS pattern in symbolic protocol: {other:?}"
        ))),
    }
}

fn is_dh_exponent_dist(expr: &Expr) -> bool {
    match expr {
        Expr::Ident(s) => s == "Z_q" || s == "Zp" || s == "Exponent",
        _ => false,
    }
}

fn is_builtin_fn_name(name: &str) -> bool {
    matches!(
        name,
        "PKE_Enc"
            | "PKE_Dec"
            | "aenc"
            | "adec"
            | "senc"
            | "sdec"
            | "encrypt"
            | "decrypt"
            | "AEAD_Enc"
            | "AEAD_Dec"
            | "SHA256"
            | "H"
            | "hash"
            | "HMAC_SHA256"
            | "HMAC"
            | "KDF"
            | "hmac"
            | "kdf"
            | "Sign"
            | "sign"
            | "diff"
            | "Bits"
            | "Z_q"
    )
}

#[allow(clippy::too_many_arguments)]
fn collect_stmt_refs(
    party: &str,
    stmt: &Stmt,
    parties: &[String],
    defined: &mut BTreeMap<String, BTreeSet<String>>,
    sampled_nonces: &mut BTreeMap<String, Vec<(String, bool)>>,
    used: &mut BTreeMap<String, BTreeSet<String>>,
    uses_own_sk: &mut BTreeSet<String>,
    uses_peer_pk: &mut BTreeSet<String>,
    var_rhs: &mut BTreeMap<(String, String), Expr>,
    unsupported: &mut Vec<String>,
) {
    match stmt {
        Stmt::Sample { pattern, dist } => {
            if let Pattern::Ident(v) = pattern {
                defined.entry(party.to_string()).or_default().insert(v.clone());
                let is_dh = is_dh_exponent_dist(&dist.node);
                sampled_nonces
                    .entry(party.to_string())
                    .or_default()
                    .push((v.clone(), is_dh));
            }
        }
        Stmt::Assign { pattern, value, .. } => {
            if let Pattern::Ident(v) = pattern {
                defined.entry(party.to_string()).or_default().insert(v.clone());
                var_rhs.insert((party.to_string(), v.clone()), value.node.clone());
            }
            let mut refs = BTreeSet::new();
            collect_expr_idents(&value.node, &mut refs);
            for r in &refs {
                if let Some(owner) = match_key_owner(r, "sk_", parties) {
                    if owner == party {
                        uses_own_sk.insert(party.to_string());
                    }
                }
                if let Some(owner) = match_key_owner(r, "pk_", parties) {
                    if owner != party {
                        uses_peer_pk.insert(party.to_string());
                    }
                }
            }
            used.entry(party.to_string()).or_default().extend(refs);
        }
        Stmt::Assert { cond, .. } | Stmt::Verify { cond, .. } | Stmt::Output(cond) => {
            let mut refs = BTreeSet::new();
            collect_expr_idents(&cond.node, &mut refs);
            used.entry(party.to_string()).or_default().extend(refs);
        }
        Stmt::Send { msg, .. } => {
            let mut refs = BTreeSet::new();
            collect_expr_idents(&msg.node, &mut refs);
            used.entry(party.to_string()).or_default().extend(refs);
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let mut refs = BTreeSet::new();
            collect_expr_idents(&cond.node, &mut refs);
            used.entry(party.to_string()).or_default().extend(refs);
            for s in then_branch {
                collect_stmt_refs(
                    party,
                    &s.node,
                    parties,
                    defined,
                    sampled_nonces,
                    used,
                    uses_own_sk,
                    uses_peer_pk,
                    var_rhs,
                    unsupported,
                );
            }
            if let Some(eb) = else_branch {
                for s in eb {
                    collect_stmt_refs(
                        party,
                        &s.node,
                        parties,
                        defined,
                        sampled_nonces,
                        used,
                        uses_own_sk,
                        uses_peer_pk,
                        var_rhs,
                        unsupported,
                    );
                }
            }
        }
        Stmt::For { body, .. } => {
            for s in body {
                collect_stmt_refs(
                    party,
                    &s.node,
                    parties,
                    defined,
                    sampled_nonces,
                    used,
                    uses_own_sk,
                    uses_peer_pk,
                    var_rhs,
                    unsupported,
                );
            }
        }
        Stmt::While { .. } | Stmt::Loop { .. } => {
            unsupported.push("unbounded loop".to_string());
        }
        _ => {}
    }
}

fn collect_stmt_only_reads(stmt: &Stmt, out: &mut BTreeSet<String>) {
    match stmt {
        Stmt::Assign { value, .. } => collect_expr_idents(&value.node, out),
        Stmt::Assert { cond, .. } | Stmt::Verify { cond, .. } | Stmt::Output(cond) => {
            collect_expr_idents(&cond.node, out)
        }
        Stmt::Send { msg, .. } => collect_expr_idents(&msg.node, out),
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_expr_idents(&cond.node, out);
            for s in then_branch {
                collect_stmt_only_reads(&s.node, out);
            }
            if let Some(eb) = else_branch {
                for s in eb {
                    collect_stmt_only_reads(&s.node, out);
                }
            }
        }
        _ => {}
    }
}

fn collect_expr_idents(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(s) => {
            out.insert(s.clone());
        }
        Expr::Unary { expr, .. } => collect_expr_idents(&expr.node, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_expr_idents(&lhs.node, out);
            collect_expr_idents(&rhs.node, out);
        }
        Expr::Call { args, .. } => {
            for a in args {
                collect_expr_idents(&a.value.node, out);
            }
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_expr_idents(&x.node, out);
            }
        }
        _ => {}
    }
}

fn resolve_expr_ident<'a>(
    party: &str,
    expr: &'a Expr,
    var_rhs: &'a BTreeMap<(String, String), Expr>,
) -> Option<&'a Expr> {
    if let Expr::Ident(id) = expr {
        var_rhs.get(&(party.to_string(), id.clone()))
    } else {
        Some(expr)
    }
}

fn extract_aenc_payload(expr: &Expr) -> Option<(&Expr, Vec<&Expr>)> {
    if let Expr::Call { callee, args, .. } = expr {
        if let Expr::Ident(name) = &callee.node {
            if (name == "PKE_Enc" || name == "aenc") && args.len() == 2 {
                let pk = &args[0].value.node;
                let payload = &args[1].value.node;
                let elems = match payload {
                    Expr::Tuple(xs) => xs.iter().map(|x| &x.node).collect(),
                    other => vec![other],
                };
                return Some((pk, elems));
            }
        }
    }
    None
}

fn contains_any_ref(expr: Option<&Expr>, refs: &BTreeSet<String>) -> bool {
    let Some(e) = expr else { return false };
    let mut e_refs = BTreeSet::new();
    collect_expr_idents(e, &mut e_refs);
    !e_refs.is_empty() && e_refs.iter().any(|r| refs.contains(r))
}

fn step_mentions_var(step: &RoleStep, var: &str) -> bool {
    match step {
        RoleStep::Bind { term, .. } | RoleStep::Output { term } => term_mentions_var(term, var),
        RoleStep::Send { msg, .. } => term_mentions_var(msg, var),
        RoleStep::AssertEq { lhs, rhs } => term_mentions_var(lhs, var) || term_mentions_var(rhs, var),
        RoleStep::Verify { cond } => term_mentions_var(cond, var),
        _ => false,
    }
}

fn term_mentions_var(term: &SymTerm, var: &str) -> bool {
    match term {
        SymTerm::Var(v) | SymTerm::SymKey(v) => v == var,
        SymTerm::Tuple(vs) => vs.iter().any(|t| term_mentions_var(t, var)),
        SymTerm::Aenc { msg, pk } => term_mentions_var(msg, var) || term_mentions_var(pk, var),
        SymTerm::Adec { ct, sk } => term_mentions_var(ct, var) || term_mentions_var(sk, var),
        SymTerm::Senc { msg, key } => term_mentions_var(msg, var) || term_mentions_var(key, var),
        SymTerm::Sdec { ct, key } => term_mentions_var(ct, var) || term_mentions_var(key, var),
        SymTerm::Hash(x) => term_mentions_var(x, var),
        SymTerm::Hmac { key, msg } => term_mentions_var(key, var) || term_mentions_var(msg, var),
        SymTerm::Sign { msg, sk } => term_mentions_var(msg, var) || term_mentions_var(sk, var),
        SymTerm::DhExp { base, exp } => term_mentions_var(base, var) || term_mentions_var(exp, var),
        SymTerm::Xor { lhs, rhs } | SymTerm::Eq { lhs, rhs } => {
            term_mentions_var(lhs, var) || term_mentions_var(rhs, var)
        }
        SymTerm::Diff { left, right } => term_mentions_var(left, var) || term_mentions_var(right, var),
        SymTerm::FuncApp { args, .. } => args.iter().any(|t| term_mentions_var(t, var)),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sanitize_ident_blocks_injection_and_prefixes_keywords() {
        assert!(sanitize_ident("a */ restriction Fake: \"true\" /*").is_err());
        assert!(sanitize_ident("x\nlemma bad: \"true\"").is_err());
        assert!(sanitize_ident("foo(bar)").is_err());
        assert_eq!(sanitize_ident("axiom").unwrap(), "ov_axiom");
        assert_eq!(sanitize_ident("last").unwrap(), "ov_last");
        assert_eq!(sanitize_ident("restriction").unwrap(), "ov_restriction");
        assert_eq!(sanitize_ident("na_rec").unwrap(), "na_rec");
        let esc = escape_string_tag("*/ axiom fake /*");
        assert!(esc.starts_with("str_"));
        assert!(esc.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_'));
    }

    #[test]
    fn rt_w5_09_match_key_owner_exact_or_single_initial_only() {
        let parties = vec!["A".to_string(), "Authenticator".to_string(), "Bob".to_string()];
        assert_eq!(match_key_owner("pk_auth", "pk_", &parties), None);
        assert_eq!(match_key_owner("pk_Au", "pk_", &parties), None);
        assert_eq!(
            match_key_owner("pk_A", "pk_", &parties),
            Some("A".to_string())
        );
        assert_eq!(
            match_key_owner("pk_B", "pk_", &parties),
            Some("Bob".to_string())
        );
        assert_eq!(
            match_key_owner("pk_Authenticator", "pk_", &parties),
            Some("Authenticator".to_string())
        );
        let ambig = vec!["Alice".to_string(), "Attacker".to_string()];
        assert_eq!(match_key_owner("pk_A", "pk_", &ambig), None);
    }

    #[test]
    fn rt_w5_09_symmetric_and_aead_arg_order_and_context_binding() {
        let src = r#"
level L1
protocol SymOrderTest
  threat active adversary (PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      k <-$ Bits(128)
      n <-$ Bits(128)
      m <-$ Bits(128)
      ad = "hdr"
      c_senc = senc(m, k)
      p_sdec = sdec(c_senc, k)
      c_enc2 = encrypt(k, m)
      p_dec2 = decrypt(k, c_enc2)
      c_aead3 = AEAD_Enc(k, n, m)
      c_aead4 = AEAD_Enc(k, n, ad, m)
      c_aead4_other = AEAD_Enc(k, n, "other", m)
      p_aead4 = AEAD_Dec(k, n, ad, c_aead4)
    Alice -> Bob: c_senc
"#;
        let ast = proofoven_syntax::parse(src).expect("parse SymOrderTest");
        let ir = proofoven_ir::lower_and_check(ast.clone()).ir;
        let model = lower_to_symbolic_model(&ast, &ir).expect("lower SymOrderTest");
        let find_bind = |name: &str| -> &SymTerm {
            model.roles[0]
                .steps
                .iter()
                .find_map(|s| match s {
                    RoleStep::Bind { var, term } if var == name => Some(term),
                    _ => None,
                })
                .unwrap_or_else(|| panic!("missing bind {name}"))
        };
        assert_eq!(
            find_bind("c_senc"),
            &SymTerm::Senc {
                msg: Box::new(SymTerm::Var("m".to_string())),
                key: Box::new(SymTerm::Var("ov_k".to_string())),
            }
        );
        assert_eq!(
            find_bind("p_sdec"),
            &SymTerm::Sdec {
                ct: Box::new(SymTerm::Var("c_senc".to_string())),
                key: Box::new(SymTerm::Var("ov_k".to_string())),
            }
        );
        assert_eq!(
            find_bind("c_enc2"),
            &SymTerm::Senc {
                msg: Box::new(SymTerm::Var("m".to_string())),
                key: Box::new(SymTerm::Var("ov_k".to_string())),
            }
        );
        assert_eq!(
            find_bind("p_dec2"),
            &SymTerm::Sdec {
                ct: Box::new(SymTerm::Var("c_enc2".to_string())),
                key: Box::new(SymTerm::Var("ov_k".to_string())),
            }
        );
        match find_bind("c_aead3") {
            SymTerm::Senc { msg, key } => {
                assert_eq!(msg.as_ref(), &SymTerm::Var("m".to_string()));
                assert!(matches!(key.as_ref(), SymTerm::Hmac { .. }));
            }
            other => panic!("expected contextual Senc for AEAD_Enc/3, got {other:?}"),
        }
        let k4 = match find_bind("c_aead4") {
            SymTerm::Senc { key, .. } => key.clone(),
            other => panic!("expected contextual Senc for AEAD_Enc/4, got {other:?}"),
        };
        let k4_other = match find_bind("c_aead4_other") {
            SymTerm::Senc { key, .. } => key.clone(),
            other => panic!("expected contextual Senc for AEAD_Enc/4, got {other:?}"),
        };
        assert_ne!(k4, k4_other, "different AAD must derive distinct key context");
        match find_bind("p_aead4") {
            SymTerm::Sdec { key, .. } => assert_eq!(key, &k4),
            other => panic!("expected contextual Sdec for AEAD_Dec/4, got {other:?}"),
        }
    }

    #[test]
    fn rt_w5_01_if_and_unlowered_verify_classified_unsupported() {
        let with_if = r#"
level L1
protocol IfProto
  threat active adversary (PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      x <-$ Bits(128)
      if x == x:
        y = x
    Alice -> Bob: x
"#;
        let ast = proofoven_syntax::parse(with_if).expect("parse IfProto");
        let ir = proofoven_ir::lower_and_check(ast.clone()).ir;
        let model = lower_to_symbolic_model(&ast, &ir).expect("lower IfProto");
        assert!(
            matches!(model.fragment, SymbolicFragment::Unsupported(_)),
            "RoleStep::If must be Unsupported, got {:?}",
            model.fragment
        );

        let with_verify = r#"
level L1
protocol VerifyProto
  threat active adversary (PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      x <-$ Bits(128)
      assert(x)
    Alice -> Bob: x
"#;
        let ast_v = proofoven_syntax::parse(with_verify).expect("parse VerifyProto");
        let ir_v = proofoven_ir::lower_and_check(ast_v.clone()).ir;
        let model_v = lower_to_symbolic_model(&ast_v, &ir_v).expect("lower VerifyProto");
        assert!(
            matches!(model_v.fragment, SymbolicFragment::Unsupported(_)),
            "unlowered RoleStep::Verify must be Unsupported, got {:?}",
            model_v.fragment
        );
    }
}

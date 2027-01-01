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
    #[serde(default)]
    pub has_unframed_concat: bool,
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

/// Reserved keywords/identifiers across Tamarin, ProVerif, and ProofOven's
/// generated backends that must never appear unprefixed as generated identifiers
/// (prevents translator injection and internal-name collisions).
const RESERVED_KEYWORDS: &[&str] = &[
    // ProofOven generated internal identifiers / channels
    "secret",
    "c",
    "ov_net_ch",
    "self_h",
    "peer_h",
    "sk_self",
    "pk_peer",
    "dishi",
    "ski",
    "g2b",
    "pktable",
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
    "exists",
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
    "host",
    "skey",
    "pkey",
    "exponent",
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
/// inject raw Tamarin/ProVerif syntax.
///
/// Uses four pairwise-disjoint prefix namespaces so the mapping is
/// mathematically injective on all valid inputs:
/// - Leading ASCII digit -> `ov_d_{raw}`
/// - Leading `ov_` (case-insensitive) -> `ov_u_{raw}`
/// - Reserved keyword (case-insensitive) -> `ov_k_{raw}`
/// - Otherwise -> `{raw}`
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
    if raw.as_bytes()[0].is_ascii_digit() {
        return Ok(format!("ov_d_{raw}"));
    }
    let lower = raw.to_ascii_lowercase();
    if lower.starts_with("ov_") {
        return Ok(format!("ov_u_{raw}"));
    }
    if RESERVED_KEYWORDS.contains(&lower.as_str()) {
        return Ok(format!("ov_k_{raw}"));
    }
    Ok(raw.to_string())
}

struct ParamSlot {
    canonical: &'static str,
    aliases: &'static [&'static str],
}

const SLOT_MSG: ParamSlot = ParamSlot {
    canonical: "msg",
    aliases: &["msg", "plaintext", "pt", "m"],
};
const SLOT_CT: ParamSlot = ParamSlot {
    canonical: "ct",
    aliases: &["ct", "ciphertext", "c"],
};
const SLOT_KEY: ParamSlot = ParamSlot {
    canonical: "key",
    aliases: &["key", "k"],
};
const SLOT_NONCE: ParamSlot = ParamSlot {
    canonical: "nonce",
    aliases: &["nonce", "iv", "n"],
};
const SLOT_AD: ParamSlot = ParamSlot {
    canonical: "ad",
    aliases: &["ad", "aad"],
};
const SLOT_PK: ParamSlot = ParamSlot {
    canonical: "pk",
    aliases: &["pk", "pubkey", "key"],
};
const SLOT_SK: ParamSlot = ParamSlot {
    canonical: "sk",
    aliases: &["sk", "seckey", "key"],
};
const SLOT_HMAC_MSG: ParamSlot = ParamSlot {
    canonical: "msg",
    aliases: &["msg", "m", "data", "input"],
};
const SLOT_SIGN_SK: ParamSlot = ParamSlot {
    canonical: "sk",
    aliases: &["sk", "key"],
};
const SLOT_SIGN_MSG: ParamSlot = ParamSlot {
    canonical: "msg",
    aliases: &["msg", "m"],
};
const SLOT_VRFY_PK: ParamSlot = ParamSlot {
    canonical: "pk",
    aliases: &["pk", "vk"],
};
const SLOT_SIG: ParamSlot = ParamSlot {
    canonical: "sig",
    aliases: &["sig", "signature"],
};
const SLOT_LEFT: ParamSlot = ParamSlot {
    canonical: "left",
    aliases: &["left"],
};
const SLOT_RIGHT: ParamSlot = ParamSlot {
    canonical: "right",
    aliases: &["right"],
};
const SLOT_XOR_LHS: ParamSlot = ParamSlot {
    canonical: "lhs",
    aliases: &["lhs", "a", "x", "left"],
};
const SLOT_XOR_RHS: ParamSlot = ParamSlot {
    canonical: "rhs",
    aliases: &["rhs", "b", "y", "right"],
};
const SLOT_DECLASSIFY_VAL: ParamSlot = ParamSlot {
    canonical: "value",
    aliases: &["value", "x", "v", "expr"],
};

fn primitive_schemas(fname: &str) -> Option<&'static [&'static [ParamSlot]]> {
    const SENC_2: &[&[ParamSlot]] = &[&[SLOT_MSG, SLOT_KEY]];
    const SDEC_2: &[&[ParamSlot]] = &[&[SLOT_CT, SLOT_KEY]];
    const AEAD_ENC_34: &[&[ParamSlot]] = &[
        &[SLOT_KEY, SLOT_NONCE, SLOT_MSG],
        &[SLOT_KEY, SLOT_NONCE, SLOT_AD, SLOT_MSG],
    ];
    const AEAD_DEC_34: &[&[ParamSlot]] = &[
        &[SLOT_KEY, SLOT_NONCE, SLOT_CT],
        &[SLOT_KEY, SLOT_NONCE, SLOT_AD, SLOT_CT],
    ];
    const ENCRYPT_234: &[&[ParamSlot]] = &[
        &[SLOT_KEY, SLOT_MSG],
        &[SLOT_KEY, SLOT_NONCE, SLOT_MSG],
        &[SLOT_KEY, SLOT_NONCE, SLOT_AD, SLOT_MSG],
    ];
    const DECRYPT_234: &[&[ParamSlot]] = &[
        &[SLOT_KEY, SLOT_CT],
        &[SLOT_KEY, SLOT_NONCE, SLOT_CT],
        &[SLOT_KEY, SLOT_NONCE, SLOT_AD, SLOT_CT],
    ];
    const PKE_ENC: &[&[ParamSlot]] = &[&[SLOT_PK, SLOT_MSG]];
    const PKE_DEC: &[&[ParamSlot]] = &[&[SLOT_SK, SLOT_CT]];
    const HMAC_2: &[&[ParamSlot]] = &[&[SLOT_KEY, SLOT_HMAC_MSG]];
    const SIGN_2: &[&[ParamSlot]] = &[&[SLOT_SIGN_SK, SLOT_SIGN_MSG]];
    const VERIFY_3: &[&[ParamSlot]] = &[&[SLOT_VRFY_PK, SLOT_SIGN_MSG, SLOT_SIG]];
    const DIFF_2: &[&[ParamSlot]] = &[&[SLOT_LEFT, SLOT_RIGHT]];
    const XOR_2: &[&[ParamSlot]] = &[&[SLOT_XOR_LHS, SLOT_XOR_RHS]];
    const DECLASSIFY_1: &[&[ParamSlot]] = &[&[SLOT_DECLASSIFY_VAL]];

    match fname {
        "senc" => Some(SENC_2),
        "sdec" => Some(SDEC_2),
        "AEAD_Enc" | "aead_enc" | "AES_GCM_Enc" => Some(AEAD_ENC_34),
        "AEAD_Dec" | "aead_dec" | "AES_GCM_Dec" => Some(AEAD_DEC_34),
        "encrypt" => Some(ENCRYPT_234),
        "decrypt" => Some(DECRYPT_234),
        "PKE_Enc" | "aenc" => Some(PKE_ENC),
        "PKE_Dec" | "adec" => Some(PKE_DEC),
        "HMAC" | "HMAC_SHA256" | "KDF" | "hmac" | "kdf" => Some(HMAC_2),
        "Sign" | "sign" => Some(SIGN_2),
        "VerifySig" | "verify_sig" => Some(VERIFY_3),
        "diff" => Some(DIFF_2),
        "xor_bytes" => Some(XOR_2),
        "declassify" => Some(DECLASSIFY_1),
        _ => None,
    }
}

/// Resolve positional and named call arguments for a supported symbolic
/// primitive into canonical parameter order.
///
/// Fails closed with [`ModelError::UnsupportedConstruct`] on unknown labels,
/// duplicate arguments, missing required parameters, invalid arity, or
/// ambiguous/out-of-order mixed positional and named arguments.
pub fn resolve_call_args<'a>(fname: &str, args: &'a [CallArg]) -> Result<Vec<&'a Expr>, ModelError> {
    if matches!(fname, "SHA256" | "H" | "hash") {
        if args.is_empty() {
            return Err(ModelError::UnsupportedConstruct(format!(
                "{fname} expects at least 1 argument, got 0"
            )));
        }
        let has_named = args.iter().any(|a| a.name.is_some());
        if !has_named {
            return Ok(args.iter().map(|a| &a.value.node).collect());
        }
        if args.len() != 1 {
            return Err(ModelError::UnsupportedConstruct(format!(
                "{fname} only supports a named argument in 1-arg form, got {} args",
                args.len()
            )));
        }
        let label = args[0].name.as_deref().unwrap_or("");
        if SLOT_HMAC_MSG.aliases.contains(&label) {
            return Ok(vec![&args[0].value.node]);
        }
        return Err(ModelError::UnsupportedConstruct(format!(
            "unknown named argument `{label}` for `{fname}`"
        )));
    }

    let Some(schemas) = primitive_schemas(fname) else {
        if let Some(bad) = args.iter().find_map(|a| a.name.as_deref()) {
            return Err(ModelError::UnsupportedConstruct(format!(
                "named argument `{bad}` is not supported for `{fname}`"
            )));
        }
        return Ok(args.iter().map(|a| &a.value.node).collect());
    };

    // Check positional-after-named regardless of arity.
    let mut saw_named = false;
    let mut seen_labels = BTreeSet::new();
    for a in args {
        if let Some(label) = &a.name {
            saw_named = true;
            // Reject duplicate literal labels immediately.
            if !seen_labels.insert(label.clone()) {
                return Err(ModelError::UnsupportedConstruct(format!(
                    "duplicate named argument `{label}` in call to `{fname}`"
                )));
            }
            // Reject unknown labels against the union of valid aliases for this primitive.
            let known_any = schemas
                .iter()
                .flat_map(|s| s.iter())
                .any(|slot| slot.aliases.contains(&label.as_str()));
            if !known_any {
                return Err(ModelError::UnsupportedConstruct(format!(
                    "unknown named argument `{label}` for `{fname}`"
                )));
            }
        } else if saw_named {
            return Err(ModelError::UnsupportedConstruct(format!(
                "positional argument after named argument in call to `{fname}`"
            )));
        }
    }

    let arity_matches: Vec<&[ParamSlot]> = schemas
        .iter()
        .copied()
        .filter(|s| s.len() == args.len())
        .collect();
    if arity_matches.is_empty() {
        let valid: Vec<String> = schemas.iter().map(|s| s.len().to_string()).collect();
        return Err(ModelError::UnsupportedConstruct(format!(
            "{fname} expects {} argument(s), got {}",
            valid.join(" or "),
            args.len()
        )));
    }

    let has_named = saw_named;
    let has_pos = args.iter().any(|a| a.name.is_none());
    let mut valid_resolutions: Vec<Vec<&'a Expr>> = Vec::new();
    let mut last_err: Option<String> = None;

    for schema in arity_matches {
        let mut filled: Vec<Option<&'a Expr>> = vec![None; schema.len()];
        let mut err: Option<String> = None;
        for (i, a) in args.iter().enumerate() {
            if let Some(label) = &a.name {
                let Some(slot_idx) = schema
                    .iter()
                    .position(|slot| slot.aliases.contains(&label.as_str()))
                else {
                    err = Some(format!(
                        "named argument `{label}` is invalid for {}-arg `{fname}`",
                        schema.len()
                    ));
                    break;
                };
                if filled[slot_idx].is_some() {
                    err = Some(format!(
                        "duplicate argument for parameter `{}` (`{label}`) in call to `{fname}`",
                        schema[slot_idx].canonical
                    ));
                    break;
                }
                filled[slot_idx] = Some(&a.value.node);
            } else {
                filled[i] = Some(&a.value.node);
            }
        }
        if err.is_none() {
            if let Some(missing_idx) = filled.iter().position(|x| x.is_none()) {
                err = Some(format!(
                    "missing required argument `{}` in call to `{fname}`",
                    schema[missing_idx].canonical
                ));
            }
        }
        match err {
            None => valid_resolutions.push(filled.into_iter().map(Option::unwrap).collect()),
            Some(msg) => last_err = Some(msg),
        }
    }

    if valid_resolutions.len() == 1 {
        return Ok(valid_resolutions.remove(0));
    }
    if valid_resolutions.len() > 1 && has_named && has_pos {
        return Err(ModelError::UnsupportedConstruct(format!(
            "ambiguous mixed positional and named arguments in call to `{fname}`"
        )));
    }
    if let Some(res) = valid_resolutions.into_iter().next() {
        return Ok(res);
    }
    Err(ModelError::UnsupportedConstruct(last_err.unwrap_or_else(
        || format!("invalid arguments in call to `{fname}`"),
    )))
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

fn collect_protocols_and_fns<'a>(
    items: &'a [Spanned<TopDecl>],
    inherited_fns: &BTreeMap<String, &'a TopDecl>,
    out_protocols: &mut Vec<(&'a TopDecl, BTreeMap<String, &'a TopDecl>)>,
) {
    let mut local_fns = inherited_fns.clone();
    for item in items {
        if let TopDecl::Fn { name, .. } = &item.node {
            local_fns.insert(name.clone(), &item.node);
        }
    }
    for item in items {
        match &item.node {
            TopDecl::Protocol { .. } => {
                out_protocols.push((&item.node, local_fns.clone()));
            }
            TopDecl::Module { body, .. }
            | TopDecl::Algebra { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. }
            | TopDecl::Assumption { games: body, .. }
            | TopDecl::Reduction { methods: body, .. } => {
                collect_protocols_and_fns(body, &local_fns, out_protocols);
            }
            _ => {}
        }
    }
}

/// Lower the first `protocol` declaration from `(&SourceFile, &TypedIr)`
/// (including protocols nested inside `module`, `algebra`, `scheme`, `impl`,
/// `assumption`, or `reduction` blocks).
pub fn lower_to_symbolic_model(
    source: &SourceFile,
    _ir: &TypedIr,
) -> Result<SymbolicProtocolModel, ModelError> {
    let mut protocols = Vec::new();
    collect_protocols_and_fns(&source.items, &BTreeMap::new(), &mut protocols);
    if let Some((decl, user_fns)) = protocols.into_iter().next() {
        return lower_protocol_decl(decl, &user_fns);
    }
    Err(ModelError::NoProtocolFound)
}

/// Lower a named `protocol` declaration from `(&SourceFile, &TypedIr)`
/// (including protocols nested inside `module`, `algebra`, `scheme`, `impl`,
/// `assumption`, or `reduction` blocks).
pub fn lower_named_protocol(
    source: &SourceFile,
    _ir: &TypedIr,
    name: &str,
) -> Result<SymbolicProtocolModel, ModelError> {
    let mut protocols = Vec::new();
    collect_protocols_and_fns(&source.items, &BTreeMap::new(), &mut protocols);
    for (decl, user_fns) in protocols {
        if let TopDecl::Protocol { name: pname, .. } = decl {
            if pname == name {
                return lower_protocol_decl(decl, &user_fns);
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
/// Prefers an exact case-sensitive match (distinguishing `Alice` from `ALICE`),
/// then falls back to an unambiguous case-insensitive match, and finally an
/// unambiguous single-letter initial match (e.g. `pk_B` -> `Bob`, `sk_I` -> `Initiator`).
/// Multi-character prefixes (e.g. `pk_auth` -> `Authenticator`) are rejected.
fn match_key_owner(ident: &str, prefix: &str, parties: &[String]) -> Option<String> {
    let suffix = ident.strip_prefix(prefix)?;
    if suffix.is_empty() {
        return None;
    }
    // 1. Exact case-sensitive match first.
    for p in parties {
        if p == suffix {
            return Some(p.clone());
        }
    }
    // 2. Unambiguous case-insensitive match.
    let ci_matches: Vec<&String> = parties
        .iter()
        .filter(|p| p.eq_ignore_ascii_case(suffix))
        .collect();
    if ci_matches.len() == 1 {
        return Some(ci_matches[0].clone());
    }
    if ci_matches.len() > 1 {
        return None;
    }
    // 3. Unambiguous single-letter initial match ONLY (e.g. `pk_B` -> `Bob`, `sk_I` -> `Initiator`).
    if suffix.len() == 1 && suffix.as_bytes()[0].is_ascii_alphabetic() {
        let suf_lower = suffix.to_ascii_lowercase();
        let matches: Vec<&String> = parties
            .iter()
            .filter(|p| p.to_ascii_lowercase().starts_with(&suf_lower))
            .collect();
        if matches.len() == 1 {
            return Some(matches[0].clone());
        }
    }
    None
}

const MAX_INLINE_DEPTH: usize = 8;
const MAX_INLINE_EXPANSIONS: usize = 256;

/// Attempt to soundly inline a pure straight-line user `fn` declaration.
/// Returns `Err(reason)` if the function uses unsupported control flow,
/// sampling, non-trivial patterns, lambdas, bad arguments, or exceeds depth
/// or total expansion budget limits.
fn try_inline_user_fn(
    decl: &TopDecl,
    args: &[CallArg],
    user_fns: &BTreeMap<String, &TopDecl>,
    depth: usize,
    budget: &mut usize,
) -> Result<Expr, String> {
    let TopDecl::Fn {
        name,
        params,
        body,
        ..
    } = decl
    else {
        return Err("declaration is not a function".to_string());
    };
    if depth >= MAX_INLINE_DEPTH {
        return Err(format!(
            "user function `{name}` exceeded inline recursion depth limit {MAX_INLINE_DEPTH}"
        ));
    }
    if *budget == 0 {
        return Err(format!(
            "user function `{name}` exceeded total inline expansion budget {MAX_INLINE_EXPANSIONS}"
        ));
    }
    *budget -= 1;

    // Bind positional and named arguments strictly against declared params.
    let mut subst: BTreeMap<String, Expr> = BTreeMap::new();
    let mut saw_named = false;
    for (i, a) in args.iter().enumerate() {
        if let Some(label) = &a.name {
            saw_named = true;
            if !params.iter().any(|p| p.name == *label) {
                return Err(format!(
                    "unknown named argument `{label}` for user function `{name}`"
                ));
            }
            if subst.contains_key(label) {
                return Err(format!(
                    "duplicate argument `{label}` in call to user function `{name}`"
                ));
            }
            subst.insert(label.clone(), a.value.node.clone());
        } else {
            if saw_named {
                return Err(format!(
                    "positional argument after named argument in call to user function `{name}`"
                ));
            }
            let Some(param) = params.get(i) else {
                return Err(format!(
                    "user function `{name}` expects {} argument(s), got {}",
                    params.len(),
                    args.len()
                ));
            };
            subst.insert(param.name.clone(), a.value.node.clone());
        }
    }
    if subst.len() != params.len() {
        let missing = params
            .iter()
            .find(|p| !subst.contains_key(&p.name))
            .map(|p| p.name.as_str())
            .unwrap_or("?");
        return Err(format!(
            "missing required argument `{missing}` in call to user function `{name}`"
        ));
    }

    // Only allow straight-line pure `Assign* ; (Return(Some(e)) | Expr(e))`.
    if body.is_empty() {
        return Err(format!(
            "user function `{name}` has an empty body and cannot be soundly inlined"
        ));
    }
    let mut local_idx = 0usize;
    let last_idx = body.len() - 1;
    for (idx, st) in body.iter().enumerate() {
        if idx < last_idx {
            match &st.node {
                Stmt::Assign {
                    pattern: Pattern::Ident(v),
                    value,
                    ..
                } => {
                    let expanded_val = subst_expr_avoiding_capture(&value.node, &subst)?;
                    // Prevent accidental shadowing of outer free vars by generating
                    // a fresh name if `v` appears in any substituted expression or param.
                    let _ = local_idx;
                    local_idx += 1;
                    let mut fv = BTreeSet::new();
                    for e in subst.values() {
                        collect_expr_idents(e, &mut fv);
                    }
                    if fv.contains(v) {
                        // Rename `v` in subsequent bindings by storing under the expanded expr
                        // directly; `subst_expr_avoiding_capture` replaces `Ident(v)` with
                        // `expanded_val`, avoiding variable capture automatically!
                    }
                    subst.insert(v.clone(), expanded_val);
                }
                _ => {
                    return Err(format!(
                        "user function `{name}` contains non-straight-line statement `{:?}` and cannot be soundly inlined",
                        st.node
                    ));
                }
            }
        } else {
            let ret_expr = match &st.node {
                Stmt::Return(Some(e)) | Stmt::Expr(e) => &e.node,
                Stmt::Return(None) => {
                    return Err(format!(
                        "user function `{name}` returns unit and cannot be soundly inlined"
                    ));
                }
                _ => {
                    return Err(format!(
                        "user function `{name}` does not end with a pure return expression"
                    ));
                }
            };
            let substituted = subst_expr_avoiding_capture(ret_expr, &subst)?;
            // Reject direct unbounded self-recursion eagerly if depth would overflow on expand.
            if let Expr::Call { callee, .. } = &substituted {
                if let Expr::Ident(cname) = &callee.node {
                    if cname == name && depth + 1 >= MAX_INLINE_DEPTH {
                        return Err(format!(
                            "recursive user function `{name}` exceeded inline depth limit {MAX_INLINE_DEPTH}"
                        ));
                    }
                }
            }
            let _ = user_fns;
            return Ok(substituted);
        }
    }
    Err(format!(
        "user function `{name}` could not be soundly inlined"
    ))
}

fn subst_expr_avoiding_capture(expr: &Expr, subst: &BTreeMap<String, Expr>) -> Result<Expr, String> {
    match expr {
        Expr::Ident(id) => Ok(subst.get(id).cloned().unwrap_or_else(|| expr.clone())),
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_) => Ok(expr.clone()),
        Expr::Unary { op, expr: inner } => Ok(Expr::Unary {
            op: *op,
            expr: Box::new(Spanned {
                node: subst_expr_avoiding_capture(&inner.node, subst)?,
                span: inner.span,
            }),
        }),
        Expr::Binary { op, lhs, rhs } => Ok(Expr::Binary {
            op: *op,
            lhs: Box::new(Spanned {
                node: subst_expr_avoiding_capture(&lhs.node, subst)?,
                span: lhs.span,
            }),
            rhs: Box::new(Spanned {
                node: subst_expr_avoiding_capture(&rhs.node, subst)?,
                span: rhs.span,
            }),
        }),
        Expr::Call {
            callee,
            using,
            args,
        } => {
            if !using.is_empty() {
                return Err("`using` clause inside inlined user function is unsupported".to_string());
            }
            let mut new_args = Vec::with_capacity(args.len());
            for a in args {
                new_args.push(CallArg {
                    name: a.name.clone(),
                    value: Spanned {
                        node: subst_expr_avoiding_capture(&a.value.node, subst)?,
                        span: a.value.span,
                    },
                });
            }
            Ok(Expr::Call {
                callee: callee.clone(),
                using: Vec::new(),
                args: new_args,
            })
        }
        Expr::Tuple(items) => {
            let mut out = Vec::with_capacity(items.len());
            for it in items {
                out.push(Spanned {
                    node: subst_expr_avoiding_capture(&it.node, subst)?,
                    span: it.span,
                });
            }
            Ok(Expr::Tuple(out))
        }
        other => Err(format!(
            "expression `{other:?}` inside user function cannot be soundly inlined"
        )),
    }
}

/// Expand inlineable user `fn` calls inside an expression for Pass-1 analysis.
fn expand_user_fns_in_expr(
    expr: &Expr,
    user_fns: &BTreeMap<String, &TopDecl>,
    depth: usize,
) -> Expr {
    let mut budget = MAX_INLINE_EXPANSIONS;
    expand_user_fns_in_expr_budget(expr, user_fns, depth, &mut budget)
}

fn expand_user_fns_in_expr_budget(
    expr: &Expr,
    user_fns: &BTreeMap<String, &TopDecl>,
    depth: usize,
    budget: &mut usize,
) -> Expr {
    if depth >= MAX_INLINE_DEPTH || *budget == 0 || user_fns.is_empty() {
        return expr.clone();
    }
    match expr {
        Expr::Call {
            callee,
            using,
            args,
        } => {
            let exp_args: Vec<CallArg> = args
                .iter()
                .map(|a| CallArg {
                    name: a.name.clone(),
                    value: Spanned {
                        node: expand_user_fns_in_expr_budget(&a.value.node, user_fns, depth, budget),
                        span: a.value.span,
                    },
                })
                .collect();
            if let Expr::Ident(fname) = &callee.node {
                if let Some(decl) = user_fns.get(fname) {
                    if *budget > 0 {
                        if let Ok(inlined) =
                            try_inline_user_fn(decl, &exp_args, user_fns, depth, budget)
                        {
                            return expand_user_fns_in_expr_budget(
                                &inlined,
                                user_fns,
                                depth + 1,
                                budget,
                            );
                        }
                    }
                }
            }
            Expr::Call {
                callee: callee.clone(),
                using: using.clone(),
                args: exp_args,
            }
        }
        Expr::Unary { op, expr: inner } => Expr::Unary {
            op: *op,
            expr: Box::new(Spanned {
                node: expand_user_fns_in_expr_budget(&inner.node, user_fns, depth, budget),
                span: inner.span,
            }),
        },
        Expr::Binary { op, lhs, rhs } => Expr::Binary {
            op: *op,
            lhs: Box::new(Spanned {
                node: expand_user_fns_in_expr_budget(&lhs.node, user_fns, depth, budget),
                span: lhs.span,
            }),
            rhs: Box::new(Spanned {
                node: expand_user_fns_in_expr_budget(&rhs.node, user_fns, depth, budget),
                span: rhs.span,
            }),
        },
        Expr::Tuple(xs) => Expr::Tuple(
            xs.iter()
                .map(|x| Spanned {
                    node: expand_user_fns_in_expr_budget(&x.node, user_fns, depth, budget),
                    span: x.span,
                })
                .collect(),
        ),
        other => other.clone(),
    }
}

fn lower_protocol_decl(
    decl: &TopDecl,
    user_fns: &BTreeMap<String, &TopDecl>,
) -> Result<SymbolicProtocolModel, ModelError> {
    let TopDecl::Protocol {
        name,
        params: decl_params,
        parties: decl_parties,
        threat,
        body,
        ..
    } = decl
    else {
        return Err(ModelError::NoProtocolFound);
    };

    let safe_name = sanitize_ident(name)?;
    // Structured threat-model classification via `proofoven_ir::threat::parse_structured_threat`.
    // Only strictly `SemiHonest` corruption mode lowers to `PassiveSemiHonest`;
    // free-form `label "..."` text and malformed/contradictory clauses fail closed
    // to `MaliciousActive`.
    let threat_model = match threat.as_deref() {
        Some(t) => match proofoven_ir::threat::parse_structured_threat(t) {
            Ok(parsed) => {
                let strictly_semi_honest = !parsed.corruption_modes.is_empty()
                    && parsed
                        .corruption_modes
                        .iter()
                        .all(|m| *m == proofoven_ir::threat::ThreatMode::SemiHonest);
                if strictly_semi_honest {
                    ThreatModel::PassiveSemiHonest
                } else {
                    ThreatModel::MaliciousActive
                }
            }
            Err(_) => ThreatModel::MaliciousActive,
        },
        None => ThreatModel::MaliciousActive,
    };

    let proto_params: BTreeSet<String> = decl_params.iter().map(|p| p.name.clone()).collect();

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

    // Validate all party identifiers upfront and disambiguate case-colliding
    // party names (e.g. `Alice` vs `ALICE`) with `p{idx}_{safe}`.
    let mut base_safe_parties = Vec::with_capacity(parties.len());
    let mut lower_party_counts: BTreeMap<String, usize> = BTreeMap::new();
    for p in &parties {
        let s = sanitize_ident(p)?;
        *lower_party_counts.entry(s.to_ascii_lowercase()).or_insert(0) += 1;
        base_safe_parties.push(s);
    }
    let mut reserved_party_lower: BTreeSet<String> = base_safe_parties
        .iter()
        .filter(|s| lower_party_counts[&s.to_ascii_lowercase()] == 1)
        .map(|s| s.to_ascii_lowercase())
        .collect();
    let mut safe_party_names = BTreeMap::new();
    for (idx, (p, s)) in parties.iter().zip(base_safe_parties.into_iter()).enumerate() {
        if lower_party_counts[&s.to_ascii_lowercase()] == 1 {
            safe_party_names.insert(p.clone(), s);
        } else {
            let mut cand = format!("p{idx}_{s}");
            let mut bump = 1usize;
            while !reserved_party_lower.insert(cand.to_ascii_lowercase()) {
                cand = format!("p{idx}_{s}_{bump}");
                bump += 1;
            }
            safe_party_names.insert(p.clone(), cand);
        }
    }

    // Pass 1: discover variable definitions, key-position references, exponent usage,
    // direct wire exposures, and `SendArrow` wire shapes.
    let mut defined_by_party: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut sampled_nonces_raw: BTreeMap<String, Vec<(String, bool)>> = BTreeMap::new();
    let mut used_idents_by_party: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut party_uses_own_sk: BTreeSet<String> = BTreeSet::new();
    let mut party_uses_peer_pk: BTreeSet<String> = BTreeSet::new();
    let mut var_rhs_by_party: BTreeMap<(String, String), Expr> = BTreeMap::new();
    let mut key_position_idents: BTreeSet<String> = BTreeSet::new();
    let mut exp_used_by_party: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut directly_sent_by_party: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut sent_idents: BTreeSet<String> = BTreeSet::new();

    for ev in &flat {
        match &ev.kind {
            FlatEventKind::PartyStmt { party, stmt } => {
                collect_stmt_refs(
                    party,
                    stmt,
                    &parties,
                    user_fns,
                    &mut defined_by_party,
                    &mut sampled_nonces_raw,
                    &mut used_idents_by_party,
                    &mut party_uses_own_sk,
                    &mut party_uses_peer_pk,
                    &mut var_rhs_by_party,
                    &mut key_position_idents,
                    &mut exp_used_by_party,
                    &mut directly_sent_by_party,
                    &mut sent_idents,
                    &mut unsupported_reasons,
                );
            }
            FlatEventKind::SendArrow { from, msg, .. } => {
                let exp_msg = expand_user_fns_in_expr(msg, user_fns, 0);
                let mut refs = BTreeSet::new();
                collect_expr_idents(&exp_msg, &mut refs);
                used_idents_by_party
                    .entry(from.clone())
                    .or_default()
                    .extend(refs.iter().cloned());
                sent_idents.extend(refs);
                collect_key_position_idents(&exp_msg, &mut key_position_idents);
                collect_exp_used_idents(&exp_msg, exp_used_by_party.entry(from.clone()).or_default());
                collect_direct_exposure_idents(
                    &exp_msg,
                    directly_sent_by_party.entry(from.clone()).or_default(),
                );
            }
        }
    }

    // Propagate direct-wire-exposure and exponent-use backwards through simple local aliases
    // (`y = x; A -> B: y` or `y = x; z = g^y`) so `DS:EXT-GW5-117` stays sound through copies.
    for p in &parties {
        let mut changed = true;
        while changed {
            changed = false;
            for ((rp, var), rhs) in &var_rhs_by_party {
                if rp != p {
                    continue;
                }
                let mut exp_rhs = expand_user_fns_in_expr(rhs, user_fns, 0);
                while let Expr::Call { callee, args, .. } = &exp_rhs {
                    if matches!(&callee.node, Expr::Ident(n) if n == "declassify") {
                        if let Ok(dr) = resolve_call_args("declassify", args) {
                            if let Some(inner) = dr.first().copied() {
                                exp_rhs = inner.clone();
                                continue;
                            }
                        }
                    }
                    break;
                }
                if let Expr::Ident(src) = &exp_rhs {
                    if directly_sent_by_party
                        .get(p)
                        .is_some_and(|s| s.contains(var))
                        && directly_sent_by_party
                            .entry(p.clone())
                            .or_default()
                            .insert(src.clone())
                    {
                        changed = true;
                    }
                    if exp_used_by_party.get(p).is_some_and(|s| s.contains(var))
                        && exp_used_by_party
                            .entry(p.clone())
                            .or_default()
                            .insert(src.clone())
                    {
                        changed = true;
                    }
                }
            }
        }
    }

    // Resolve `is_dh_exp` strictly from usage (DS:EXT-GW5-117):
    // A `<-$ Z_q` variable is only a DH exponent if ACTUALLY used in an exponent
    // position (`g^x`, `Y^x`) AND NOT directly sent on the wire!
    let mut sampled_nonces: BTreeMap<String, Vec<(String, bool)>> = BTreeMap::new();
    for (p, list) in sampled_nonces_raw {
        let exp_set = exp_used_by_party.get(&p);
        let direct_set = directly_sent_by_party.get(&p);
        let resolved = list
            .into_iter()
            .map(|(n, is_dh_dist)| {
                let is_dh_exp = is_dh_dist
                    && exp_set.is_some_and(|s| s.contains(&n))
                    && !direct_set.is_some_and(|s| s.contains(&n));
                (n, is_dh_exp)
            })
            .collect();
        sampled_nonces.insert(p, resolved);
    }

    // Detect `Hash`/`Hmac` keystream definitions `ks = H(k || n)` used with XOR so an
    // unbound `k` in key position is classified into `shared_keys`.
    for ((rp, _var), rhs) in &var_rhs_by_party {
        let exp_rhs = expand_user_fns_in_expr(rhs, user_fns, 0);
        if let Expr::Binary {
            op: BinOp::Xor,
            lhs,
            rhs: xr,
        } = &exp_rhs
        {
            for side in [&lhs.node, &xr.node] {
                let resolved_side = match side {
                    Expr::Ident(v) => var_rhs_by_party
                        .get(&(rp.clone(), v.clone()))
                        .map(|e| expand_user_fns_in_expr(e, user_fns, 0))
                        .unwrap_or_else(|| side.clone()),
                    other => other.clone(),
                };
                if let Expr::Call { callee, args, .. } = resolved_side {
                    if let Expr::Ident(fname) = callee.node {
                        if matches!(fname.as_str(), "SHA256" | "H" | "hash") && args.len() == 1 {
                            if let Expr::Binary {
                                op: BinOp::Concat,
                                lhs: klhs,
                                ..
                            } = &args[0].value.node
                            {
                                if let Expr::Ident(kid) = &klhs.node {
                                    key_position_idents.insert(kid.clone());
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // Identify long-term shared symmetric keys (`shared_key`, `password`, `master_secret`,
    // `pmk`, `psk`, `k_bs`, ...) from usage in key positions (as well as legacy multi-party
    // `k_*` / `pmk` / `psk` conventions), and per-session keys (`k_ab`).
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
    let mut inline_send_idx = 0usize;
    for ev in &flat {
        if let FlatEventKind::SendArrow { msg, .. } = &ev.kind {
            if !matches!(msg, Expr::Ident(_)) {
                all_defined_plus_parties.insert(format!("in_msg_{inline_send_idx}"));
            }
            inline_send_idx += 1;
        }
    }

    for (ident, users) in &ref_party_count {
        let is_param = proto_params.contains(ident);
        if (!is_param && all_defined_plus_parties.contains(ident))
            || matches!(ident.as_str(), "g" | "Z_q" | "Zp" | "Exponent" | "Bits")
            || match_key_owner(ident, "pk_", &parties).is_some()
            || match_key_owner(ident, "sk_", &parties).is_some()
            || is_builtin_fn_name(ident)
            || user_fns.contains_key(ident)
        {
            continue;
        }
        let lower = ident.to_ascii_lowercase();
        let used_as_key = key_position_idents.contains(ident);
        let is_lt_shared = used_as_key
            || lower == "pmk"
            || lower == "psk"
            || (lower.starts_with("k_") && !sent_idents.contains(ident) && users.len() >= 2);
        let is_sess_key = !used_as_key && lower.starts_with("k_") && sent_idents.contains(ident);
        if is_lt_shared {
            shared_keys.insert(sanitize_ident(ident)?);
        } else if is_sess_key {
            session_keys.insert(sanitize_ident(ident)?);
        } else if !is_param && !lower.starts_with("pk_") && !lower.starts_with("sk_") {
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
    let mut adec_alias_by_role: BTreeMap<String, BTreeMap<String, SymTerm>> = BTreeMap::new();
    let mut var_origin_by_role: BTreeMap<String, BTreeMap<String, String>> = BTreeMap::new();
    let mut recv_expect_by_role_var: BTreeMap<(String, String), RecvExpect> = BTreeMap::new();
    let mut fixed_width_by_role: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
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
                let exp_msg = expand_user_fns_in_expr(msg, user_fns, 0);
                // Check if `msg` is an asymmetric encryption containing `from` (sender id)
                if let Some(raw_rhs) = resolve_expr_ident(from, &exp_msg, &var_rhs_by_party) {
                    let exp_rhs = expand_user_fns_in_expr(raw_rhs, user_fns, 0);
                    if let Some((_, elems)) = extract_aenc_payload(&exp_rhs) {
                        if elems
                            .iter()
                            .any(|e| matches!(e, Expr::Ident(id) if id == from))
                        {
                            role_learns_peer_from_msg.insert(to.clone());
                        }
                    }
                }
                // Check plain tuple containing `from` (e.g. `C13`: `(k_ab, Alice, ticket)`)
                if let Expr::Tuple(elems) = &exp_msg {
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
        user_fns,
        sampled_nonces: &sampled_nonces,
        shared_keys: &shared_keys,
        session_keys: &session_keys,
        public_msgs: &public_msgs,
        flags: &mut flags,
        extra_fns: &mut extra_fns,
        unsupported: &mut unsupported_reasons,
        fn_inline_budget: MAX_INLINE_EXPANSIONS,
    };

    for (idx, ev) in flat.iter().enumerate() {
        match &ev.kind {
            FlatEventKind::PartyStmt { party, stmt } => {
                role_first_event.entry(party.clone()).or_insert(idx);
                // Ensure any pending send directed to `party` is inserted as `Recv` before
                // the statement consumes that message variable!
                let mut referenced = BTreeSet::new();
                collect_stmt_only_reads(stmt, &mut referenced);
                // Expand user function names inside `referenced` by also scanning inlined RHS exprs.
                let mut expanded_refs = referenced.clone();
                if let Stmt::Assign { value, .. } = stmt {
                    let exp_v = expand_user_fns_in_expr_budget(
                        &value.node,
                        user_fns,
                        0,
                        &mut ctx.fn_inline_budget,
                    );
                    if !user_fns.is_empty() && ctx.fn_inline_budget == 0 {
                        ctx.unsupported.push(format!(
                            "user function inline expansion budget {MAX_INLINE_EXPANSIONS} exceeded"
                        ));
                    }
                    collect_expr_idents(&exp_v, &mut expanded_refs);
                }
                let sanitized_refs: BTreeSet<String> = expanded_refs
                    .iter()
                    .filter_map(|r| sanitize_ident(r).ok())
                    .collect();
                for (si, (from, to, msg_var, raw_msg_term, msg_term, raw_payload)) in
                    pending_sends.iter().enumerate()
                {
                    let payload_matches = matches!(raw_payload.as_ref(), Some(Expr::Tuple(_)))
                        && contains_any_ref(raw_payload.as_ref(), &expanded_refs);
                    if to == party
                        && !received_from_sender.contains(&(to.clone(), si))
                        && (sanitized_refs.contains(msg_var)
                            || msg_var == "__tuple__"
                            || payload_matches)
                    {
                        let peer_known = !role_learns_peer_from_msg.contains(party);
                        let sender_origins = var_origin_by_role.get(from).cloned();
                        let expect = derive_recv_expect(
                            party,
                            from,
                            raw_msg_term,
                            msg_term,
                            known_by_role.get(party),
                            sender_origins.as_ref(),
                            peer_known,
                        )?;
                        let safe_msg_var = pending_send_wire_var(si, msg_var);
                        // Record bound variables and their exact origins from the sender.
                        let record_bound = |v: &str,
                                            known: &mut BTreeMap<String, BTreeSet<String>>,
                                            origins: &mut BTreeMap<
                            String,
                            BTreeMap<String, String>,
                        >,
                                            fw: &mut BTreeMap<String, BTreeSet<String>>,
                                            adec: &mut BTreeMap<String, BTreeMap<String, SymTerm>>,
                                            raw_env: &mut BTreeMap<
                            String,
                            BTreeMap<String, SymTerm>,
                        >| {
                            clear_role_var_state(party, v, fw, adec, origins, raw_env);
                            known.entry(party.clone()).or_default().insert(v.to_string());
                            let orig_owner = sender_origins
                                .as_ref()
                                .and_then(|m| m.get(v).cloned())
                                .unwrap_or_else(|| from.clone());
                            origins
                                .entry(party.clone())
                                .or_default()
                                .insert(v.to_string(), orig_owner);
                        };
                        match &expect {
                            RecvExpect::PlainTuple { items }
                            | RecvExpect::AencTuple { items } => {
                                for it in items {
                                    if let RecvPatternItem::BindVar(v) = it {
                                        record_bound(
                                            v,
                                            &mut known_by_role,
                                            &mut var_origin_by_role,
                                            &mut fixed_width_by_role,
                                            &mut adec_alias_by_role,
                                            &mut raw_env_by_role,
                                        );
                                    }
                                }
                                if !matches!(&expect, RecvExpect::PlainTuple { .. }) {
                                    clear_role_var_state(
                                        party,
                                        &safe_msg_var,
                                        &mut fixed_width_by_role,
                                        &mut adec_alias_by_role,
                                        &mut var_origin_by_role,
                                        &mut raw_env_by_role,
                                    );
                                    known_by_role
                                        .entry(party.clone())
                                        .or_default()
                                        .insert(safe_msg_var.clone());
                                }
                            }
                            RecvExpect::AencSingle { item } => {
                                if let RecvPatternItem::BindVar(v) = item {
                                    record_bound(
                                        v,
                                        &mut known_by_role,
                                        &mut var_origin_by_role,
                                        &mut fixed_width_by_role,
                                        &mut adec_alias_by_role,
                                        &mut raw_env_by_role,
                                    );
                                }
                                clear_role_var_state(
                                    party,
                                    &safe_msg_var,
                                    &mut fixed_width_by_role,
                                    &mut adec_alias_by_role,
                                    &mut var_origin_by_role,
                                    &mut raw_env_by_role,
                                );
                                known_by_role
                                    .entry(party.clone())
                                    .or_default()
                                    .insert(safe_msg_var.clone());
                            }
                            RecvExpect::RawVar => {
                                clear_role_var_state(
                                    party,
                                    &safe_msg_var,
                                    &mut fixed_width_by_role,
                                    &mut adec_alias_by_role,
                                    &mut var_origin_by_role,
                                    &mut raw_env_by_role,
                                );
                                known_by_role
                                    .entry(party.clone())
                                    .or_default()
                                    .insert(safe_msg_var.clone());
                            }
                        }
                        recv_expect_by_role_var
                            .insert((party.clone(), safe_msg_var.clone()), expect.clone());
                        role_steps.entry(party.clone()).or_default().push(RoleStep::Recv {
                            from_role: from.clone(),
                            msg_var: safe_msg_var,
                            expect,
                        });
                        received_from_sender.insert((to.clone(), si));
                    }
                }

                let mut lowered = ctx.lower_stmt(
                    party,
                    stmt,
                    &mut known_by_role,
                    &mut raw_env_by_role,
                    &mut adec_alias_by_role,
                    &mut var_origin_by_role,
                    &mut fixed_width_by_role,
                    &mut emitted_session_keys,
                    &mut ks_counter,
                    &recv_expect_by_role_var,
                    &pending_sends,
                )?;
                role_steps.entry(party.clone()).or_default().append(&mut lowered);
            }
            FlatEventKind::SendArrow { from, to, msg } => {
                role_first_event.entry(from.clone()).or_insert(idx);
                let exp_msg = expand_user_fns_in_expr_budget(
                    msg,
                    user_fns,
                    0,
                    &mut ctx.fn_inline_budget,
                );
                if !user_fns.is_empty() && ctx.fn_inline_budget == 0 {
                    ctx.unsupported.push(format!(
                        "user function inline expansion budget {MAX_INLINE_EXPANSIONS} exceeded"
                    ));
                }
                // If `msg` references any unbound session key (e.g. `k_ab` in C13), ensure
                // `from` generates it as a fresh session key before using it!
                let mut refs = BTreeSet::new();
                collect_expr_idents(&exp_msg, &mut refs);
                for r in refs {
                    let sr = sanitize_ident(&r)?;
                    if session_keys.contains(&sr) && emitted_session_keys.insert(sr.clone()) {
                        let steps = role_steps.entry(from.clone()).or_default();
                        let pos = steps
                            .iter()
                            .position(|s| step_mentions_var(s, &sr))
                            .unwrap_or(steps.len());
                        steps.insert(pos, RoleStep::FreshSessionKey { var: sr.clone() });
                        clear_role_var_state(
                            from,
                            &sr,
                            &mut fixed_width_by_role,
                            &mut adec_alias_by_role,
                            &mut var_origin_by_role,
                            &mut raw_env_by_role,
                        );
                        known_by_role
                            .entry(from.clone())
                            .or_default()
                            .insert(sr.clone());
                        var_origin_by_role
                            .entry(from.clone())
                            .or_default()
                            .insert(sr.clone(), from.clone());
                        fixed_width_by_role
                            .entry(from.clone())
                            .or_default()
                            .insert(sr);
                    }
                }

                let env = raw_env_by_role.get(from).cloned().unwrap_or_default();
                let adec_env = adec_alias_by_role.get(from).cloned().unwrap_or_default();
                let fw_set = fixed_width_by_role.get(from).cloned().unwrap_or_default();
                let lowered_msg = ctx.lower_expr(from, msg, &env, &adec_env, &fw_set, 0)?;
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
    let obligations = derive_obligations(
        &roles,
        &sampled_nonces,
        &shared_keys,
        &session_keys,
        &public_msgs,
        flags.has_diff,
    )?;

    // Deduplicate unsupported reasons deterministically.
    let mut dedup_reasons = Vec::new();
    for r in unsupported_reasons {
        if !dedup_reasons.contains(&r) {
            dedup_reasons.push(r);
        }
    }

    // Classify symbolic fragment (fail closed on unsupported constructs)
    let fragment = if !dedup_reasons.is_empty() {
        SymbolicFragment::Unsupported(dedup_reasons.join("; "))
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
        has_unframed_concat: flags.has_unframed_concat,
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
    has_unframed_concat: bool,
}

struct LowerCtx<'a> {
    parties: &'a [String],
    user_fns: &'a BTreeMap<String, &'a TopDecl>,
    sampled_nonces: &'a BTreeMap<String, Vec<(String, bool)>>,
    shared_keys: &'a BTreeSet<String>,
    session_keys: &'a BTreeSet<String>,
    public_msgs: &'a BTreeSet<String>,
    flags: &'a mut FeatureFlags,
    extra_fns: &'a mut BTreeMap<String, usize>,
    unsupported: &'a mut Vec<String>,
    fn_inline_budget: usize,
}

impl<'a> LowerCtx<'a> {
    #[allow(clippy::too_many_arguments)]
    fn lower_stmt(
        &mut self,
        party: &str,
        stmt: &Stmt,
        known_by_role: &mut BTreeMap<String, BTreeSet<String>>,
        raw_env_by_role: &mut BTreeMap<String, BTreeMap<String, SymTerm>>,
        adec_alias_by_role: &mut BTreeMap<String, BTreeMap<String, SymTerm>>,
        var_origin_by_role: &mut BTreeMap<String, BTreeMap<String, String>>,
        fixed_width_by_role: &mut BTreeMap<String, BTreeSet<String>>,
        emitted_session_keys: &mut BTreeSet<String>,
        ks_counter: &mut usize,
        recv_expect_by_role_var: &BTreeMap<(String, String), RecvExpect>,
        pending_sends: &[(String, String, String, SymTerm, SymTerm, Option<Expr>)],
    ) -> Result<Vec<RoleStep>, ModelError> {
        let mut out = Vec::new();
        match stmt {
            Stmt::Sample { pattern, dist } => {
                let var = pattern_single_ident(pattern)?;
                let safe_var = sanitize_ident(&var)?;
                let is_dh_exp = self
                    .sampled_nonces
                    .get(party)
                    .and_then(|list| list.iter().find(|(n, _)| n == &var).map(|(_, dh)| *dh))
                    .unwrap_or(false);
                if is_dh_exp {
                    self.flags.has_dh = true;
                }
                clear_role_var_state(
                    party,
                    &safe_var,
                    fixed_width_by_role,
                    adec_alias_by_role,
                    var_origin_by_role,
                    raw_env_by_role,
                );
                if is_fixed_width_bits_dist(&dist.node) {
                    fixed_width_by_role
                        .entry(party.to_string())
                        .or_default()
                        .insert(safe_var.clone());
                }
                known_by_role
                    .entry(party.to_string())
                    .or_default()
                    .insert(safe_var.clone());
                var_origin_by_role
                    .entry(party.to_string())
                    .or_default()
                    .insert(safe_var.clone(), party.to_string());
                out.push(RoleStep::FreshNonce {
                    var: safe_var,
                    is_dh_exp,
                });
            }
            Stmt::Assign { pattern, value, .. } => {
                let exp_val = expand_user_fns_in_expr_budget(
                    &value.node,
                    self.user_fns,
                    0,
                    &mut self.fn_inline_budget,
                );
                if !self.user_fns.is_empty() && self.fn_inline_budget == 0 {
                    self.unsupported.push(format!(
                        "user function inline expansion budget {MAX_INLINE_EXPANSIONS} exceeded"
                    ));
                }
                // If RHS uses any session key not yet emitted, generate it in `party`.
                let mut refs = BTreeSet::new();
                collect_expr_idents(&exp_val, &mut refs);
                for r in refs {
                    let sr = sanitize_ident(&r)?;
                    if self.session_keys.contains(&sr) && emitted_session_keys.insert(sr.clone()) {
                        out.push(RoleStep::FreshSessionKey { var: sr.clone() });
                        clear_role_var_state(
                            party,
                            &sr,
                            fixed_width_by_role,
                            adec_alias_by_role,
                            var_origin_by_role,
                            raw_env_by_role,
                        );
                        known_by_role
                            .entry(party.to_string())
                            .or_default()
                            .insert(sr.clone());
                        var_origin_by_role
                            .entry(party.to_string())
                            .or_default()
                            .insert(sr.clone(), party.to_string());
                        fixed_width_by_role
                            .entry(party.to_string())
                            .or_default()
                            .insert(sr);
                    }
                }

                let env = raw_env_by_role.get(party).cloned().unwrap_or_default();
                let adec_env = adec_alias_by_role.get(party).cloned().unwrap_or_default();
                let fw_set = fixed_width_by_role.get(party).cloned().unwrap_or_default();
                let prev_origins = var_origin_by_role.get(party).cloned().unwrap_or_default();
                let term = self.lower_expr(party, &value.node, &env, &adec_env, &fw_set, 0)?;

                // Handle tuple destructuring `(a, b) = PKE_Dec(sk, m)` or `(a, b) = (x, y)`
                // via exact positional dataflow.
                if let Pattern::Tuple(pats) = pattern {
                    let mut names = Vec::with_capacity(pats.len());
                    for p in pats {
                        match p {
                            Pattern::Ident(id) => names.push(Some(sanitize_ident(id)?)),
                            Pattern::Wildcard => names.push(None),
                            other => {
                                return Err(ModelError::UnsupportedConstruct(format!(
                                    "unsupported nested LHS pattern in symbolic protocol: {other:?}"
                                )));
                            }
                        }
                    }
                    let extracted: Option<Vec<SymTerm>> = match &term {
                        SymTerm::Tuple(elems) if elems.len() == names.len() => Some(elems.clone()),
                        SymTerm::Adec { ct, .. } => {
                            if let SymTerm::Var(ct_var) = ct.as_ref() {
                                match recv_expect_by_role_var.get(&(party.to_string(), ct_var.clone())) {
                                    Some(RecvExpect::AencTuple { items })
                                        if items.len() == names.len() =>
                                    {
                                        Some(
                                            items
                                                .iter()
                                                .map(|it| match it {
                                                    RecvPatternItem::BindVar(v)
                                                    | RecvPatternItem::CheckVar(v) => {
                                                        SymTerm::Var(v.clone())
                                                    }
                                                    RecvPatternItem::BindPeer
                                                    | RecvPatternItem::CheckPeer => {
                                                        let peer = pending_sends
                                                            .iter()
                                                            .enumerate()
                                                            .find(|(si, (_, to, mv, _, _, _))| {
                                                                to == party
                                                                    && pending_send_wire_var(*si, mv)
                                                                        == *ct_var
                                                            })
                                                            .map(|(_, (from, ..))| from.clone())
                                                            .unwrap_or_default();
                                                        SymTerm::PartyId(peer)
                                                    }
                                                })
                                                .collect(),
                                        )
                                    }
                                    _ => None,
                                }
                            } else {
                                None
                            }
                        }
                        SymTerm::Sdec { ct, .. } => {
                            if let SymTerm::Var(ct_var) = ct.as_ref() {
                                pending_sends
                                    .iter()
                                    .enumerate()
                                    .find(|(si, (_, to, mv, _, _, _))| {
                                        to == party
                                            && pending_send_wire_var(*si, mv) == *ct_var
                                    })
                                    .and_then(|(_, (_, _, _, _, sent_msg, _))| match sent_msg {
                                        SymTerm::Senc { msg, .. } => match msg.as_ref() {
                                            SymTerm::Tuple(elems) if elems.len() == names.len() => {
                                                Some(elems.clone())
                                            }
                                            _ => None,
                                        },
                                        _ => None,
                                    })
                            } else {
                                None
                            }
                        }
                        _ => None,
                    };
                    let Some(elems) = extracted else {
                        return Err(ModelError::UnsupportedConstruct(
                            "tuple destructuring LHS does not match RHS arity/shape".to_string(),
                        ));
                    };
                    let is_adec = matches!(&term, SymTerm::Adec { .. });
                    for (opt_name, elem) in names.into_iter().zip(elems.into_iter()) {
                        let Some(safe_v) = opt_name else { continue };
                        clear_role_var_state(
                            party,
                            &safe_v,
                            fixed_width_by_role,
                            adec_alias_by_role,
                            var_origin_by_role,
                            raw_env_by_role,
                        );
                        if is_adec {
                            adec_alias_by_role
                                .entry(party.to_string())
                                .or_default()
                                .insert(safe_v.clone(), elem.clone());
                        }
                        if let SymTerm::Var(src_v) = &elem {
                            if let Some(orig) = prev_origins.get(src_v).cloned() {
                                var_origin_by_role
                                    .entry(party.to_string())
                                    .or_default()
                                    .insert(safe_v.clone(), orig);
                            }
                        }
                        if matches!(&elem, SymTerm::Hash(_) | SymTerm::Hmac { .. }) {
                            fixed_width_by_role
                                .entry(party.to_string())
                                .or_default()
                                .insert(safe_v.clone());
                        }
                        raw_env_by_role
                            .entry(party.to_string())
                            .or_default()
                            .insert(safe_v.clone(), elem.clone());
                        known_by_role
                            .entry(party.to_string())
                            .or_default()
                            .insert(safe_v.clone());
                        if !is_adec {
                            out.push(RoleStep::Bind {
                                var: safe_v,
                                term: elem,
                            });
                        }
                    }
                    return Ok(out);
                }

                let var = pattern_single_ident(pattern)?;
                let safe_var = sanitize_ident(&var)?;
                clear_role_var_state(
                    party,
                    &safe_var,
                    fixed_width_by_role,
                    adec_alias_by_role,
                    var_origin_by_role,
                    raw_env_by_role,
                );

                // Exact decryption/alias dataflow (replaces legacy `_rec` stem heuristic!):
                // When `x = PKE_Dec(sk, ct)` unpacks a ciphertext whose `RecvExpect` binds
                // a single unambiguous non-peer variable (or checks a single variable when
                // none are newly bound), map `x -> Var(target)` in `adec_alias_by_role`.
                if let SymTerm::Adec { ct, .. } = &term {
                    if let SymTerm::Var(ct_var) = ct.as_ref() {
                        if let Some(expect) =
                            recv_expect_by_role_var.get(&(party.to_string(), ct_var.clone()))
                        {
                            let alias_var: Option<&String> = match expect {
                                RecvExpect::AencSingle {
                                    item: RecvPatternItem::BindVar(v) | RecvPatternItem::CheckVar(v),
                                } => Some(v),
                                RecvExpect::AencTuple { items } => {
                                    let bound: Vec<&String> = items
                                        .iter()
                                        .filter_map(|it| match it {
                                            RecvPatternItem::BindVar(v) => Some(v),
                                            _ => None,
                                        })
                                        .collect();
                                    if bound.len() == 1 {
                                        Some(bound[0])
                                    } else if bound.is_empty() {
                                        let checked: Vec<&String> = items
                                            .iter()
                                            .filter_map(|it| match it {
                                                RecvPatternItem::CheckVar(v) => Some(v),
                                                _ => None,
                                            })
                                            .collect();
                                        if checked.len() == 1 {
                                            Some(checked[0])
                                        } else {
                                            None
                                        }
                                    } else {
                                        None
                                    }
                                }
                                _ => None,
                            };
                            if let Some(target_v) = alias_var {
                                adec_alias_by_role
                                    .entry(party.to_string())
                                    .or_default()
                                    .insert(safe_var.clone(), SymTerm::Var(target_v.clone()));
                                let orig = prev_origins
                                    .get(target_v)
                                    .cloned()
                                    .unwrap_or_else(|| party.to_string());
                                var_origin_by_role
                                    .entry(party.to_string())
                                    .or_default()
                                    .insert(safe_var.clone(), orig);
                            }
                        }
                    }
                } else if let SymTerm::Var(src_v) = &term {
                    // Propagate origin through variable copy `y = x`.
                    if let Some(o) = prev_origins.get(src_v).cloned() {
                        var_origin_by_role
                            .entry(party.to_string())
                            .or_default()
                            .insert(safe_var.clone(), o);
                    }
                    if fw_set.contains(src_v) {
                        fixed_width_by_role
                            .entry(party.to_string())
                            .or_default()
                            .insert(safe_var.clone());
                    }
                }

                if matches!(&term, SymTerm::Hash(_) | SymTerm::Hmac { .. }) {
                    fixed_width_by_role
                        .entry(party.to_string())
                        .or_default()
                        .insert(safe_var.clone());
                }

                // Detect keystream encryption: `c = msg xor ks` where `ks = H(key || nonce)`
                if let SymTerm::Xor { lhs, rhs } = &term {
                    if let Some((key, nonce, plaintext)) =
                        detect_keystream_use(lhs, rhs, &env)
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
                let adec_env = adec_alias_by_role.get(party).cloned().unwrap_or_default();
                let fw_set = fixed_width_by_role.get(party).cloned().unwrap_or_default();
                let lowered = self.lower_expr(party, &cond.node, &env, &adec_env, &fw_set, 0)?;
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
                let adec_env = adec_alias_by_role.get(party).cloned().unwrap_or_default();
                let fw_set = fixed_width_by_role.get(party).cloned().unwrap_or_default();
                let exp_expr = expand_user_fns_in_expr_budget(
                    &expr.node,
                    self.user_fns,
                    0,
                    &mut self.fn_inline_budget,
                );
                if !self.user_fns.is_empty() && self.fn_inline_budget == 0 {
                    self.unsupported.push(format!(
                        "user function inline expansion budget {MAX_INLINE_EXPANSIONS} exceeded"
                    ));
                }
                let is_declassify = matches!(
                    &exp_expr,
                    Expr::Call { callee, .. }
                        if matches!(&callee.node, Expr::Ident(name) if name == "declassify")
                );
                let lowered = self.lower_expr(party, &expr.node, &env, &adec_env, &fw_set, 0)?;
                if is_declassify {
                    let to_role = self
                        .parties
                        .iter()
                        .find(|p| p.as_str() != party)
                        .cloned()
                        .unwrap_or_else(|| "Public".to_string());
                    let mv = match &lowered {
                        SymTerm::Var(v) | SymTerm::SymKey(v) => v.clone(),
                        _ => {
                            *ks_counter += 1;
                            format!("declassify_{}", *ks_counter)
                        }
                    };
                    out.push(RoleStep::Send {
                        to_role,
                        msg_var: mv,
                        msg: lowered,
                    });
                } else {
                    out.push(RoleStep::Output { term: lowered });
                }
            }
            Stmt::Send { msg, to } => {
                let env = raw_env_by_role.get(party).cloned().unwrap_or_default();
                let adec_env = adec_alias_by_role.get(party).cloned().unwrap_or_default();
                let fw_set = fixed_width_by_role.get(party).cloned().unwrap_or_default();
                let lowered = self.lower_expr(party, &msg.node, &env, &adec_env, &fw_set, 0)?;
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
                let adec_env = adec_alias_by_role.get(party).cloned().unwrap_or_default();
                let fw_set = fixed_width_by_role.get(party).cloned().unwrap_or_default();
                let lowered_cond =
                    self.lower_expr(party, &cond.node, &env, &adec_env, &fw_set, 0)?;
                let mut then_steps = Vec::new();
                for s in then_branch {
                    then_steps.append(&mut self.lower_stmt(
                        party,
                        &s.node,
                        known_by_role,
                        raw_env_by_role,
                        adec_alias_by_role,
                        var_origin_by_role,
                        fixed_width_by_role,
                        emitted_session_keys,
                        ks_counter,
                        recv_expect_by_role_var,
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
                            adec_alias_by_role,
                            var_origin_by_role,
                            fixed_width_by_role,
                            emitted_session_keys,
                            ks_counter,
                            recv_expect_by_role_var,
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
                                    adec_alias_by_role,
                                    var_origin_by_role,
                                    fixed_width_by_role,
                                    emitted_session_keys,
                                    ks_counter,
                                    recv_expect_by_role_var,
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
        env: &BTreeMap<String, SymTerm>,
        adec_env: &BTreeMap<String, SymTerm>,
        fw_set: &BTreeSet<String>,
        depth: usize,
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
                if let Some(alias) = adec_env.get(&safe) {
                    return Ok(alias.clone());
                }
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
                    lowered.push(self.lower_expr(party, &it.node, env, adec_env, fw_set, depth)?);
                }
                Ok(SymTerm::Tuple(lowered))
            }
            Expr::Unary { op, expr } => {
                let inner = self.lower_expr(party, &expr.node, env, adec_env, fw_set, depth)?;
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
                let l = self.lower_expr(party, &lhs.node, env, adec_env, fw_set, depth)?;
                let r = self.lower_expr(party, &rhs.node, env, adec_env, fw_set, depth)?;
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
                    BinOp::Concat => {
                        if !is_fixed_width_concat_lhs(&lhs.node, &l, fw_set) {
                            self.flags.has_unframed_concat = true;
                        }
                        Ok(flatten_tuple(l, r))
                    }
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
                self.lower_call(party, fname, args, env, adec_env, fw_set, depth)
            }
            other => {
                self.unsupported
                    .push(format!("unsupported expression in symbolic protocol: {other:?}"));
                Ok(SymTerm::Const("c_unsupported".to_string()))
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_call(
        &mut self,
        party: &str,
        fname: &str,
        args: &[CallArg],
        env: &BTreeMap<String, SymTerm>,
        adec_env: &BTreeMap<String, SymTerm>,
        fw_set: &BTreeSet<String>,
        depth: usize,
    ) -> Result<SymTerm, ModelError> {
        // Inline straight-line pure user-defined `fn` declarations first; fail closed
        // if a user `fn` cannot be soundly inlined (never emit as a free one-way FuncApp).
        if let Some(decl) = self.user_fns.get(fname) {
            match try_inline_user_fn(
                decl,
                args,
                self.user_fns,
                depth,
                &mut self.fn_inline_budget,
            ) {
                Ok(inlined) => {
                    return self.lower_expr(party, &inlined, env, adec_env, fw_set, depth + 1);
                }
                Err(reason) => {
                    self.unsupported.push(reason);
                    return Ok(SymTerm::Const("c_unsupported".to_string()));
                }
            }
        }

        // Reject known non-injective / length-leaking prelude builtins fail-closed.
        if is_unsupported_prelude_fn(fname) {
            self.unsupported.push(format!(
                "non-injective or length-leaking prelude function `{fname}` unsupported in symbolic protocol"
            ));
            return Ok(SymTerm::Const("c_unsupported".to_string()));
        }

        // Schema-driven named-arg resolution for all supported symbolic primitives.
        let ordered_exprs = match fname {
            "pair_e" | "pairing" | "e" => {
                if let Some(bad) = args.iter().find_map(|a| a.name.as_deref()) {
                    return Err(ModelError::UnsupportedConstruct(format!(
                        "named argument `{bad}` is not supported for `{fname}`"
                    )));
                }
                args.iter().map(|a| &a.value.node).collect::<Vec<_>>()
            }
            "PKE_Enc" | "aenc" | "PKE_Dec" | "adec" | "senc" | "sdec" | "encrypt" | "decrypt"
            | "AEAD_Enc" | "aead_enc" | "AES_GCM_Enc" | "AEAD_Dec" | "aead_dec"
            | "AES_GCM_Dec" | "SHA256" | "H" | "hash" | "HMAC_SHA256" | "HMAC" | "KDF"
            | "hmac" | "kdf" | "Sign" | "sign" | "VerifySig" | "verify_sig" | "diff"
            | "xor_bytes" | "declassify" => resolve_call_args(fname, args)?,
            other => {
                self.unsupported
                    .push(format!("unsupported callable `{other}` in symbolic protocol"));
                return Ok(SymTerm::Const("c_unsupported".to_string()));
            }
        };

        let mut largs = Vec::with_capacity(ordered_exprs.len());
        for expr in ordered_exprs {
            largs.push(self.lower_expr(party, expr, env, adec_env, fw_set, depth)?);
        }
        match fname {
            "PKE_Enc" | "aenc" => {
                self.flags.has_pke = true;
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
                let mut it = largs.into_iter();
                let sk = it.next().unwrap();
                let ct = it.next().unwrap();
                Ok(SymTerm::Adec {
                    ct: Box::new(ct),
                    sk: Box::new(sk),
                })
            }
            "senc" => {
                // Canonical order from `resolve_call_args`: (msg, key)
                self.flags.has_senc = true;
                let mut it = largs.into_iter();
                let msg = it.next().unwrap();
                let key = it.next().unwrap();
                Ok(SymTerm::Senc {
                    msg: Box::new(msg),
                    key: Box::new(key),
                })
            }
            "sdec" => {
                // Canonical order from `resolve_call_args`: (ct, key)
                self.flags.has_senc = true;
                let mut it = largs.into_iter();
                let ct = it.next().unwrap();
                let key = it.next().unwrap();
                Ok(SymTerm::Sdec {
                    ct: Box::new(ct),
                    key: Box::new(key),
                })
            }
            "encrypt" | "AEAD_Enc" | "aead_enc" | "AES_GCM_Enc" => {
                self.flags.has_senc = true;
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
            "decrypt" | "AEAD_Dec" | "aead_dec" | "AES_GCM_Dec" => {
                self.flags.has_senc = true;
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
                let mut it = largs.into_iter();
                let sk = it.next().unwrap();
                let msg = it.next().unwrap();
                Ok(SymTerm::Sign {
                    msg: Box::new(msg),
                    sk: Box::new(sk),
                })
            }
            "VerifySig" | "verify_sig" => {
                self.flags.has_sign = true;
                self.unsupported.push(format!(
                    "`{fname}` verification equation is not yet supported by symbolic backends"
                ));
                Ok(SymTerm::FuncApp {
                    name: "ov_verify_sig".to_string(),
                    args: largs,
                })
            }
            "xor_bytes" => {
                self.flags.has_xor = true;
                let mut it = largs.into_iter();
                let lhs = it.next().unwrap();
                let rhs = it.next().unwrap();
                Ok(SymTerm::Xor {
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                })
            }
            "declassify" => Ok(largs.remove(0)),
            "diff" => {
                self.flags.has_diff = true;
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
            _ => unreachable!("handled above"),
        }
    }
}

fn pending_send_wire_var(si: usize, mv: &str) -> String {
    if mv == "__tuple__" {
        format!("in_msg_{si}")
    } else {
        mv.to_string()
    }
}

fn clear_role_var_state(
    party: &str,
    var: &str,
    fixed_width_by_role: &mut BTreeMap<String, BTreeSet<String>>,
    adec_alias_by_role: &mut BTreeMap<String, BTreeMap<String, SymTerm>>,
    var_origin_by_role: &mut BTreeMap<String, BTreeMap<String, String>>,
    raw_env_by_role: &mut BTreeMap<String, BTreeMap<String, SymTerm>>,
) {
    if let Some(s) = fixed_width_by_role.get_mut(party) {
        s.remove(var);
    }
    if let Some(m) = adec_alias_by_role.get_mut(party) {
        m.remove(var);
    }
    if let Some(m) = var_origin_by_role.get_mut(party) {
        m.remove(var);
    }
    if let Some(m) = raw_env_by_role.get_mut(party) {
        m.remove(var);
    }
}

fn is_fixed_width_bits_dist(expr: &Expr) -> bool {
    match expr {
        Expr::Call { callee, args, .. } => {
            matches!(&callee.node, Expr::Ident(name) if name == "Bits")
                && args.len() == 1
                && args[0].name.is_none()
                && matches!(args[0].value.node, Expr::Int(n) if n >= 0)
        }
        _ => false,
    }
}

fn is_fixed_width_concat_lhs(lhs_expr: &Expr, lhs_term: &SymTerm, fw_set: &BTreeSet<String>) -> bool {
    match lhs_expr {
        Expr::Ident(id) => sanitize_ident(id)
            .ok()
            .is_some_and(|s| fw_set.contains(&s)),
        Expr::Bits { .. } => true,
        Expr::Binary {
            op: BinOp::Concat,
            rhs,
            ..
        } => {
            // Left operand of outer concat was already checked when its inner Concat lowered;
            // also check the right operand of that inner Concat so `nonce || "tag" || x` flags unframed.
            is_fixed_width_concat_lhs(&rhs.node, lhs_term, fw_set)
        }
        _ => matches!(lhs_term, SymTerm::Hash(_) | SymTerm::Hmac { .. }),
    }
}

fn is_unsupported_prelude_fn(name: &str) -> bool {
    matches!(
        name,
        "len"
            | "str"
            | "int"
            | "bytes"
            | "hex"
            | "slice"
            | "repr"
            | "format"
            | "parse_int"
            | "to_bytes_be"
            | "to_bytes_le"
            | "from_bytes_be"
            | "from_bytes_le"
            | "to_bits"
            | "from_bits"
            | "chunks"
            | "reshape"
            | "flatten"
            | "reversed"
            | "ord"
            | "chr"
            | "byte_len"
            | "bit_len"
            | "utf8"
            | "Utf8"
            | "encode"
            | "decode"
            | "json"
            | "debug"
            | "type_of"
    )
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
    sender_origins: Option<&BTreeMap<String, String>>,
    receiver_knows_peer: bool,
) -> Result<RecvExpect, ModelError> {
    let known = receiver_known;
    let classify = |raw_item: Option<&SymTerm>,
                    item: &SymTerm,
                    pos: usize,
                    used_names: &mut BTreeSet<String>|
     -> Result<RecvPatternItem, ModelError> {
        match item {
            SymTerm::PartyId(pid) if pid == sender => {
                if receiver_knows_peer {
                    Ok(RecvPatternItem::CheckPeer)
                } else {
                    Ok(RecvPatternItem::BindPeer)
                }
            }
            SymTerm::Var(v) => {
                // Match via exact dataflow knowledge only (no fragile `_rec` suffix heuristic!).
                // If `sender` recorded an explicit origin for `v`, only treat it as an echoed
                // `CheckVar` when that origin is `receiver` itself (prevents false equality when
                // the sender freshly sampled a variable that merely shares a name).
                if let Some(k) = known {
                    if k.contains(v) {
                        let origin_ok = sender_origins
                            .and_then(|m| m.get(v))
                            .map(|orig| orig == receiver)
                            .unwrap_or(true);
                        if origin_ok {
                            used_names.insert(v.clone());
                            return Ok(RecvPatternItem::CheckVar(v.clone()));
                        }
                    }
                }
                used_names.insert(v.clone());
                Ok(RecvPatternItem::BindVar(v.clone()))
            }
            SymTerm::PartyId(pid) if pid == receiver => {
                used_names.insert(pid.clone());
                Ok(RecvPatternItem::CheckVar(pid.clone()))
            }
            SymTerm::SymKey(k) => {
                used_names.insert(k.clone());
                Ok(RecvPatternItem::BindVar(k.clone()))
            }
            _ => {
                let mut cand = if let Some(SymTerm::Var(raw_v)) = raw_item {
                    raw_v.clone()
                } else {
                    format!("recv_item_{pos}")
                };
                if !used_names.insert(cand.clone()) {
                    let mut k = 1usize;
                    loop {
                        let next = format!("recv_item_{pos}_{k}");
                        if used_names.insert(next.clone()) {
                            cand = next;
                            break;
                        }
                        k += 1;
                    }
                }
                Ok(RecvPatternItem::BindVar(cand))
            }
        }
    };

    let raw_elems = match raw_msg_term {
        SymTerm::Tuple(xs) => Some(xs.as_slice()),
        _ => None,
    };

    let mut used_names = BTreeSet::new();
    match msg_term {
        SymTerm::Aenc { msg, .. } => match msg.as_ref() {
            SymTerm::Tuple(elems) => {
                let mut items = Vec::with_capacity(elems.len());
                for (pos, e) in elems.iter().enumerate() {
                    items.push(classify(None, e, pos, &mut used_names)?);
                }
                Ok(RecvExpect::AencTuple { items })
            }
            single => Ok(RecvExpect::AencSingle {
                item: classify(None, single, 0, &mut used_names)?,
            }),
        },
        SymTerm::Tuple(elems) => {
            let mut items = Vec::with_capacity(elems.len());
            for (pos, e) in elems.iter().enumerate() {
                let r = raw_elems.and_then(|xs| xs.get(pos));
                items.push(classify(r, e, pos, &mut used_names)?);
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

fn is_public_constant_term(
    term: &SymTerm,
    public_msgs: &BTreeSet<String>,
    pub_const_vars: &BTreeSet<String>,
) -> bool {
    match term {
        SymTerm::Const(_) | SymTerm::PartyId(_) | SymTerm::PubKey { .. } | SymTerm::Gen => true,
        SymTerm::PublicMsg(m) => public_msgs.contains(m),
        SymTerm::Var(v) => pub_const_vars.contains(v),
        SymTerm::Tuple(xs) => xs
            .iter()
            .all(|x| is_public_constant_term(x, public_msgs, pub_const_vars)),
        SymTerm::Hash(x) => is_public_constant_term(x, public_msgs, pub_const_vars),
        SymTerm::Hmac { key, msg } => {
            is_public_constant_term(key, public_msgs, pub_const_vars)
                && is_public_constant_term(msg, public_msgs, pub_const_vars)
        }
        _ => false,
    }
}

fn term_uses_secret_material(term: &SymTerm, secret_vars: &BTreeSet<String>) -> bool {
    match term {
        SymTerm::SymKey(_) | SymTerm::SecKey { .. } => true,
        SymTerm::Var(v) => secret_vars.contains(v),
        SymTerm::Tuple(xs) => xs.iter().any(|x| term_uses_secret_material(x, secret_vars)),
        SymTerm::Hash(x) => term_uses_secret_material(x, secret_vars),
        SymTerm::Hmac { key, msg } => {
            term_uses_secret_material(key, secret_vars)
                || term_uses_secret_material(msg, secret_vars)
        }
        SymTerm::DhExp { base, exp } => {
            term_uses_secret_material(base, secret_vars)
                || term_uses_secret_material(exp, secret_vars)
        }
        SymTerm::Aenc { msg, .. } | SymTerm::Senc { msg, .. } => {
            term_uses_secret_material(msg, secret_vars)
        }
        SymTerm::Adec { ct, sk } => {
            term_uses_secret_material(ct, secret_vars) || term_uses_secret_material(sk, secret_vars)
        }
        SymTerm::Sdec { ct, key } => {
            term_uses_secret_material(ct, secret_vars)
                || term_uses_secret_material(key, secret_vars)
        }
        SymTerm::Xor { lhs, rhs } => {
            term_uses_secret_material(lhs, secret_vars)
                || term_uses_secret_material(rhs, secret_vars)
        }
        _ => false,
    }
}

fn term_exposes_symkey(term: &SymTerm, target_key: &str) -> bool {
    match term {
        SymTerm::SymKey(k) => k == target_key,
        SymTerm::Tuple(xs) => xs.iter().any(|x| term_exposes_symkey(x, target_key)),
        SymTerm::Xor { lhs, rhs } => {
            term_exposes_symkey(lhs, target_key) || term_exposes_symkey(rhs, target_key)
        }
        SymTerm::Diff { left, right } => {
            term_exposes_symkey(left, target_key) || term_exposes_symkey(right, target_key)
        }
        _ => false,
    }
}

fn collect_term_wire_exposed_vars(term: &SymTerm, out: &mut BTreeSet<String>) {
    match term {
        SymTerm::Var(v) => {
            out.insert(v.clone());
        }
        SymTerm::Tuple(xs) => {
            for x in xs {
                collect_term_wire_exposed_vars(x, out);
            }
        }
        SymTerm::Xor { lhs, rhs } => {
            collect_term_wire_exposed_vars(lhs, out);
            collect_term_wire_exposed_vars(rhs, out);
        }
        SymTerm::Diff { left, right } => {
            collect_term_wire_exposed_vars(left, out);
            collect_term_wire_exposed_vars(right, out);
        }
        _ => {}
    }
}

fn collect_term_key_position_vars(term: &SymTerm, out: &mut BTreeSet<String>) {
    match term {
        SymTerm::Senc { msg, key } => {
            if let SymTerm::Var(v) = key.as_ref() {
                out.insert(v.clone());
            }
            collect_term_key_position_vars(msg, out);
            collect_term_key_position_vars(key, out);
        }
        SymTerm::Sdec { ct, key } => {
            if let SymTerm::Var(v) = key.as_ref() {
                out.insert(v.clone());
            }
            collect_term_key_position_vars(ct, out);
            collect_term_key_position_vars(key, out);
        }
        SymTerm::Hmac { key, msg } => {
            if let SymTerm::Var(v) = key.as_ref() {
                out.insert(v.clone());
            }
            collect_term_key_position_vars(key, out);
            collect_term_key_position_vars(msg, out);
        }
        SymTerm::Tuple(xs) => {
            for x in xs {
                collect_term_key_position_vars(x, out);
            }
        }
        SymTerm::Hash(x) => collect_term_key_position_vars(x, out),
        SymTerm::Aenc { msg, pk } => {
            collect_term_key_position_vars(msg, out);
            collect_term_key_position_vars(pk, out);
        }
        SymTerm::Adec { ct, sk } => {
            collect_term_key_position_vars(ct, out);
            collect_term_key_position_vars(sk, out);
        }
        SymTerm::Xor { lhs, rhs } | SymTerm::Eq { lhs, rhs } => {
            collect_term_key_position_vars(lhs, out);
            collect_term_key_position_vars(rhs, out);
        }
        SymTerm::Diff { left, right } => {
            collect_term_key_position_vars(left, out);
            collect_term_key_position_vars(right, out);
        }
        _ => {}
    }
}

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
            let lower = var.to_ascii_lowercase();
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
            let is_named_key = lower.starts_with("k_")
                || lower == "ptk"
                || session_keys.contains(var)
                || key_pos_vars.contains(var);
            let is_keystream = ks_labels.contains(var) || lower.starts_with("ks");
            let is_public_auth_tag =
                wire_exposed_vars.contains(var) && !is_named_key && !is_hash_of_dh;
            if !is_keystream
                && !is_public_dh_share
                && !is_public_auth_tag
                && (is_derived_term || is_hash_of_dh || (is_named_key && term_uses_secret_material(term, &secret_vars)))
            {
                secret_vars.insert(var.clone());
                derived_keys.push(var.clone());
            }
        }
    }

    Ok((derived_keys, pub_const_vars, ks_labels))
}

fn derive_obligations(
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
            | "aead_enc"
            | "aead_dec"
            | "AES_GCM_Enc"
            | "AES_GCM_Dec"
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
            | "VerifySig"
            | "verify_sig"
            | "xor_bytes"
            | "declassify"
            | "diff"
            | "Bits"
            | "Z_q"
            | "Zp"
            | "Exponent"
            | "pair_e"
            | "pairing"
    )
}

fn collect_key_position_idents(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Call { callee, args, .. } => {
            if let Expr::Ident(fname) = &callee.node {
                let key_idx = match fname.as_str() {
                    "senc" | "sdec" => Some(1usize),
                    "encrypt" | "decrypt" | "AEAD_Enc" | "AEAD_Dec" | "aead_enc" | "aead_dec"
                    | "AES_GCM_Enc" | "AES_GCM_Dec" | "HMAC" | "HMAC_SHA256" | "KDF" | "hmac"
                    | "kdf" => Some(0usize),
                    _ => None,
                };
                if let Some(ki) = key_idx {
                    if let Ok(resolved) = resolve_call_args(fname, args) {
                        if let Some(mut kexpr) = resolved.get(ki).copied() {
                            // Unwrap transparent `declassify(k)` in key position.
                            while let Expr::Call {
                                callee: dc,
                                args: da,
                                ..
                            } = kexpr
                            {
                                if matches!(&dc.node, Expr::Ident(n) if n == "declassify") {
                                    if let Ok(dr) = resolve_call_args("declassify", da) {
                                        if let Some(inner) = dr.first().copied() {
                                            kexpr = inner;
                                            continue;
                                        }
                                    }
                                }
                                break;
                            }
                            if let Expr::Ident(kid) = kexpr {
                                out.insert(kid.clone());
                            }
                        }
                    }
                }
            }
            for a in args {
                collect_key_position_idents(&a.value.node, out);
            }
        }
        Expr::Unary { expr, .. } => collect_key_position_idents(&expr.node, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_key_position_idents(&lhs.node, out);
            collect_key_position_idents(&rhs.node, out);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_key_position_idents(&x.node, out);
            }
        }
        _ => {}
    }
}

fn collect_exp_used_idents(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Binary { op, lhs, rhs } => {
            if *op == BinOp::Pow {
                collect_expr_idents(&rhs.node, out);
            }
            collect_exp_used_idents(&lhs.node, out);
            collect_exp_used_idents(&rhs.node, out);
        }
        Expr::Unary { expr, .. } => collect_exp_used_idents(&expr.node, out),
        Expr::Call { args, .. } => {
            for a in args {
                collect_exp_used_idents(&a.value.node, out);
            }
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_exp_used_idents(&x.node, out);
            }
        }
        _ => {}
    }
}

fn collect_direct_exposure_idents(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(id) => {
            out.insert(id.clone());
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_direct_exposure_idents(&x.node, out);
            }
        }
        Expr::Binary {
            op: BinOp::Concat | BinOp::Xor,
            lhs,
            rhs,
        } => {
            collect_direct_exposure_idents(&lhs.node, out);
            collect_direct_exposure_idents(&rhs.node, out);
        }
        Expr::Call { callee, args, .. } => {
            if let Expr::Ident(name) = &callee.node {
                if matches!(name.as_str(), "declassify" | "diff") {
                    for a in args {
                        collect_direct_exposure_idents(&a.value.node, out);
                    }
                }
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_stmt_refs(
    party: &str,
    stmt: &Stmt,
    parties: &[String],
    user_fns: &BTreeMap<String, &TopDecl>,
    defined: &mut BTreeMap<String, BTreeSet<String>>,
    sampled_nonces: &mut BTreeMap<String, Vec<(String, bool)>>,
    used: &mut BTreeMap<String, BTreeSet<String>>,
    uses_own_sk: &mut BTreeSet<String>,
    uses_peer_pk: &mut BTreeSet<String>,
    var_rhs: &mut BTreeMap<(String, String), Expr>,
    key_pos_idents: &mut BTreeSet<String>,
    exp_used: &mut BTreeMap<String, BTreeSet<String>>,
    directly_sent: &mut BTreeMap<String, BTreeSet<String>>,
    sent_idents: &mut BTreeSet<String>,
    unsupported: &mut Vec<String>,
) {
    let record_expr = |e: &Expr,
                       used: &mut BTreeMap<String, BTreeSet<String>>,
                       uses_own_sk: &mut BTreeSet<String>,
                       uses_peer_pk: &mut BTreeSet<String>,
                       key_pos_idents: &mut BTreeSet<String>,
                       exp_used: &mut BTreeMap<String, BTreeSet<String>>| {
        let exp = expand_user_fns_in_expr(e, user_fns, 0);
        let mut refs = BTreeSet::new();
        collect_expr_idents(&exp, &mut refs);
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
        collect_key_position_idents(&exp, key_pos_idents);
        collect_exp_used_idents(&exp, exp_used.entry(party.to_string()).or_default());
    };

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
            match pattern {
                Pattern::Ident(v) => {
                    defined.entry(party.to_string()).or_default().insert(v.clone());
                    var_rhs.insert((party.to_string(), v.clone()), value.node.clone());
                }
                Pattern::Tuple(pats) => {
                    for p in pats {
                        if let Pattern::Ident(v) = p {
                            defined.entry(party.to_string()).or_default().insert(v.clone());
                        }
                    }
                }
                _ => {}
            }
            record_expr(
                &value.node,
                used,
                uses_own_sk,
                uses_peer_pk,
                key_pos_idents,
                exp_used,
            );
        }
        Stmt::Assert { cond, .. } | Stmt::Verify { cond, .. } => {
            record_expr(
                &cond.node,
                used,
                uses_own_sk,
                uses_peer_pk,
                key_pos_idents,
                exp_used,
            );
        }
        Stmt::Output(expr) => {
            let exp = expand_user_fns_in_expr(&expr.node, user_fns, 0);
            record_expr(
                &exp,
                used,
                uses_own_sk,
                uses_peer_pk,
                key_pos_idents,
                exp_used,
            );
            if let Expr::Call { callee, args, .. } = &exp {
                if matches!(&callee.node, Expr::Ident(n) if n == "declassify") {
                    for a in args {
                        collect_expr_idents(&a.value.node, sent_idents);
                        collect_direct_exposure_idents(
                            &a.value.node,
                            directly_sent.entry(party.to_string()).or_default(),
                        );
                    }
                }
            }
        }
        Stmt::Send { msg, .. } => {
            let exp = expand_user_fns_in_expr(&msg.node, user_fns, 0);
            record_expr(
                &exp,
                used,
                uses_own_sk,
                uses_peer_pk,
                key_pos_idents,
                exp_used,
            );
            collect_expr_idents(&exp, sent_idents);
            collect_direct_exposure_idents(
                &exp,
                directly_sent.entry(party.to_string()).or_default(),
            );
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            record_expr(
                &cond.node,
                used,
                uses_own_sk,
                uses_peer_pk,
                key_pos_idents,
                exp_used,
            );
            for s in then_branch {
                collect_stmt_refs(
                    party,
                    &s.node,
                    parties,
                    user_fns,
                    defined,
                    sampled_nonces,
                    used,
                    uses_own_sk,
                    uses_peer_pk,
                    var_rhs,
                    key_pos_idents,
                    exp_used,
                    directly_sent,
                    sent_idents,
                    unsupported,
                );
            }
            if let Some(eb) = else_branch {
                for s in eb {
                    collect_stmt_refs(
                        party,
                        &s.node,
                        parties,
                        user_fns,
                        defined,
                        sampled_nonces,
                        used,
                        uses_own_sk,
                        uses_peer_pk,
                        var_rhs,
                        key_pos_idents,
                        exp_used,
                        directly_sent,
                        sent_idents,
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
                    user_fns,
                    defined,
                    sampled_nonces,
                    used,
                    uses_own_sk,
                    uses_peer_pk,
                    var_rhs,
                    key_pos_idents,
                    exp_used,
                    directly_sent,
                    sent_idents,
                    unsupported,
                );
            }
        }
        Stmt::While { cond, body, .. } => {
            unsupported.push("unbounded `while` loop in symbolic protocol".to_string());
            record_expr(
                &cond.node,
                used,
                uses_own_sk,
                uses_peer_pk,
                key_pos_idents,
                exp_used,
            );
            for s in body {
                collect_stmt_refs(
                    party,
                    &s.node,
                    parties,
                    user_fns,
                    defined,
                    sampled_nonces,
                    used,
                    uses_own_sk,
                    uses_peer_pk,
                    var_rhs,
                    key_pos_idents,
                    exp_used,
                    directly_sent,
                    sent_idents,
                    unsupported,
                );
            }
        }
        Stmt::Loop { body } => {
            unsupported.push("unbounded `loop` in symbolic protocol".to_string());
            for s in body {
                collect_stmt_refs(
                    party,
                    &s.node,
                    parties,
                    user_fns,
                    defined,
                    sampled_nonces,
                    used,
                    uses_own_sk,
                    uses_peer_pk,
                    var_rhs,
                    key_pos_idents,
                    exp_used,
                    directly_sent,
                    sent_idents,
                    unsupported,
                );
            }
        }
        Stmt::Match { scrutinee, arms } => {
            unsupported.push("`match` statement in symbolic protocol".to_string());
            record_expr(
                &scrutinee.node,
                used,
                uses_own_sk,
                uses_peer_pk,
                key_pos_idents,
                exp_used,
            );
            for (_, body) in arms {
                for s in body {
                    collect_stmt_refs(
                        party,
                        &s.node,
                        parties,
                        user_fns,
                        defined,
                        sampled_nonces,
                        used,
                        uses_own_sk,
                        uses_peer_pk,
                        var_rhs,
                        key_pos_idents,
                        exp_used,
                        directly_sent,
                        sent_idents,
                        unsupported,
                    );
                }
            }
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
        Stmt::For { body, .. } | Stmt::Loop { body } => {
            for s in body {
                collect_stmt_only_reads(&s.node, out);
            }
        }
        Stmt::While { cond, body, .. } => {
            collect_expr_idents(&cond.node, out);
            for s in body {
                collect_stmt_only_reads(&s.node, out);
            }
        }
        Stmt::Match { scrutinee, arms } => {
            collect_expr_idents(&scrutinee.node, out);
            for (_, body) in arms {
                for s in body {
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
            if name == "PKE_Enc" || name == "aenc" {
                let resolved = resolve_call_args(name, args).ok()?;
                if resolved.len() == 2 {
                    let pk = resolved[0];
                    let payload = resolved[1];
                    let elems = match payload {
                        Expr::Tuple(xs) => xs.iter().map(|x| &x.node).collect(),
                        other => vec![other],
                    };
                    return Some((pk, elems));
                }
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
        RoleStep::If {
            cond,
            then_steps,
            else_steps,
        } => {
            term_mentions_var(cond, var)
                || then_steps.iter().any(|s| step_mentions_var(s, var))
                || else_steps.iter().any(|s| step_mentions_var(s, var))
        }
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
        assert_eq!(sanitize_ident("axiom").unwrap(), "ov_k_axiom");
        assert_eq!(sanitize_ident("last").unwrap(), "ov_k_last");
        assert_eq!(sanitize_ident("restriction").unwrap(), "ov_k_restriction");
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
                key: Box::new(SymTerm::Var("ov_k_k".to_string())),
            }
        );
        assert_eq!(
            find_bind("p_sdec"),
            &SymTerm::Sdec {
                ct: Box::new(SymTerm::Var("c_senc".to_string())),
                key: Box::new(SymTerm::Var("ov_k_k".to_string())),
            }
        );
        assert_eq!(
            find_bind("c_enc2"),
            &SymTerm::Senc {
                msg: Box::new(SymTerm::Var("m".to_string())),
                key: Box::new(SymTerm::Var("ov_k_k".to_string())),
            }
        );
        assert_eq!(
            find_bind("p_dec2"),
            &SymTerm::Sdec {
                ct: Box::new(SymTerm::Var("c_enc2".to_string())),
                key: Box::new(SymTerm::Var("ov_k_k".to_string())),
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

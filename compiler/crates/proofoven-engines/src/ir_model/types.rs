use serde::{Deserialize, Serialize};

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
        match serde_json::to_vec(self) {
            Ok(bytes) => blake3::hash(&bytes).to_hex().to_string(),
            Err(err) => {
                let mut hasher = blake3::Hasher::new();
                hasher.update(b"proofoven:model_digest:serde_error:");
                hasher.update(err.to_string().as_bytes());
                hasher.update(b":");
                hasher.update(format!("{self:?}").as_bytes());
                hasher.finalize().to_hex().to_string()
            }
        }
    }
}

use std::cmp::Reverse;
use std::collections::BTreeSet;

use proofoven_syntax::{Level, SourceFile, Span, StubConstraints, TopDecl, TypeExpr};
use serde::{Deserialize, Serialize};

use crate::diag::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use crate::lower::{collect_all_top_decls, format_expr};
use crate::primitives::{
    all_primitives, CapTag, PrimitiveInfo, PrimitiveKind, PrimitiveStatus, ViewTrait,
};

// ---------------------------------------------------------------------------
// Monotonic Capability Implication Lattice (strictly unidirectional DAG)
// ---------------------------------------------------------------------------

/// Direct unidirectional implication edges `(stronger, weaker)`:
/// possessing `stronger` strictly implies possessing `weaker`.
pub static CAP_IMPLICATION_EDGES: &[(CapTag, CapTag)] = &[
    (CapTag::Aead, CapTag::IndCca2),
    (CapTag::Aead, CapTag::IntCtxt),
    (CapTag::IndCca2, CapTag::IndCca),
    (CapTag::IndCca, CapTag::IndCpa),
    (CapTag::IntCtxt, CapTag::IntPtxt),
    (CapTag::SuCma, CapTag::EufCma),
    (CapTag::KnowledgeSoundness, CapTag::Soundness),
    (CapTag::CollisionResistant, CapTag::SecondPreimageResistant),
    (CapTag::SecondPreimageResistant, CapTag::PreimageResistant),
    (CapTag::PerfectSecrecy, CapTag::UnconditionalIt),
    (CapTag::PerfectSecrecy, CapTag::IndCpa),
    (CapTag::UnconditionalIt, CapTag::PqSafe),
    (CapTag::Threshold, CapTag::DigitalSignature),
    (CapTag::Adaptor, CapTag::DigitalSignature),
    (CapTag::DigitalSignature, CapTag::PublicVerifiableSig),
    (CapTag::PublicVerifiableSig, CapTag::PublicKey),
    (CapTag::Kem, CapTag::PublicKey),
    (CapTag::Pke, CapTag::PublicKey),
    (CapTag::FunctionalEncryption, CapTag::PublicKey),
    (CapTag::AttributeBased, CapTag::PublicKey),
    (CapTag::TraitorTracing, CapTag::Broadcast),
    (CapTag::Broadcast, CapTag::PublicKey),
    (CapTag::Puncturable, CapTag::Prf),
    (CapTag::Prp, CapTag::Prf),
    (CapTag::PairingFriendly, CapTag::PrimeOrderGroup),
];

/// Compute the monotonic deductive closure of a set of capabilities under
/// [`CAP_IMPLICATION_EDGES`].
pub fn expand_cap_closure(caps: &[CapTag]) -> BTreeSet<CapTag> {
    let mut closed: BTreeSet<CapTag> = caps.iter().copied().collect();
    let mut changed = true;
    while changed {
        changed = false;
        for &(from, to) in CAP_IMPLICATION_EDGES {
            if closed.contains(&from) && closed.insert(to) {
                changed = true;
            }
        }
    }
    closed
}

// ---------------------------------------------------------------------------
// Curated Finite Combinator Recipes
// ---------------------------------------------------------------------------

/// A verified composite construction combining stdlib primitives.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CombinatorRecipe {
    pub name: &'static str,
    pub kind: PrimitiveKind,
    pub components: &'static [&'static str],
    pub caps: &'static [CapTag],
    pub views: &'static [ViewTrait],
    pub classical_bits_num: u16,
    pub quantum_bits_num: u16,
    pub assumptions: &'static [&'static str],
    pub constant_time: bool,
    pub runtime_backed: bool,
    pub perf_tier: u8,
    pub rationale: &'static str,
}

/// Curated safe combinator recipes (strictly excludes unsafe orders like MAC-then-Encrypt).
pub static CURATED_COMBINATORS: &[CombinatorRecipe] = &[
    CombinatorRecipe {
        name: "Encrypt-then-MAC(AES_CTR, HMAC_SHA256)",
        kind: PrimitiveKind::Aead,
        components: &["AES_CTR", "HMAC_SHA256"],
        caps: &[
            CapTag::Aead,
            CapTag::PqSafe,
            CapTag::ConstantTime,
            CapTag::Standardized,
        ],
        views: &[
            ViewTrait::Stateless,
            ViewTrait::PublicNonce,
            ViewTrait::AssociatedData,
            ViewTrait::Keyed,
            ViewTrait::VariableLength,
        ],
        classical_bits_num: 128,
        quantum_bits_num: 64,
        assumptions: &["AES-PRP", "SHA256-NMAC-PRF"],
        constant_time: true,
        runtime_backed: true,
        perf_tier: 2,
        rationale: "Generic Encrypt-then-MAC composition (Bellare-Namprempre 2000): IND-CPA + SUF-CMA => IND-CCA2 + INT-CTXT",
    },
    CombinatorRecipe {
        name: "HybridKEM(Ristretto255, MLKEM768)",
        kind: PrimitiveKind::Kem,
        components: &["Ristretto255", "MLKEM"],
        caps: &[
            CapTag::Kem,
            CapTag::IndCca2,
            CapTag::PqSafe,
            CapTag::ConstantTime,
        ],
        views: &[
            ViewTrait::Stateless,
            ViewTrait::RandomizedApi,
            ViewTrait::SoftwareConstantTime,
        ],
        classical_bits_num: 192,
        quantum_bits_num: 164,
        assumptions: &["DDH(Ristretto255)", "MLWE(ML-KEM-768)"],
        constant_time: true,
        runtime_backed: true,
        perf_tier: 3,
        rationale: "Hedged hybrid KEM combining classical prime-order DDH (Ristretto255) with NIST FIPS 203 ML-KEM-768",
    },
    CombinatorRecipe {
        name: "FiatShamir(SigmaBullets, SHA256)",
        kind: PrimitiveKind::Zkp,
        components: &["SigmaBullets", "SHA256"],
        caps: &[
            CapTag::ZeroKnowledge,
            CapTag::KnowledgeSoundness,
            CapTag::Transparent,
            CapTag::QuantumBroken,
            CapTag::ConstantTime,
        ],
        views: &[
            ViewTrait::Stateless,
            ViewTrait::NonInteractive,
            ViewTrait::PubliclyVerifiable,
        ],
        classical_bits_num: 126,
        quantum_bits_num: 0,
        assumptions: &["DLOG(Ristretto255)", "ROM(SHA256)"],
        constant_time: true,
        runtime_backed: true,
        perf_tier: 4,
        rationale: "Strong Fiat-Shamir transform binding full statement + commitment transcript with SHA-256",
    },
    CombinatorRecipe {
        name: "FO_KEM(MLKEM)",
        kind: PrimitiveKind::Kem,
        components: &["MLKEM", "SHA3_256"],
        caps: &[
            CapTag::Kem,
            CapTag::IndCca2,
            CapTag::PqSafe,
            CapTag::ConstantTime,
            CapTag::Standardized,
        ],
        views: &[
            ViewTrait::Stateless,
            ViewTrait::RandomizedApi,
            ViewTrait::SoftwareConstantTime,
        ],
        classical_bits_num: 192,
        quantum_bits_num: 164,
        assumptions: &["MLWE(ML-KEM)", "QROM(SHA3_256)"],
        constant_time: true,
        runtime_backed: true,
        perf_tier: 2,
        rationale: "Fujisaki-Okamoto implicit-rejection KEM transform lifting IND-CPA PKE to IND-CCA2 KEM in QROM",
    },
];

pub fn curated_combinators() -> &'static [CombinatorRecipe] {
    CURATED_COMBINATORS
}

// ---------------------------------------------------------------------------
// Phase 8: Certified Self-Hosted `.oven` Stdlib Provenance Index
// ---------------------------------------------------------------------------

/// Provenance metadata linking a Layer-1 stdlib primitive to its L3-certified
/// embedded self-hosted `.oven` module in `compiler/crates/proofoven-eval/stdlib/`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct SelfHostedCertifiedMeta {
    pub primitive: &'static str,
    pub module: &'static str,
    pub theorem: &'static str,
}

/// All Layer-1 primitives migrated to L3-certified Phase 8 self-hosted `.oven` stdlib modules.
pub static CERTIFIED_SELF_HOSTED_PRIMITIVES: &[SelfHostedCertifiedMeta] = &[
    SelfHostedCertifiedMeta {
        primitive: "HMAC_SHA256",
        module: "stdlib/hmac_sha256.oven",
        theorem: "hmac_sha256_prf_security",
    },
    SelfHostedCertifiedMeta {
        primitive: "AES_CTR",
        module: "stdlib/aes_modes.oven",
        theorem: "aes_modes_ind_cpa_security",
    },
    SelfHostedCertifiedMeta {
        primitive: "AES_OFB",
        module: "stdlib/aes_modes.oven",
        theorem: "aes_modes_ind_cpa_security",
    },
    SelfHostedCertifiedMeta {
        primitive: "AES_CFB",
        module: "stdlib/aes_modes.oven",
        theorem: "aes_modes_ind_cpa_security",
    },
    SelfHostedCertifiedMeta {
        primitive: "AES_CMAC",
        module: "stdlib/aes_modes.oven",
        theorem: "aes_modes_ind_cpa_security",
    },
    SelfHostedCertifiedMeta {
        primitive: "Shamir",
        module: "stdlib/shamir.oven",
        theorem: "shamir_perfect_privacy",
    },
    SelfHostedCertifiedMeta {
        primitive: "ElGamal",
        module: "stdlib/elgamal.oven",
        theorem: "elgamal_ind_cpa_ddh",
    },
    SelfHostedCertifiedMeta {
        primitive: "Rabin",
        module: "stdlib/rabin_gm_paillier.oven",
        theorem: "factoring_pke_security",
    },
    SelfHostedCertifiedMeta {
        primitive: "GoldwasserMicali",
        module: "stdlib/rabin_gm_paillier.oven",
        theorem: "factoring_pke_security",
    },
    SelfHostedCertifiedMeta {
        primitive: "Paillier",
        module: "stdlib/rabin_gm_paillier.oven",
        theorem: "factoring_pke_security",
    },
    SelfHostedCertifiedMeta {
        primitive: "RSA_OAEP",
        module: "stdlib/rsa_padding.oven",
        theorem: "rsa_oaep_pss_security",
    },
    SelfHostedCertifiedMeta {
        primitive: "RSA_PSS",
        module: "stdlib/rsa_padding.oven",
        theorem: "rsa_oaep_pss_security",
    },
    SelfHostedCertifiedMeta {
        primitive: "VDF",
        module: "stdlib/frontier_modes.oven",
        theorem: "frontier_modes_security",
    },
    SelfHostedCertifiedMeta {
        primitive: "TLP",
        module: "stdlib/frontier_modes.oven",
        theorem: "frontier_modes_security",
    },
    SelfHostedCertifiedMeta {
        primitive: "AdaptorSig",
        module: "stdlib/frontier_modes.oven",
        theorem: "frontier_modes_security",
    },
    SelfHostedCertifiedMeta {
        primitive: "BroadcastEnc",
        module: "stdlib/frontier_modes.oven",
        theorem: "frontier_modes_security",
    },
    SelfHostedCertifiedMeta {
        primitive: "TraitorTracing",
        module: "stdlib/frontier_modes.oven",
        theorem: "frontier_modes_security",
    },
    SelfHostedCertifiedMeta {
        primitive: "FROST",
        module: "stdlib/frontier_advanced.oven",
        theorem: "frontier_advanced_security",
    },
    SelfHostedCertifiedMeta {
        primitive: "IPFE",
        module: "stdlib/frontier_advanced.oven",
        theorem: "frontier_advanced_security",
    },
    SelfHostedCertifiedMeta {
        primitive: "ABE",
        module: "stdlib/frontier_advanced.oven",
        theorem: "frontier_advanced_security",
    },
    SelfHostedCertifiedMeta {
        primitive: "PuncturedPRF",
        module: "stdlib/frontier_advanced.oven",
        theorem: "frontier_advanced_security",
    },
    SelfHostedCertifiedMeta {
        primitive: "iO",
        module: "stdlib/frontier_advanced.oven",
        theorem: "frontier_advanced_security",
    },
    SelfHostedCertifiedMeta {
        primitive: "PathORAM",
        module: "stdlib/frontier_advanced.oven",
        theorem: "frontier_advanced_security",
    },
    SelfHostedCertifiedMeta {
        primitive: "SigmaBullets",
        module: "stdlib/zk_and_helpers.oven",
        theorem: "zk_and_helpers_security",
    },
    SelfHostedCertifiedMeta {
        primitive: "merkle_root",
        module: "stdlib/zk_and_helpers.oven",
        theorem: "zk_and_helpers_security",
    },
    SelfHostedCertifiedMeta {
        primitive: "goldreich_levin_bit",
        module: "stdlib/zk_and_helpers.oven",
        theorem: "zk_and_helpers_security",
    },
    SelfHostedCertifiedMeta {
        primitive: "Caesar",
        module: "stdlib/classical.oven",
        theorem: "otp_perfect_secrecy",
    },
    SelfHostedCertifiedMeta {
        primitive: "Vigenere",
        module: "stdlib/classical.oven",
        theorem: "otp_perfect_secrecy",
    },
    SelfHostedCertifiedMeta {
        primitive: "Affine",
        module: "stdlib/classical.oven",
        theorem: "otp_perfect_secrecy",
    },
    SelfHostedCertifiedMeta {
        primitive: "Substitution",
        module: "stdlib/classical.oven",
        theorem: "otp_perfect_secrecy",
    },
    SelfHostedCertifiedMeta {
        primitive: "Hill",
        module: "stdlib/classical.oven",
        theorem: "otp_perfect_secrecy",
    },
    SelfHostedCertifiedMeta {
        primitive: "OTP",
        module: "stdlib/classical.oven",
        theorem: "otp_perfect_secrecy",
    },
    SelfHostedCertifiedMeta {
        primitive: "RailFence",
        module: "stdlib/classical.oven",
        theorem: "otp_perfect_secrecy",
    },
    SelfHostedCertifiedMeta {
        primitive: "DoubleDES",
        module: "stdlib/legacy_modes.oven",
        theorem: "cbc_mac_fixed_length_prf",
    },
    SelfHostedCertifiedMeta {
        primitive: "TripleDES",
        module: "stdlib/legacy_modes.oven",
        theorem: "cbc_mac_fixed_length_prf",
    },
    SelfHostedCertifiedMeta {
        primitive: "AES_ECB",
        module: "stdlib/legacy_modes.oven",
        theorem: "cbc_mac_fixed_length_prf",
    },
    SelfHostedCertifiedMeta {
        primitive: "AES_CBC_NoMAC",
        module: "stdlib/legacy_modes.oven",
        theorem: "cbc_mac_fixed_length_prf",
    },
    SelfHostedCertifiedMeta {
        primitive: "CBC_MAC",
        module: "stdlib/legacy_modes.oven",
        theorem: "cbc_mac_fixed_length_prf",
    },
    SelfHostedCertifiedMeta {
        primitive: "TextbookRSA",
        module: "stdlib/legacy_modes.oven",
        theorem: "cbc_mac_fixed_length_prf",
    },
    SelfHostedCertifiedMeta {
        primitive: "LatticeTLP",
        module: "stdlib/pq_tlp.oven",
        theorem: "lattice_tlp_pq_security",
    },
];

/// Return the full catalog of Phase 8 L3-certified self-hosted `.oven` stdlib primitives.
pub fn certified_self_hosted_primitives() -> &'static [SelfHostedCertifiedMeta] {
    CERTIFIED_SELF_HOSTED_PRIMITIVES
}

/// Look up Phase 8 self-hosted `.oven` provenance for a resolved primitive name.
pub fn lookup_self_hosted_certified(primitive: &str) -> Option<&'static SelfHostedCertifiedMeta> {
    CERTIFIED_SELF_HOSTED_PRIMITIVES
        .iter()
        .find(|meta| meta.primitive == primitive)
}

// ---------------------------------------------------------------------------
// Query & Resolution Result Types (Serde JSON-serializable for CLI & WASM)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum ThreatLevel {
    Ppt,
    Qpt,
    Unbounded,
}

impl ThreatLevel {
    pub fn label(self) -> &'static str {
        match self {
            ThreatLevel::Ppt => "PPT",
            ThreatLevel::Qpt => "QPT",
            ThreatLevel::Unbounded => "Unbounded",
        }
    }

    pub fn parse(raw: &str) -> Option<Self> {
        let lower = raw.trim().to_ascii_lowercase();
        if lower.contains("unbounded")
            || lower.contains("information-theoretic")
            || lower.contains("information_theoretic")
            || lower == "it"
        {
            Some(Self::Unbounded)
        } else if lower.contains("qpt") || lower.contains("quantum") {
            Some(Self::Qpt)
        } else if lower.contains("ppt") || lower.contains("classical") {
            Some(Self::Ppt)
        } else {
            None
        }
    }
}

/// Property-directed query for L0 -> L1 primitive resolution.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ResolveQuery {
    pub stub_name: Option<String>,
    pub kind: Option<PrimitiveKind>,
    pub required_caps: Vec<CapTag>,
    pub required_views: Vec<ViewTrait>,
    pub forbidden_caps: Vec<CapTag>,
    pub threat: Option<ThreatLevel>,
    pub min_classical_bits: Option<u16>,
    pub min_quantum_bits: Option<u16>,
    pub require_constant_time: bool,
    pub require_runtime_backed: bool,
    pub allow_legacy: bool,
    pub allow_combinators: bool,
    pub max_assumptions: Option<usize>,
    pub laws: Vec<String>,
    #[serde(default)]
    pub unknown_constraints: Vec<String>,
}

impl ResolveQuery {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn with_kind(mut self, kind: PrimitiveKind) -> Self {
        self.kind = Some(kind);
        self
    }

    pub fn with_cap(mut self, cap: CapTag) -> Self {
        if !self.required_caps.contains(&cap) {
            self.required_caps.push(cap);
        }
        if cap == CapTag::ConstantTime {
            self.require_constant_time = true;
        }
        self
    }

    pub fn with_caps(mut self, caps: impl IntoIterator<Item = CapTag>) -> Self {
        for c in caps {
            self = self.with_cap(c);
        }
        self
    }

    pub fn with_view(mut self, view: ViewTrait) -> Self {
        if !self.required_views.contains(&view) {
            self.required_views.push(view);
        }
        self
    }

    pub fn with_forbid(mut self, cap: CapTag) -> Self {
        if !self.forbidden_caps.contains(&cap) {
            self.forbidden_caps.push(cap);
        }
        self
    }

    pub fn with_threat(mut self, threat: ThreatLevel) -> Self {
        self.threat = Some(threat);
        self
    }

    pub fn with_min_classical_bits(mut self, bits: u16) -> Self {
        self.min_classical_bits = Some(bits);
        self
    }

    pub fn with_min_quantum_bits(mut self, bits: u16) -> Self {
        self.min_quantum_bits = Some(bits);
        self
    }

    pub fn with_constant_time(mut self, ct: bool) -> Self {
        self.require_constant_time = ct;
        self
    }

    pub fn with_runtime_backed(mut self, rb: bool) -> Self {
        self.require_runtime_backed = rb;
        self
    }

    pub fn with_allow_legacy(mut self, allow: bool) -> Self {
        self.allow_legacy = allow;
        self
    }

    pub fn with_allow_combinators(mut self, allow: bool) -> Self {
        self.allow_combinators = allow;
        self
    }

    pub fn with_max_assumptions(mut self, max: usize) -> Self {
        self.max_assumptions = Some(max);
        self
    }

    /// Construct a [`ResolveQuery`] from a parsed `TopDecl::Stub` header and constraints.
    pub fn from_stub(
        name: &str,
        ty: Option<&TypeExpr>,
        constraints: &StubConstraints,
        opts: &ResolveOptions,
    ) -> Self {
        let mut q = ResolveQuery {
            stub_name: Some(name.to_string()),
            require_runtime_backed: opts.require_runtime_backed,
            allow_legacy: opts.allow_legacy,
            allow_combinators: opts.allow_combinators,
            ..Default::default()
        };

        if let Some(TypeExpr::Named { path, .. }) = ty {
            if let Some(last) = path.last() {
                if let Some(k) = PrimitiveKind::parse(last) {
                    q.kind = Some(k);
                }
            }
        }

        for p in &constraints.properties {
            if let Some(cap) = CapTag::parse(&p.node) {
                if !q.required_caps.contains(&cap) {
                    q.required_caps.push(cap);
                }
                if cap == CapTag::ConstantTime {
                    q.require_constant_time = true;
                }
            } else {
                q.unknown_constraints.push(format!("property:{}", p.node));
            }
        }

        for v in &constraints.view {
            if let Some(vt) = ViewTrait::parse(&v.node) {
                if !q.required_views.contains(&vt) {
                    q.required_views.push(vt);
                }
            } else {
                q.unknown_constraints.push(format!("view:{}", v.node));
            }
        }

        for f in &constraints.forbid {
            if let Some(cap) = CapTag::parse(&f.node) {
                if !q.forbidden_caps.contains(&cap) {
                    q.forbidden_caps.push(cap);
                }
            } else {
                q.unknown_constraints.push(format!("forbid:{}", f.node));
            }
        }

        if let Some(t) = &constraints.threat {
            if let Some(lvl) = ThreatLevel::parse(&t.node) {
                q.threat = Some(lvl);
            } else {
                q.unknown_constraints.push(format!("threat:{}", t.node));
            }
        }

        if let Some(mb) = &constraints.min_bits {
            q.min_classical_bits = mb.classical;
            q.min_quantum_bits = mb.quantum;
        }

        for law in &constraints.laws {
            let params: Vec<&str> = law.params.iter().map(|p| p.name.as_str()).collect();
            q.laws.push(format!(
                "law {}({}): {}",
                law.name,
                params.join(", "),
                format_expr(&law.expr.node)
            ));
        }

        q
    }
}

/// A ranked candidate returned by [`resolve_primitive`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RankedCandidate {
    pub name: String,
    pub kind: PrimitiveKind,
    pub is_combinator: bool,
    pub components: Vec<String>,
    pub status: PrimitiveStatus,
    pub classical_bits: u16,
    pub quantum_bits: u16,
    pub assumptions: Vec<String>,
    pub constant_time: bool,
    pub runtime_backed: bool,
    pub perf_tier: u8,
    pub rank: usize,
    pub tradeoff_notes: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub self_hosted_module: Option<String>,
}

/// A near-miss candidate rejected by one or more exact hard constraints.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RejectedCandidate {
    pub name: String,
    pub kind: PrimitiveKind,
    pub is_combinator: bool,
    pub status: PrimitiveStatus,
    pub failed_constraints: Vec<String>,
}

/// Three-way unsatisfiable diagnosis + deterministic ranked resolution outcome.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "outcome", rename_all = "snake_case")]
pub enum ResolveOutcome {
    Resolved {
        candidates: Vec<RankedCandidate>,
    },
    Impossible {
        code: String,
        theorem_ref: String,
        reason: String,
    },
    LegacyOnly {
        code: String,
        legacy_candidates: Vec<RankedCandidate>,
        reason: String,
    },
    NoMatch {
        code: String,
        minimal_unsat_subset: Vec<String>,
        rejected_near_misses: Vec<RejectedCandidate>,
        reason: String,
    },
}

impl ResolveOutcome {
    pub fn candidates(&self) -> &[RankedCandidate] {
        match self {
            ResolveOutcome::Resolved { candidates } => candidates,
            _ => &[],
        }
    }

    pub fn candidate_names(&self) -> BTreeSet<String> {
        self.candidates().iter().map(|c| c.name.clone()).collect()
    }
}

/// Options controlling program-level stub resolution and L3 pinning checks.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ResolveOptions {
    pub allow_legacy: bool,
    pub allow_combinators: bool,
    pub require_runtime_backed: bool,
    pub strict: bool,
    pub auto_resolve: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StubResolutionEntry {
    pub stub_name: String,
    pub span: Span,
    pub query: ResolveQuery,
    pub outcome: ResolveOutcome,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ProgramResolveReport {
    pub level: Level,
    pub entries: Vec<StubResolutionEntry>,
    pub diagnostics: Vec<DiagnosticEnvelope>,
}

// ---------------------------------------------------------------------------
// Internal Candidate View & Atomic Constraint Decomposition
// ---------------------------------------------------------------------------

struct CandidateView {
    name: &'static str,
    kind: PrimitiveKind,
    is_combinator: bool,
    components: &'static [&'static str],
    status: PrimitiveStatus,
    closed_caps: BTreeSet<CapTag>,
    views: &'static [ViewTrait],
    classical_bits_num: u16,
    quantum_bits_num: u16,
    assumptions: &'static [&'static str],
    constant_time: bool,
    runtime_backed: bool,
    perf_tier: u8,
    extra_note: Option<&'static str>,
}

impl CandidateView {
    fn from_primitive(p: &'static PrimitiveInfo) -> Self {
        Self {
            name: p.name,
            kind: p.kind,
            is_combinator: false,
            components: &[],
            status: p.status,
            closed_caps: expand_cap_closure(p.caps),
            views: p.views,
            classical_bits_num: p.classical_bits_num,
            quantum_bits_num: p.quantum_bits_num,
            assumptions: p.assumptions,
            constant_time: p.constant_time,
            runtime_backed: p.runtime_backed,
            perf_tier: p.perf_tier,
            extra_note: None,
        }
    }

    fn from_combinator(c: &'static CombinatorRecipe) -> Self {
        Self {
            name: c.name,
            kind: c.kind,
            is_combinator: true,
            components: c.components,
            status: PrimitiveStatus::Recommended,
            closed_caps: expand_cap_closure(c.caps),
            views: c.views,
            classical_bits_num: c.classical_bits_num,
            quantum_bits_num: c.quantum_bits_num,
            assumptions: c.assumptions,
            constant_time: c.constant_time,
            runtime_backed: c.runtime_backed,
            perf_tier: c.perf_tier,
            extra_note: Some(c.rationale),
        }
    }

    fn rank_key(&self) -> (usize, bool, Reverse<u16>, u8, bool, bool, &'static str) {
        (
            self.assumptions.len(),
            !self.constant_time,
            Reverse(self.quantum_bits_num),
            self.perf_tier,
            self.is_combinator,
            !self.runtime_backed,
            self.name,
        )
    }

    fn to_ranked(&self, rank: usize) -> RankedCandidate {
        let mut notes = Vec::new();
        if self.assumptions.is_empty() {
            notes.push("information-theoretic (0 computational assumptions)".to_string());
        } else {
            notes.push(format!(
                "{} assumption(s): {}",
                self.assumptions.len(),
                self.assumptions.join(", ")
            ));
        }
        if self.quantum_bits_num == 0 {
            notes.push("0-bit quantum security (Shor-broken)".to_string());
        } else if self.quantum_bits_num == u16::MAX {
            notes.push("unconditional / infinite quantum security margin".to_string());
        } else if self.quantum_bits_num < 128 {
            notes.push(format!(
                "{}-bit quantum security margin (Grover/BHT)",
                self.quantum_bits_num
            ));
        } else {
            notes.push(format!(
                "{}-bit post-quantum security margin",
                self.quantum_bits_num
            ));
        }
        if !self.constant_time {
            notes.push("not guaranteed constant-time".to_string());
        }
        if !self.runtime_backed {
            notes.push("metadata-only (not yet runtime-backed in proofoven-eval)".to_string());
        }
        if self.is_combinator {
            notes.push(format!(
                "composite combinator ({} components: {})",
                self.components.len(),
                self.components.join(" + ")
            ));
        }
        if let Some(extra) = self.extra_note {
            notes.push(extra.to_string());
        }
        if self.status != PrimitiveStatus::Recommended {
            notes.push(format!("status: {:?} (allowed via --allow-legacy)", self.status));
        }
        let self_hosted_meta = if self.is_combinator {
            None
        } else {
            lookup_self_hosted_certified(self.name)
        };
        if let Some(meta) = self_hosted_meta {
            notes.push(format!(
                "L3-certified self-hosted .oven stdlib: {} ({})",
                meta.module, meta.theorem
            ));
        }

        RankedCandidate {
            name: self.name.to_string(),
            kind: self.kind,
            is_combinator: self.is_combinator,
            components: self.components.iter().map(|s| (*s).to_string()).collect(),
            status: self.status,
            classical_bits: self.classical_bits_num,
            quantum_bits: self.quantum_bits_num,
            assumptions: self.assumptions.iter().map(|s| (*s).to_string()).collect(),
            constant_time: self.constant_time,
            runtime_backed: self.runtime_backed,
            perf_tier: self.perf_tier,
            rank,
            tradeoff_notes: notes,
            self_hosted_module: self_hosted_meta.map(|m| m.module.to_string()),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum AtomicConstraint {
    Kind(PrimitiveKind),
    RequireCap(CapTag),
    RequireView(ViewTrait),
    ForbidCap(CapTag),
    Threat(ThreatLevel),
    MinClassicalBits(u16),
    MinQuantumBits(u16),
    ConstantTime,
    RuntimeBacked,
    MaxAssumptions(usize),
    Unknown(String),
}

impl AtomicConstraint {
    fn describe(&self) -> String {
        match self {
            AtomicConstraint::Kind(k) => format!("kind == {}", k.label()),
            AtomicConstraint::RequireCap(c) => format!("property({})", c.label()),
            AtomicConstraint::RequireView(v) => format!("view({})", v.label()),
            AtomicConstraint::ForbidCap(c) => format!("forbid({})", c.label()),
            AtomicConstraint::Threat(t) => format!("threat({})", t.label()),
            AtomicConstraint::MinClassicalBits(b) => format!("min_bits.classical >= {b}"),
            AtomicConstraint::MinQuantumBits(b) => format!("min_bits.quantum >= {b}"),
            AtomicConstraint::ConstantTime => "constant_time == true".to_string(),
            AtomicConstraint::RuntimeBacked => "runtime_backed == true".to_string(),
            AtomicConstraint::MaxAssumptions(m) => format!("assumptions <= {m}"),
            AtomicConstraint::Unknown(s) => format!("unknown_constraint({s})"),
        }
    }

    fn satisfied_by(&self, c: &CandidateView) -> bool {
        match self {
            AtomicConstraint::Kind(k) => c.kind == *k,
            AtomicConstraint::RequireCap(cap) => c.closed_caps.contains(cap),
            AtomicConstraint::RequireView(v) => c.views.contains(v),
            AtomicConstraint::ForbidCap(cap) => !c.closed_caps.contains(cap),
            AtomicConstraint::Threat(ThreatLevel::Ppt) => true,
            AtomicConstraint::Threat(ThreatLevel::Qpt) => {
                !c.closed_caps.contains(&CapTag::QuantumBroken)
                    && c.closed_caps.contains(&CapTag::PqSafe)
                    && c.quantum_bits_num >= 64
            }
            AtomicConstraint::Threat(ThreatLevel::Unbounded) => {
                c.closed_caps.contains(&CapTag::UnconditionalIt)
            }
            AtomicConstraint::MinClassicalBits(b) => c.classical_bits_num >= *b,
            AtomicConstraint::MinQuantumBits(b) => c.quantum_bits_num >= *b,
            AtomicConstraint::ConstantTime => c.constant_time,
            AtomicConstraint::RuntimeBacked => c.runtime_backed,
            AtomicConstraint::MaxAssumptions(m) => c.assumptions.len() <= *m,
            AtomicConstraint::Unknown(_) => false,
        }
    }
}

fn decompose_constraints(query: &ResolveQuery) -> Vec<AtomicConstraint> {
    let mut out = Vec::new();
    if let Some(k) = query.kind {
        out.push(AtomicConstraint::Kind(k));
    }
    for &c in &query.required_caps {
        let atom = AtomicConstraint::RequireCap(c);
        if !out.contains(&atom) {
            out.push(atom);
        }
    }
    for &v in &query.required_views {
        let atom = AtomicConstraint::RequireView(v);
        if !out.contains(&atom) {
            out.push(atom);
        }
    }
    for &f in &query.forbidden_caps {
        let atom = AtomicConstraint::ForbidCap(f);
        if !out.contains(&atom) {
            out.push(atom);
        }
    }
    if let Some(t) = query.threat {
        out.push(AtomicConstraint::Threat(t));
    }
    if let Some(b) = query.min_classical_bits {
        out.push(AtomicConstraint::MinClassicalBits(b));
    }
    if let Some(b) = query.min_quantum_bits {
        out.push(AtomicConstraint::MinQuantumBits(b));
    }
    if query.require_constant_time {
        out.push(AtomicConstraint::ConstantTime);
    }
    if query.require_runtime_backed {
        out.push(AtomicConstraint::RuntimeBacked);
    }
    if let Some(m) = query.max_assumptions {
        out.push(AtomicConstraint::MaxAssumptions(m));
    }
    for u in &query.unknown_constraints {
        out.push(AtomicConstraint::Unknown(u.clone()));
    }
    out
}

// ---------------------------------------------------------------------------
// Theoretical Impossibility Detector (Upward-Closed)
// ---------------------------------------------------------------------------

fn check_theoretical_impossibility(query: &ResolveQuery) -> Option<ResolveOutcome> {
    let mut effective_req = query.required_caps.clone();
    match query.threat {
        Some(ThreatLevel::Unbounded) => {
            if !effective_req.contains(&CapTag::UnconditionalIt) {
                effective_req.push(CapTag::UnconditionalIt);
            }
        }
        Some(ThreatLevel::Qpt) => {
            if !effective_req.contains(&CapTag::PqSafe) {
                effective_req.push(CapTag::PqSafe);
            }
        }
        _ => {}
    }
    let req_closure = expand_cap_closure(&effective_req);

    // 1. Contradictory `properties` vs `forbid` (including transitive implications)
    for &forb in &query.forbidden_caps {
        if req_closure.contains(&forb) {
            return Some(ResolveOutcome::Impossible {
                code: "E_RESOLVE_IMPOSSIBLE_SPEC".to_string(),
                theorem_ref: "Logical Contradiction (properties ∩ forbid != ∅)".to_string(),
                reason: format!(
                    "Required properties (under monotonic closure) imply {}, which is explicitly forbidden",
                    forb.label()
                ),
            });
        }
    }

    // 2. Quantum-broken + PQ-safe / QPT / positive quantum bits contradiction
    if req_closure.contains(&CapTag::QuantumBroken)
        && (req_closure.contains(&CapTag::PqSafe)
            || matches!(query.threat, Some(ThreatLevel::Qpt | ThreatLevel::Unbounded))
            || query.min_quantum_bits.is_some_and(|b| b > 0))
    {
        return Some(ResolveOutcome::Impossible {
            code: "E_RESOLVE_IMPOSSIBLE_SPEC".to_string(),
            theorem_ref: "Quantum Security Contradiction (Shor-broken vs Post-Quantum)".to_string(),
            reason: "A primitive cannot simultaneously be QUANTUM_BROKEN and satisfy post-quantum / QPT security".to_string(),
        });
    }

    // 3. Deterministic encryption + IND-CPA impossibility (Goldwasser-Micali 1984)
    let is_det = req_closure.contains(&CapTag::Deterministic)
        || query.required_views.contains(&ViewTrait::DeterministicApi);
    let is_enc_ind_cpa = req_closure.contains(&CapTag::IndCpa)
        && !query.required_views.contains(&ViewTrait::PublicNonce);
    // Note: deterministic encryption (no nonce/randomness) cannot achieve IND-CPA.
    // Even if PublicNonce is present, explicitly requesting `CapTag::Deterministic` + `IND_CPA`
    // is a direct theoretical contradiction!
    if (req_closure.contains(&CapTag::Deterministic) && req_closure.contains(&CapTag::IndCpa))
        || (is_det && is_enc_ind_cpa)
    {
        return Some(ResolveOutcome::Impossible {
            code: "E_RESOLVE_IMPOSSIBLE_SPEC".to_string(),
            theorem_ref: "Goldwasser-Micali (1984): Deterministic Encryption vs IND-CPA".to_string(),
            reason: "Deterministic encryption leaks equality of repeated plaintexts and can never satisfy IND-CPA (or IND-CCA/AEAD)".to_string(),
        });
    }

    // 4. Unconditionally secure publicly verifiable digital signatures impossibility
    let has_pub_ver_sig = req_closure.contains(&CapTag::PublicVerifiableSig)
        || (req_closure.contains(&CapTag::DigitalSignature)
            && query.required_views.contains(&ViewTrait::PubliclyVerifiable));
    if has_pub_ver_sig && req_closure.contains(&CapTag::UnconditionalIt) {
        return Some(ResolveOutcome::Impossible {
            code: "E_RESOLVE_IMPOSSIBLE_SPEC".to_string(),
            theorem_ref: "Chaum-Roijakkers / Information-Theoretic Signature Bound".to_string(),
            reason: "Publicly verifiable digital signatures cannot achieve unconditional (information-theoretic) security against an unbounded adversary".to_string(),
        });
    }

    // 5. Public-key cryptography + Unconditional IT impossibility
    if req_closure.contains(&CapTag::PublicKey) && req_closure.contains(&CapTag::UnconditionalIt) {
        return Some(ResolveOutcome::Impossible {
            code: "E_RESOLVE_IMPOSSIBLE_SPEC".to_string(),
            theorem_ref: "Diffie-Hellman / Impagliazzo-Rudich: Public-Key vs Unconditional Security".to_string(),
            reason: "Public-key primitives cannot be unconditionally (information-theoretically) secure against an unbounded adversary who can invert the public key".to_string(),
        });
    }

    // 6. Shannon's Perfect Secrecy key-length theorem
    if req_closure.contains(&CapTag::PerfectSecrecy)
        && req_closure.contains(&CapTag::KeyShorterThanMsg)
    {
        return Some(ResolveOutcome::Impossible {
            code: "E_RESOLVE_IMPOSSIBLE_SPEC".to_string(),
            theorem_ref: "Shannon (1949): Perfect Secrecy Key-Length Theorem (|K| >= |M|)".to_string(),
            reason: "Perfect secrecy is information-theoretically impossible when the key is shorter than the message (H(K) < H(M))".to_string(),
        });
    }

    // 7. Two-time pad impossibility on Stream OTP
    if req_closure.contains(&CapTag::TwoTimePadSafe) && req_closure.contains(&CapTag::StreamOtp) {
        return Some(ResolveOutcome::Impossible {
            code: "E_RESOLVE_IMPOSSIBLE_SPEC".to_string(),
            theorem_ref: "Vernam / Shannon OTP Key-Reuse Theorem (Two-Time Pad)".to_string(),
            reason: "Reusing a one-time pad keystream leaks m1 XOR m2; a stream OTP can never be two-time-pad safe".to_string(),
        });
    }

    // 8. Mutually exclusive operational views
    const EXCLUSIVE_VIEWS: &[(ViewTrait, ViewTrait)] = &[
        (ViewTrait::Stateless, ViewTrait::Stateful),
        (ViewTrait::DeterministicApi, ViewTrait::RandomizedApi),
        (ViewTrait::Keyed, ViewTrait::Unkeyed),
        (ViewTrait::Interactive, ViewTrait::NonInteractive),
    ];
    for &(a, b) in EXCLUSIVE_VIEWS {
        if query.required_views.contains(&a) && query.required_views.contains(&b) {
            return Some(ResolveOutcome::Impossible {
                code: "E_RESOLVE_IMPOSSIBLE_SPEC".to_string(),
                theorem_ref: "Operational Interface Contradiction".to_string(),
                reason: format!(
                    "Mutually exclusive view traits '{}' and '{}' cannot be satisfied simultaneously",
                    a.label(),
                    b.label()
                ),
            });
        }
    }

    None
}

// ---------------------------------------------------------------------------
// Exact Minimal Unsatisfiable Subset (MUS) Computation
// ---------------------------------------------------------------------------

fn pool_has_match(pool: &[CandidateView], constraints: &[AtomicConstraint]) -> bool {
    pool.iter()
        .any(|cand| constraints.iter().all(|c| c.satisfied_by(cand)))
}

/// Exact destructive MUS extraction: returns a subset-minimal set of constraints
/// that has 0 satisfying candidates in `pool`, while removing any single element
/// yields >= 1 satisfying candidate.
fn compute_exact_mus(pool: &[CandidateView], constraints: &[AtomicConstraint]) -> Vec<String> {
    if constraints.is_empty() || pool_has_match(pool, constraints) {
        return Vec::new();
    }
    let mut active: Vec<AtomicConstraint> = constraints.to_vec();
    let mut i = 0usize;
    while i < active.len() {
        let mut trial = Vec::with_capacity(active.len() - 1);
        trial.extend_from_slice(&active[..i]);
        trial.extend_from_slice(&active[i + 1..]);
        if !pool_has_match(pool, &trial) {
            active.remove(i);
        } else {
            i += 1;
        }
    }
    active.iter().map(AtomicConstraint::describe).collect()
}

// ---------------------------------------------------------------------------
// Core Deterministic Resolver
// ---------------------------------------------------------------------------

/// Deterministically resolve a property-directed [`ResolveQuery`] against the
/// stdlib primitive registry (and optionally curated combinators).
pub fn resolve_primitive(query: &ResolveQuery) -> ResolveOutcome {
    // 1. Theoretical impossibility gate (always checked first, upward-closed)
    if let Some(impossible) = check_theoretical_impossibility(query) {
        return impossible;
    }

    let constraints = decompose_constraints(query);

    // Build primary candidate pool
    let mut primary_pool: Vec<CandidateView> = all_primitives()
        .iter()
        .filter(|p| query.allow_legacy || p.status == PrimitiveStatus::Recommended)
        .map(CandidateView::from_primitive)
        .collect();

    if query.allow_combinators {
        primary_pool.extend(CURATED_COMBINATORS.iter().map(CandidateView::from_combinator));
    }

    // 2. Hard-constraint filter
    let mut matched: Vec<&CandidateView> = primary_pool
        .iter()
        .filter(|cand| constraints.iter().all(|c| c.satisfied_by(cand)))
        .collect();

    if !matched.is_empty() {
        // 3. Deterministic transparent ranker
        matched.sort_by_key(|c| c.rank_key());
        let candidates = matched
            .into_iter()
            .enumerate()
            .map(|(idx, c)| c.to_ranked(idx + 1))
            .collect();
        return ResolveOutcome::Resolved { candidates };
    }

    // 4. Three-way unsatisfiable diagnosis: check LegacyOnly before NoMatch
    if !query.allow_legacy {
        let legacy_pool: Vec<CandidateView> = all_primitives()
            .iter()
            .filter(|p| p.status != PrimitiveStatus::Recommended)
            .map(CandidateView::from_primitive)
            .collect();
        let mut legacy_matched: Vec<&CandidateView> = legacy_pool
            .iter()
            .filter(|cand| constraints.iter().all(|c| c.satisfied_by(cand)))
            .collect();
        if !legacy_matched.is_empty() {
            legacy_matched.sort_by_key(|c| c.rank_key());
            let names: Vec<&str> = legacy_matched.iter().map(|c| c.name).collect();
            let legacy_candidates = legacy_matched
                .into_iter()
                .enumerate()
                .map(|(idx, c)| c.to_ranked(idx + 1))
                .collect();
            return ResolveOutcome::LegacyOnly {
                code: "E_RESOLVE_LEGACY_ONLY".to_string(),
                legacy_candidates,
                reason: format!(
                    "No recommended primitive satisfies this query; matches exist only in legacy/broken primitives ({}). Pass --allow-legacy (or @allow(legacy_primitive)) only for educational/cryptanalysis scenarios.",
                    names.join(", ")
                ),
            };
        }
    }

    // 5. NoMatch: exact MUS + near-miss rejection diagnostics
    let minimal_unsat_subset = compute_exact_mus(&primary_pool, &constraints);

    let mut scored_misses: Vec<(usize, &CandidateView, Vec<String>)> = primary_pool
        .iter()
        .map(|cand| {
            let failed: Vec<String> = constraints
                .iter()
                .filter(|c| !c.satisfied_by(cand))
                .map(AtomicConstraint::describe)
                .collect();
            (failed.len(), cand, failed)
        })
        .collect();
    scored_misses.sort_by_key(|(n_fail, cand, _)| (*n_fail, cand.rank_key()));

    let min_fail = scored_misses.first().map(|(n, _, _)| *n).unwrap_or(0);
    let mut rejected_near_misses: Vec<RejectedCandidate> = Vec::new();
    let mut seen_signatures: BTreeSet<Vec<String>> = BTreeSet::new();
    let mut overflow: Vec<RejectedCandidate> = Vec::new();

    for (n, cand, failed_constraints) in scored_misses {
        if n > min_fail.saturating_add(1) {
            break;
        }
        let rec = RejectedCandidate {
            name: cand.name.to_string(),
            kind: cand.kind,
            is_combinator: cand.is_combinator,
            status: cand.status,
            failed_constraints: failed_constraints.clone(),
        };
        // Prioritize covering each distinct failed-constraint signature among closest misses
        // so domain-matched near misses (e.g., BLS12_381 failing only threat(QPT)) are always shown.
        if seen_signatures.insert(failed_constraints) {
            rejected_near_misses.push(rec);
        } else {
            overflow.push(rec);
        }
        if rejected_near_misses.len() >= 8 {
            break;
        }
    }
    for rec in overflow {
        if rejected_near_misses.len() >= 5 {
            break;
        }
        rejected_near_misses.push(rec);
    }

    let reason = if minimal_unsat_subset.is_empty() {
        "No primitive in the stdlib catalog satisfies all constraints.".to_string()
    } else {
        format!(
            "No primitive in the stdlib catalog satisfies all constraints; minimal unsatisfiable subset: [{}]",
            minimal_unsat_subset.join(", ")
        )
    };

    ResolveOutcome::NoMatch {
        code: "E_RESOLVE_NO_MATCH".to_string(),
        minimal_unsat_subset,
        rejected_near_misses,
        reason,
    }
}

// ---------------------------------------------------------------------------
// Program-Level Stub Extraction & L3 Pinning Gate
// ---------------------------------------------------------------------------

/// Extract all constrained `TopDecl::Stub` declarations from a parsed `.oven` AST,
/// enforce L3 strict pinning (`E_L3_UNPINNED_AUTO_RESOLVE`), and resolve each stub.
pub fn resolve_program_stubs(program: &SourceFile, opts: &ResolveOptions) -> ProgramResolveReport {
    let all_decls = collect_all_top_decls(&program.items);
    let level = all_decls
        .iter()
        .find_map(|d| match d.node {
            TopDecl::Level(lvl) => Some(lvl),
            _ => None,
        })
        .unwrap_or(Level::L1);

    let mut entries = Vec::new();
    let mut diagnostics = Vec::new();

    for decl in all_decls {
        if let TopDecl::Stub {
            name,
            ty,
            constraints,
            ..
        } = &decl.node
        {
            if constraints.is_empty() {
                continue;
            }

            if level == Level::L3 && opts.strict && opts.auto_resolve {
                diagnostics.push(
                    DiagnosticEnvelope::error(
                        "E_L3_UNPINNED_AUTO_RESOLVE",
                        OvenVerdict::Underbaked,
                        decl.span,
                        format!(
                            "L3 strict mode forbids auto-resolving unpinned stub '{name}'; pin a concrete primitive before L3 certification"
                        ),
                    )
                    .with_cause(BurnCause::CapabilityGap)
                    .with_repair(format!(
                        "Pin '{name}' to a concrete primitive (e.g., via `import std.crypto.<Prim>` or an explicit lockfile binding) before running L3 strict certification."
                    )),
                );
            }

            let query = ResolveQuery::from_stub(name, ty.as_ref(), constraints, opts);
            let outcome = resolve_primitive(&query);

            match &outcome {
                ResolveOutcome::Resolved { .. } => {}
                ResolveOutcome::Impossible {
                    code,
                    theorem_ref,
                    reason,
                } => {
                    diagnostics.push(
                        DiagnosticEnvelope::error(
                            code.clone(),
                            OvenVerdict::Burnt,
                            decl.span,
                            format!(
                                "stub '{name}' specifies a theoretically impossible primitive ({theorem_ref}): {reason}"
                            ),
                        )
                        .with_cause(BurnCause::CapabilityGap)
                        .with_repair("Relax the contradictory cryptographic requirements in the stub specification."),
                    );
                }
                ResolveOutcome::LegacyOnly { code, reason, .. } => {
                    diagnostics.push(
                        DiagnosticEnvelope::error(
                            code.clone(),
                            OvenVerdict::BurntWeak,
                            decl.span,
                            format!("stub '{name}': {reason}"),
                        )
                        .with_cause(BurnCause::WeakBitSecurity)
                        .with_repair("Upgrade the stub requirements to match a modern Recommended primitive, or pass --allow-legacy for educational analysis."),
                    );
                }
                ResolveOutcome::NoMatch {
                    code,
                    minimal_unsat_subset,
                    reason,
                    ..
                } => {
                    let mut d = DiagnosticEnvelope::error(
                        code.clone(),
                        OvenVerdict::Underbaked,
                        decl.span,
                        format!("stub '{name}': {reason}"),
                    )
                    .with_cause(BurnCause::CapabilityGap);
                    if !minimal_unsat_subset.is_empty() {
                        d = d.with_repair(format!(
                            "Relax at least one constraint in the minimal unsatisfiable subset: [{}]",
                            minimal_unsat_subset.join(", ")
                        ));
                    }
                    diagnostics.push(d);
                }
            }

            entries.push(StubResolutionEntry {
                stub_name: name.clone(),
                span: decl.span,
                query,
                outcome,
            });
        }
    }

    ProgramResolveReport {
        level,
        entries,
        diagnostics,
    }
}

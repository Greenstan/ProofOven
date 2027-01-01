use proofoven_syntax::Span;
use serde::{Deserialize, Serialize};

/// Security classification for stdlib cryptographic primitives.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum PrimitiveStatus {
    Recommended,
    Legacy,
    Broken,
}

/// High-level functional family of a stdlib cryptographic primitive.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum PrimitiveKind {
    Aead,
    BlockCipher,
    StreamCipher,
    SymEncMode,
    Hash,
    Mac,
    Kdf,
    Kem,
    Pke,
    Signature,
    ThresholdSig,
    AdaptorSig,
    Group,
    PairingGroup,
    KeyExchange,
    SecretSharing,
    Zkp,
    FunctionalEnc,
    AttributeEnc,
    BroadcastEnc,
    TraitorTracing,
    PuncturedPrf,
    Vdf,
    TimeLockPuzzle,
    Oram,
    Checksum,
    ClassicalCipher,
}

impl PrimitiveKind {
    pub fn label(self) -> &'static str {
        match self {
            PrimitiveKind::Aead => "AEAD",
            PrimitiveKind::BlockCipher => "BlockCipher",
            PrimitiveKind::StreamCipher => "StreamCipher",
            PrimitiveKind::SymEncMode => "SymEncMode",
            PrimitiveKind::Hash => "Hash",
            PrimitiveKind::Mac => "MAC",
            PrimitiveKind::Kdf => "KDF",
            PrimitiveKind::Kem => "KEM",
            PrimitiveKind::Pke => "PKE",
            PrimitiveKind::Signature => "Signature",
            PrimitiveKind::ThresholdSig => "ThresholdSig",
            PrimitiveKind::AdaptorSig => "AdaptorSig",
            PrimitiveKind::Group => "Group",
            PrimitiveKind::PairingGroup => "PairingGroup",
            PrimitiveKind::KeyExchange => "KeyExchange",
            PrimitiveKind::SecretSharing => "SecretSharing",
            PrimitiveKind::Zkp => "ZKP",
            PrimitiveKind::FunctionalEnc => "FunctionalEnc",
            PrimitiveKind::AttributeEnc => "AttributeEnc",
            PrimitiveKind::BroadcastEnc => "BroadcastEnc",
            PrimitiveKind::TraitorTracing => "TraitorTracing",
            PrimitiveKind::PuncturedPrf => "PuncturedPRF",
            PrimitiveKind::Vdf => "VDF",
            PrimitiveKind::TimeLockPuzzle => "TimeLockPuzzle",
            PrimitiveKind::Oram => "ORAM",
            PrimitiveKind::Checksum => "Checksum",
            PrimitiveKind::ClassicalCipher => "ClassicalCipher",
        }
    }

    pub fn parse(raw: &str) -> Option<Self> {
        let norm = raw.trim().to_ascii_uppercase().replace('-', "_");
        match norm.as_str() {
            "AEAD" => Some(Self::Aead),
            "BLOCK_CIPHER" | "BLOCKCIPHER" => Some(Self::BlockCipher),
            "STREAM_CIPHER" | "STREAMCIPHER" => Some(Self::StreamCipher),
            "SYM_ENC_MODE" | "SYMENCMODE" => Some(Self::SymEncMode),
            "HASH" => Some(Self::Hash),
            "MAC" => Some(Self::Mac),
            "KDF" => Some(Self::Kdf),
            "KEM" => Some(Self::Kem),
            "PKE" => Some(Self::Pke),
            "SIGNATURE" | "SIG" => Some(Self::Signature),
            "THRESHOLD_SIG" | "THRESHOLDSIG" => Some(Self::ThresholdSig),
            "ADAPTOR_SIG" | "ADAPTORSIG" => Some(Self::AdaptorSig),
            "GROUP" => Some(Self::Group),
            "PAIRING_GROUP" | "PAIRINGGROUP" => Some(Self::PairingGroup),
            "KEY_EXCHANGE" | "KEYEXCHANGE" | "DH" | "ECDH" => Some(Self::KeyExchange),
            "SECRET_SHARING" | "SECRETSHARING" => Some(Self::SecretSharing),
            "ZKP" | "ZK" => Some(Self::Zkp),
            "FUNCTIONAL_ENC" | "FUNCTIONALENC" | "IPFE" => Some(Self::FunctionalEnc),
            "ATTRIBUTE_ENC" | "ATTRIBUTEENC" | "ABE" => Some(Self::AttributeEnc),
            "BROADCAST_ENC" | "BROADCASTENC" => Some(Self::BroadcastEnc),
            "TRAITOR_TRACING" | "TRAITORTRACING" => Some(Self::TraitorTracing),
            "PUNCTURED_PRF" | "PUNCTUREDPRF" | "PPRF" => Some(Self::PuncturedPrf),
            "VDF" => Some(Self::Vdf),
            "TIME_LOCK_PUZZLE" | "TIMELOCKPUZZLE" | "TLP" => Some(Self::TimeLockPuzzle),
            "ORAM" | "PATHORAM" => Some(Self::Oram),
            "CHECKSUM" => Some(Self::Checksum),
            "CLASSICAL_CIPHER" | "CLASSICALCIPHER" => Some(Self::ClassicalCipher),
            _ => None,
        }
    }
}

/// Typed cryptographic security capability and property tags.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum CapTag {
    // Symmetric encryption & AEAD
    Aead,
    IndCpa,
    IndCca,
    IndCca2,
    IntCtxt,
    IntPtxt,
    NonceMisuseResistant,
    Deterministic,
    KeyShorterThanMsg,
    TwoTimePadSafe,
    StreamOtp,

    // Hash / PRF / MAC / KDF
    CollisionResistant,
    PreimageResistant,
    SecondPreimageResistant,
    LengthExtensionImmune,
    RandomOracle,
    Prf,
    Prp,
    Mac,
    EufCma,
    SuCma,
    VarLenSafe,
    Kdf,
    MemoryHard,
    ZkFriendly,
    Xof,
    Puncturable,

    // Public-key / KEM / Signatures / Groups
    PublicKey,
    Kem,
    Pke,
    DigitalSignature,
    PublicVerifiableSig,
    Threshold,
    Adaptor,
    KeyExchange,
    PrimeOrderGroup,
    PairingFriendly,
    TrapdoorPermutation,

    // Homomorphic
    AdditiveHomomorphic,
    MultiplicativeHomomorphic,
    XorHomomorphic,

    // ZK & Secret Sharing
    ZeroKnowledge,
    Soundness,
    KnowledgeSoundness,
    Transparent,
    SecretSharing,
    ThresholdSharing,

    // Frontier / Advanced
    Broadcast,
    TraitorTracing,
    FunctionalEncryption,
    AttributeBased,
    VerifiableDelay,
    TimeLock,
    ObliviousRam,

    // Quantum / Information-Theoretic / Implementation
    PqSafe,
    QuantumBroken,
    UnconditionalIt,
    PerfectSecrecy,
    ConstantTime,
    Lightweight,
    HardwareAccelerated,
    Standardized,
}

impl CapTag {
    pub fn label(self) -> &'static str {
        match self {
            CapTag::Aead => "AEAD",
            CapTag::IndCpa => "IND_CPA",
            CapTag::IndCca => "IND_CCA",
            CapTag::IndCca2 => "IND_CCA2",
            CapTag::IntCtxt => "INT_CTXT",
            CapTag::IntPtxt => "INT_PTXT",
            CapTag::NonceMisuseResistant => "NONCE_MISUSE_RESISTANT",
            CapTag::Deterministic => "DETERMINISTIC",
            CapTag::KeyShorterThanMsg => "KEY_SHORTER_THAN_MSG",
            CapTag::TwoTimePadSafe => "TWO_TIME_PAD_SAFE",
            CapTag::StreamOtp => "STREAM_OTP",
            CapTag::CollisionResistant => "COLLISION_RESISTANT",
            CapTag::PreimageResistant => "PREIMAGE_RESISTANT",
            CapTag::SecondPreimageResistant => "SECOND_PREIMAGE_RESISTANT",
            CapTag::LengthExtensionImmune => "LENGTH_EXTENSION_IMMUNE",
            CapTag::RandomOracle => "RANDOM_ORACLE",
            CapTag::Prf => "PRF",
            CapTag::Prp => "PRP",
            CapTag::Mac => "MAC",
            CapTag::EufCma => "EUF_CMA",
            CapTag::SuCma => "SU_CMA",
            CapTag::VarLenSafe => "VAR_LEN_SAFE",
            CapTag::Kdf => "KDF",
            CapTag::MemoryHard => "MEMORY_HARD",
            CapTag::ZkFriendly => "ZK_FRIENDLY",
            CapTag::Xof => "XOF",
            CapTag::Puncturable => "PUNCTURABLE",
            CapTag::PublicKey => "PUBLIC_KEY",
            CapTag::Kem => "KEM",
            CapTag::Pke => "PKE",
            CapTag::DigitalSignature => "DIGITAL_SIGNATURE",
            CapTag::PublicVerifiableSig => "PUBLIC_VERIFIABLE_SIG",
            CapTag::Threshold => "THRESHOLD",
            CapTag::Adaptor => "ADAPTOR",
            CapTag::KeyExchange => "KEY_EXCHANGE",
            CapTag::PrimeOrderGroup => "PRIME_ORDER_GROUP",
            CapTag::PairingFriendly => "PAIRING_FRIENDLY",
            CapTag::TrapdoorPermutation => "TRAPDOOR_PERMUTATION",
            CapTag::AdditiveHomomorphic => "ADDITIVE_HOMOMORPHIC",
            CapTag::MultiplicativeHomomorphic => "MULTIPLICATIVE_HOMOMORPHIC",
            CapTag::XorHomomorphic => "XOR_HOMOMORPHIC",
            CapTag::ZeroKnowledge => "ZERO_KNOWLEDGE",
            CapTag::Soundness => "SOUNDNESS",
            CapTag::KnowledgeSoundness => "KNOWLEDGE_SOUNDNESS",
            CapTag::Transparent => "TRANSPARENT",
            CapTag::SecretSharing => "SECRET_SHARING",
            CapTag::ThresholdSharing => "THRESHOLD_SHARING",
            CapTag::Broadcast => "BROADCAST",
            CapTag::TraitorTracing => "TRAITOR_TRACING",
            CapTag::FunctionalEncryption => "FUNCTIONAL_ENCRYPTION",
            CapTag::AttributeBased => "ATTRIBUTE_BASED",
            CapTag::VerifiableDelay => "VERIFIABLE_DELAY",
            CapTag::TimeLock => "TIME_LOCK",
            CapTag::ObliviousRam => "OBLIVIOUS_RAM",
            CapTag::PqSafe => "PQ_SAFE",
            CapTag::QuantumBroken => "QUANTUM_BROKEN",
            CapTag::UnconditionalIt => "UNCONDITIONAL_IT",
            CapTag::PerfectSecrecy => "PERFECT_SECRECY",
            CapTag::ConstantTime => "CONSTANT_TIME",
            CapTag::Lightweight => "LIGHTWEIGHT",
            CapTag::HardwareAccelerated => "HARDWARE_ACCELERATED",
            CapTag::Standardized => "STANDARDIZED",
        }
    }

    pub fn parse(raw: &str) -> Option<Self> {
        let norm = raw.trim().to_ascii_uppercase().replace(['-', ' '], "_");
        match norm.as_str() {
            "AEAD" => Some(Self::Aead),
            "IND_CPA" | "CPA" => Some(Self::IndCpa),
            "IND_CCA" | "CCA" => Some(Self::IndCca),
            "IND_CCA2" | "CCA2" => Some(Self::IndCca2),
            "INT_CTXT" => Some(Self::IntCtxt),
            "INT_PTXT" => Some(Self::IntPtxt),
            "NONCE_MISUSE_RESISTANT" | "NMR" | "SIV" => Some(Self::NonceMisuseResistant),
            "DETERMINISTIC" => Some(Self::Deterministic),
            "KEY_SHORTER_THAN_MSG" | "SHORT_KEY" => Some(Self::KeyShorterThanMsg),
            "TWO_TIME_PAD_SAFE" | "KEY_REUSE_SAFE" => Some(Self::TwoTimePadSafe),
            "STREAM_OTP" | "OTP" => Some(Self::StreamOtp),
            "COLLISION_RESISTANT" | "CR" | "CRHF" => Some(Self::CollisionResistant),
            "PREIMAGE_RESISTANT" | "OWF" | "ONE_WAY" => Some(Self::PreimageResistant),
            "SECOND_PREIMAGE_RESISTANT" => Some(Self::SecondPreimageResistant),
            "LENGTH_EXTENSION_IMMUNE" | "NO_LENGTH_EXTENSION" => Some(Self::LengthExtensionImmune),
            "RANDOM_ORACLE" | "RO" => Some(Self::RandomOracle),
            "PRF" => Some(Self::Prf),
            "PRP" | "BLOCK_CIPHER" => Some(Self::Prp),
            "MAC" => Some(Self::Mac),
            "EUF_CMA" => Some(Self::EufCma),
            "SU_CMA" | "SUF_CMA" | "STRONG_UNFORGEABILITY" => Some(Self::SuCma),
            "VAR_LEN_SAFE" | "VARLEN_SAFE" => Some(Self::VarLenSafe),
            "KDF" => Some(Self::Kdf),
            "MEMORY_HARD" => Some(Self::MemoryHard),
            "ZK_FRIENDLY" | "ARITHMETIC_HASH" => Some(Self::ZkFriendly),
            "XOF" => Some(Self::Xof),
            "PUNCTURABLE" | "PPRF" => Some(Self::Puncturable),
            "PUBLIC_KEY" | "ASYMMETRIC" => Some(Self::PublicKey),
            "KEM" => Some(Self::Kem),
            "PKE" => Some(Self::Pke),
            "DIGITAL_SIGNATURE" | "SIGNATURE" | "SIG" => Some(Self::DigitalSignature),
            "PUBLIC_VERIFIABLE_SIG" | "PUBLICLY_VERIFIABLE_SIG" => Some(Self::PublicVerifiableSig),
            "THRESHOLD" | "THRESHOLD_SIG" => Some(Self::Threshold),
            "ADAPTOR" | "ADAPTOR_SIG" => Some(Self::Adaptor),
            "KEY_EXCHANGE" | "DH" | "ECDH" => Some(Self::KeyExchange),
            "PRIME_ORDER_GROUP" | "PRIME_ORDER" | "DDH_GROUP" => Some(Self::PrimeOrderGroup),
            "PAIRING_FRIENDLY" | "PAIRING" | "BILINEAR" => Some(Self::PairingFriendly),
            "TRAPDOOR_PERMUTATION" | "TDP" => Some(Self::TrapdoorPermutation),
            "ADDITIVE_HOMOMORPHIC" | "AHE" => Some(Self::AdditiveHomomorphic),
            "MULTIPLICATIVE_HOMOMORPHIC" | "MHE" => Some(Self::MultiplicativeHomomorphic),
            "XOR_HOMOMORPHIC" => Some(Self::XorHomomorphic),
            "ZERO_KNOWLEDGE" | "ZK" | "ZKP" => Some(Self::ZeroKnowledge),
            "SOUNDNESS" | "ZKP.SOUNDNESS" => Some(Self::Soundness),
            "KNOWLEDGE_SOUNDNESS" | "ZKP.KNOWLEDGESOUNDNESS" | "POK" | "EXTRACTABLE" => {
                Some(Self::KnowledgeSoundness)
            }
            "TRANSPARENT" | "NO_TRUSTED_SETUP" => Some(Self::Transparent),
            "SECRET_SHARING" | "SS" => Some(Self::SecretSharing),
            "THRESHOLD_SHARING" | "TSS" => Some(Self::ThresholdSharing),
            "BROADCAST" | "BROADCAST_ENC" => Some(Self::Broadcast),
            "TRAITOR_TRACING" => Some(Self::TraitorTracing),
            "FUNCTIONAL_ENCRYPTION" | "FE" | "IPFE" => Some(Self::FunctionalEncryption),
            "ATTRIBUTE_BASED" | "ABE" => Some(Self::AttributeBased),
            "VERIFIABLE_DELAY" | "VDF" => Some(Self::VerifiableDelay),
            "TIME_LOCK" | "TLP" => Some(Self::TimeLock),
            "OBLIVIOUS_RAM" | "ORAM" => Some(Self::ObliviousRam),
            "PQ_SAFE" | "POST_QUANTUM" | "PQ" | "QUANTUM_SAFE" => Some(Self::PqSafe),
            "QUANTUM_BROKEN" | "Q_BROKEN" | "SHOR_BROKEN" => Some(Self::QuantumBroken),
            "UNCONDITIONAL_IT" | "INFORMATION_THEORETIC" | "IT_SECURE" | "UNCONDITIONAL" => {
                Some(Self::UnconditionalIt)
            }
            "PERFECT_SECRECY" => Some(Self::PerfectSecrecy),
            "CONSTANT_TIME" | "CT" => Some(Self::ConstantTime),
            "LIGHTWEIGHT" => Some(Self::Lightweight),
            "HARDWARE_ACCELERATED" | "HW_ACCEL" => Some(Self::HardwareAccelerated),
            "STANDARDIZED" | "NIST" | "RFC" => Some(Self::Standardized),
            _ => None,
        }
    }
}

/// Operational / API / side-channel view traits for a primitive.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum ViewTrait {
    Stateless,
    Stateful,
    PublicNonce,
    AssociatedData,
    DeterministicApi,
    RandomizedApi,
    Streaming,
    Keyed,
    Unkeyed,
    Interactive,
    NonInteractive,
    VariableLength,
    FixedLength,
    SoftwareConstantTime,
    PubliclyVerifiable,
}

impl ViewTrait {
    pub fn label(self) -> &'static str {
        match self {
            ViewTrait::Stateless => "stateless",
            ViewTrait::Stateful => "stateful",
            ViewTrait::PublicNonce => "public_nonce",
            ViewTrait::AssociatedData => "associated_data",
            ViewTrait::DeterministicApi => "deterministic",
            ViewTrait::RandomizedApi => "randomized",
            ViewTrait::Streaming => "streaming",
            ViewTrait::Keyed => "keyed",
            ViewTrait::Unkeyed => "unkeyed",
            ViewTrait::Interactive => "interactive",
            ViewTrait::NonInteractive => "non_interactive",
            ViewTrait::VariableLength => "variable_length",
            ViewTrait::FixedLength => "fixed_length",
            ViewTrait::SoftwareConstantTime => "software_constant_time",
            ViewTrait::PubliclyVerifiable => "publicly_verifiable",
        }
    }

    pub fn parse(raw: &str) -> Option<Self> {
        let norm = raw.trim().to_ascii_lowercase().replace(['-', ' '], "_");
        match norm.as_str() {
            "stateless" => Some(Self::Stateless),
            "stateful" => Some(Self::Stateful),
            "public_nonce" | "nonce" => Some(Self::PublicNonce),
            "associated_data" | "aad" => Some(Self::AssociatedData),
            "deterministic" | "deterministic_api" => Some(Self::DeterministicApi),
            "randomized" | "randomized_api" => Some(Self::RandomizedApi),
            "streaming" => Some(Self::Streaming),
            "keyed" => Some(Self::Keyed),
            "unkeyed" => Some(Self::Unkeyed),
            "interactive" => Some(Self::Interactive),
            "non_interactive" | "noninteractive" => Some(Self::NonInteractive),
            "variable_length" | "varlen" => Some(Self::VariableLength),
            "fixed_length" | "fixedlen" => Some(Self::FixedLength),
            "software_constant_time" | "sw_ct" | "constant_time_sw" => {
                Some(Self::SoftwareConstantTime)
            }
            "publicly_verifiable" | "public_verify" => Some(Self::PubliclyVerifiable),
            _ => None,
        }
    }
}

/// Abstract operation & parameter-width signature for a stdlib primitive.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
pub struct SignatureSpec {
    pub ops: &'static [&'static str],
    pub key_bits: u16,
    pub nonce_bits: u16,
    pub tag_or_out_bits: u16,
}

/// Static security metadata for a stdlib cryptographic primitive.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PrimitiveInfo {
    pub name: &'static str,
    pub category: &'static str,
    pub status: PrimitiveStatus,
    pub classical_bits: &'static str,
    pub quantum_bits: &'static str,
    pub known_attacks: &'static str,
    pub replacement: &'static str,
    pub broken_assumption: &'static str,
    // Pillar 6.6 structured capability metadata
    pub kind: PrimitiveKind,
    pub caps: &'static [CapTag],
    pub views: &'static [ViewTrait],
    pub signature: SignatureSpec,
    pub classical_bits_num: u16,
    pub quantum_bits_num: u16,
    pub assumptions: &'static [&'static str],
    pub constant_time: bool,
    pub runtime_backed: bool,
    pub perf_tier: u8,
}

/// A detected import or usage of a broken or legacy primitive in an AST.
#[derive(Debug, Clone)]
pub struct LegacyPrimitiveFinding {
    pub primitive: &'static PrimitiveInfo,
    pub span: Span,
    pub context: String,
    pub in_protocol: Option<String>,
    /// Enclosing function name when the use occurs inside a helper `fn` body.
    pub in_function: Option<String>,
    pub is_import: bool,
    pub allowed_by_attr: bool,
}

/// Security classification for cryptographic, classical, and legacy primitives in ProofOven
/// (unified STD-29 display metadata shared with `proofoven-eval::stdlib::meta`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum SecurityStatus {
    Secure,
    StandardizedPqc,
    Legacy,
    Broken,
    Toy,
    Theoretical,
}

/// Structured display metadata describing a runtime-backed standard library primitive, its
/// security assumptions, concrete security levels, known attacks, detection signals, and
/// recommended replacements.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PrimitiveMeta {
    pub id: &'static str,
    pub namespace: &'static str,
    pub status: SecurityStatus,
    pub assumptions: &'static str,
    pub classical_bits: &'static str,
    pub quantum_bits: &'static str,
    pub standards: &'static str,
    pub known_attacks: &'static str,
    pub detection: &'static str,
    pub replacement: &'static str,
}

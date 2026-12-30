use proofoven_syntax::*;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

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

static STDLIB_PRIMITIVES: &[PrimitiveInfo] = &[
    // --- Recommended modern primitives ---
    PrimitiveInfo {
        name: "AES128",
        category: "Symmetric Block Cipher",
        status: PrimitiveStatus::Recommended,
        classical_bits: "128 bits",
        quantum_bits: "64 bits (Grover)",
        known_attacks: "Biclique (~126.1 bits, theoretical); use inside an AEAD mode such as AES_GCM",
        replacement: "None (NIST FIPS 197; pair with GCM/CTR-HMAC for encryption, or AES256 for 128-bit PQ)",
        broken_assumption: "",
        kind: PrimitiveKind::BlockCipher,
        caps: &[
            CapTag::Prp,
            CapTag::PqSafe,
            CapTag::ConstantTime,
            CapTag::HardwareAccelerated,
            CapTag::Standardized,
        ],
        views: &[
            ViewTrait::Stateless,
            ViewTrait::Keyed,
            ViewTrait::FixedLength,
            ViewTrait::DeterministicApi,
        ],
        signature: SignatureSpec {
            ops: &["encrypt_block", "decrypt_block"],
            key_bits: 128,
            nonce_bits: 0,
            tag_or_out_bits: 128,
        },
        classical_bits_num: 128,
        quantum_bits_num: 64,
        assumptions: &["AES128-PRP"],
        constant_time: true,
        runtime_backed: true,
        perf_tier: 1,
    },
    PrimitiveInfo {
        name: "AES256",
        category: "Symmetric Block Cipher",
        status: PrimitiveStatus::Recommended,
        classical_bits: "256 bits",
        quantum_bits: "128 bits (Grover)",
        known_attacks: "Related-key attacks (theoretical); no practical single-key attacks",
        replacement: "None (NIST FIPS 197; pair with AES_GCM for authenticated encryption)",
        broken_assumption: "",
        kind: PrimitiveKind::BlockCipher,
        caps: &[
            CapTag::Prp,
            CapTag::PqSafe,
            CapTag::ConstantTime,
            CapTag::HardwareAccelerated,
            CapTag::Standardized,
        ],
        views: &[
            ViewTrait::Stateless,
            ViewTrait::Keyed,
            ViewTrait::FixedLength,
            ViewTrait::DeterministicApi,
        ],
        signature: SignatureSpec {
            ops: &["encrypt_block", "decrypt_block"],
            key_bits: 256,
            nonce_bits: 0,
            tag_or_out_bits: 128,
        },
        classical_bits_num: 256,
        quantum_bits_num: 128,
        assumptions: &["AES256-PRP"],
        constant_time: true,
        runtime_backed: true,
        perf_tier: 1,
    },
    PrimitiveInfo {
        name: "AES_GCM",
        category: "Authenticated Encryption (AEAD)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "128 bits (96-bit nonce)",
        quantum_bits: "64 bits (Grover)",
        known_attacks: "Catastrophic GHASH forgery & keystream reuse if a nonce is ever reused",
        replacement: "None (NIST SP 800-38D; use AES_GCM_SIV or XChaCha20Poly1305 for nonce-misuse resistance)",
        broken_assumption: "",
        kind: PrimitiveKind::Aead,
        caps: &[
            CapTag::Aead,
            CapTag::PqSafe,
            CapTag::HardwareAccelerated,
            CapTag::Standardized,
        ],
        views: &[
            ViewTrait::Stateless,
            ViewTrait::PublicNonce,
            ViewTrait::AssociatedData,
            ViewTrait::Keyed,
            ViewTrait::VariableLength,
        ],
        signature: SignatureSpec {
            ops: &["encrypt", "decrypt"],
            key_bits: 128,
            nonce_bits: 96,
            tag_or_out_bits: 128,
        },
        classical_bits_num: 128,
        quantum_bits_num: 64,
        assumptions: &["AES-PRP"],
        constant_time: false,
        runtime_backed: true,
        perf_tier: 1,
    },
    PrimitiveInfo {
        name: "ChaCha20",
        category: "Stream Cipher",
        status: PrimitiveStatus::Recommended,
        classical_bits: "256 bits",
        quantum_bits: "128 bits (Grover)",
        known_attacks: "No practical attacks on full 20 rounds; pair with Poly1305 for authentication",
        replacement: "None (IETF RFC 8439; prefer ChaCha20_Poly1305 for AEAD)",
        broken_assumption: "",
        kind: PrimitiveKind::StreamCipher,
        caps: &[
            CapTag::IndCpa,
            CapTag::Prf,
            CapTag::PqSafe,
            CapTag::ConstantTime,
            CapTag::Standardized,
        ],
        views: &[
            ViewTrait::Stateless,
            ViewTrait::PublicNonce,
            ViewTrait::Keyed,
            ViewTrait::Streaming,
            ViewTrait::VariableLength,
            ViewTrait::SoftwareConstantTime,
        ],
        signature: SignatureSpec {
            ops: &["encrypt", "decrypt", "keystream"],
            key_bits: 256,
            nonce_bits: 96,
            tag_or_out_bits: 0,
        },
        classical_bits_num: 256,
        quantum_bits_num: 128,
        assumptions: &["ChaCha20-PRF"],
        constant_time: true,
        runtime_backed: true,
        perf_tier: 1,
    },
    PrimitiveInfo {
        name: "ChaCha20_Poly1305",
        category: "Authenticated Encryption (AEAD)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "256 bits",
        quantum_bits: "128 bits (Grover)",
        known_attacks: "Nonce reuse breaks confidentiality and Poly1305 one-time key; constant-time in software",
        replacement: "None (IETF RFC 8439 standard AEAD)",
        broken_assumption: "",
        kind: PrimitiveKind::Aead,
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
            ViewTrait::SoftwareConstantTime,
        ],
        signature: SignatureSpec {
            ops: &["encrypt", "decrypt"],
            key_bits: 256,
            nonce_bits: 96,
            tag_or_out_bits: 128,
        },
        classical_bits_num: 256,
        quantum_bits_num: 128,
        assumptions: &["ChaCha20-PRF"],
        constant_time: true,
        runtime_backed: true,
        perf_tier: 1,
    },
    PrimitiveInfo {
        name: "Ascon",
        category: "Lightweight Authenticated Encryption (AEAD) & Sponge Hash",
        status: PrimitiveStatus::Recommended,
        classical_bits: "128 bits",
        quantum_bits: "64 bits (Grover)",
        known_attacks: "Nonce reuse breaks confidentiality and forgery security; side-channel resistant permutation",
        replacement: "None (NIST SP 800-232 Lightweight Cryptography standard)",
        broken_assumption: "",
        kind: PrimitiveKind::Aead,
        caps: &[
            CapTag::Aead,
            CapTag::Lightweight,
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
            ViewTrait::SoftwareConstantTime,
        ],
        signature: SignatureSpec {
            ops: &["encrypt", "decrypt", "hash"],
            key_bits: 128,
            nonce_bits: 128,
            tag_or_out_bits: 128,
        },
        classical_bits_num: 128,
        quantum_bits_num: 64,
        assumptions: &["Ascon-Permutation"],
        constant_time: true,
        runtime_backed: true,
        perf_tier: 1,
    },
    PrimitiveInfo {
        name: "SPECK",
        category: "Lightweight ARX Block Cipher",
        status: PrimitiveStatus::Recommended,
        classical_bits: "128 bits",
        quantum_bits: "64 bits (Grover)",
        known_attacks: "Reduced-round differential attacks; use inside an authenticated mode for encryption",
        replacement: "Use Ascon or AES_GCM for authenticated encryption",
        broken_assumption: "",
        kind: PrimitiveKind::BlockCipher,
        caps: &[
            CapTag::Prp,
            CapTag::Lightweight,
            CapTag::PqSafe,
            CapTag::ConstantTime,
        ],
        views: &[
            ViewTrait::Stateless,
            ViewTrait::Keyed,
            ViewTrait::FixedLength,
            ViewTrait::DeterministicApi,
            ViewTrait::SoftwareConstantTime,
        ],
        signature: SignatureSpec {
            ops: &["encrypt_block", "decrypt_block"],
            key_bits: 128,
            nonce_bits: 0,
            tag_or_out_bits: 128,
        },
        classical_bits_num: 128,
        quantum_bits_num: 64,
        assumptions: &["SPECK-PRP"],
        constant_time: true,
        runtime_backed: true,
        perf_tier: 1,
    },
    PrimitiveInfo {
        name: "AES_CMAC",
        category: "Message Authentication Code (Block-Cipher CMAC)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "128 bits (key) / 64 bits (block birthday)",
        quantum_bits: "64 bits (Grover)",
        known_attacks: "Birthday forgery after ~2^64 blocks; safe for variable-length messages unlike raw CBC-MAC",
        replacement: "None (NIST SP 800-38B / RFC 4493 standard MAC; pair with AES_GCM or HMAC_SHA256 for 128-bit tag margin)",
        broken_assumption: "",
        kind: PrimitiveKind::Mac,
        caps: &[
            CapTag::Mac,
            CapTag::EufCma,
            CapTag::Prf,
            CapTag::VarLenSafe,
            CapTag::PqSafe,
            CapTag::ConstantTime,
            CapTag::HardwareAccelerated,
            CapTag::Standardized,
        ],
        views: &[
            ViewTrait::Stateless,
            ViewTrait::Keyed,
            ViewTrait::DeterministicApi,
            ViewTrait::VariableLength,
        ],
        signature: SignatureSpec {
            ops: &["mac", "verify"],
            key_bits: 128,
            nonce_bits: 0,
            tag_or_out_bits: 128,
        },
        classical_bits_num: 128,
        quantum_bits_num: 64,
        assumptions: &["AES-PRP"],
        constant_time: true,
        runtime_backed: true,
        perf_tier: 1,
    },
    PrimitiveInfo {
        name: "AES_CTR",
        category: "Unauthenticated Symmetric Confidentiality Mode (CTR)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "128–256 bits confidentiality only (0 bits integrity without MAC)",
        quantum_bits: "64–128 bits confidentiality (Grover)",
        known_attacks: "Malleable bit-flipping without MAC/AEAD; catastrophic keystream reuse if IV/counter is ever repeated",
        replacement: "Use AES_GCM or ChaCha20_Poly1305, or pair AES_CTR with HMAC_SHA256 / AES_CMAC (Encrypt-then-MAC)",
        broken_assumption: "",
        kind: PrimitiveKind::SymEncMode,
        caps: &[
            CapTag::IndCpa,
            CapTag::PqSafe,
            CapTag::ConstantTime,
            CapTag::HardwareAccelerated,
            CapTag::Standardized,
        ],
        views: &[
            ViewTrait::Stateless,
            ViewTrait::PublicNonce,
            ViewTrait::Keyed,
            ViewTrait::Streaming,
            ViewTrait::VariableLength,
        ],
        signature: SignatureSpec {
            ops: &["encrypt", "decrypt"],
            key_bits: 128,
            nonce_bits: 128,
            tag_or_out_bits: 0,
        },
        classical_bits_num: 128,
        quantum_bits_num: 64,
        assumptions: &["AES-PRP"],
        constant_time: true,
        runtime_backed: true,
        perf_tier: 1,
    },
    PrimitiveInfo {
        name: "AES_CFB",
        category: "Unauthenticated Symmetric Confidentiality Mode (CFB)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "128–256 bits confidentiality only (0 bits integrity without MAC)",
        quantum_bits: "64–128 bits confidentiality (Grover)",
        known_attacks: "Malleable without MAC/AEAD; IV reuse leaks XOR of first plaintext blocks",
        replacement: "Use AES_GCM or ChaCha20_Poly1305, or pair AES_CFB with HMAC_SHA256 / AES_CMAC (Encrypt-then-MAC)",
        broken_assumption: "",
        kind: PrimitiveKind::SymEncMode,
        caps: &[
            CapTag::IndCpa,
            CapTag::PqSafe,
            CapTag::ConstantTime,
            CapTag::Standardized,
        ],
        views: &[
            ViewTrait::Stateless,
            ViewTrait::PublicNonce,
            ViewTrait::Keyed,
            ViewTrait::VariableLength,
        ],
        signature: SignatureSpec {
            ops: &["encrypt", "decrypt"],
            key_bits: 128,
            nonce_bits: 128,
            tag_or_out_bits: 0,
        },
        classical_bits_num: 128,
        quantum_bits_num: 64,
        assumptions: &["AES-PRP"],
        constant_time: true,
        runtime_backed: true,
        perf_tier: 2,
    },
    PrimitiveInfo {
        name: "AES_OFB",
        category: "Unauthenticated Symmetric Confidentiality Mode (OFB)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "128–256 bits confidentiality only (0 bits integrity without MAC)",
        quantum_bits: "64–128 bits confidentiality (Grover)",
        known_attacks: "Malleable bit-flipping without MAC/AEAD; IV reuse causes full keystream reuse",
        replacement: "Use AES_GCM or ChaCha20_Poly1305, or pair AES_OFB with HMAC_SHA256 / AES_CMAC (Encrypt-then-MAC)",
        broken_assumption: "",
        kind: PrimitiveKind::SymEncMode,
        caps: &[
            CapTag::IndCpa,
            CapTag::PqSafe,
            CapTag::ConstantTime,
            CapTag::Standardized,
        ],
        views: &[
            ViewTrait::Stateless,
            ViewTrait::PublicNonce,
            ViewTrait::Keyed,
            ViewTrait::Streaming,
            ViewTrait::VariableLength,
        ],
        signature: SignatureSpec {
            ops: &["encrypt", "decrypt"],
            key_bits: 128,
            nonce_bits: 128,
            tag_or_out_bits: 0,
        },
        classical_bits_num: 128,
        quantum_bits_num: 64,
        assumptions: &["AES-PRP"],
        constant_time: true,
        runtime_backed: true,
        perf_tier: 2,
    },
    PrimitiveInfo {
        name: "SHA256",
        category: "Cryptographic Hash",
        status: PrimitiveStatus::Recommended,
        classical_bits: "128 bits (collision) / 256 bits (preimage)",
        quantum_bits: "85–128 bits (collision) / 128 bits (Grover preimage)",
        known_attacks: "Length-extension on raw Merkle-Damgard construction (use HMAC_SHA256 for MACs)",
        replacement: "None (NIST FIPS 180-4; BLAKE3 or SHA3_256 for length-extension immunity)",
        broken_assumption: "",
        kind: PrimitiveKind::Hash,
        caps: &[
            CapTag::CollisionResistant,
            CapTag::RandomOracle,
            CapTag::PqSafe,
            CapTag::ConstantTime,
            CapTag::HardwareAccelerated,
            CapTag::Standardized,
        ],
        views: &[
            ViewTrait::Stateless,
            ViewTrait::Unkeyed,
            ViewTrait::DeterministicApi,
            ViewTrait::VariableLength,
            ViewTrait::SoftwareConstantTime,
        ],
        signature: SignatureSpec {
            ops: &["hash"],
            key_bits: 0,
            nonce_bits: 0,
            tag_or_out_bits: 256,
        },
        classical_bits_num: 128,
        quantum_bits_num: 85,
        assumptions: &["SHA256-CR"],
        constant_time: true,
        runtime_backed: true,
        perf_tier: 1,
    },
    PrimitiveInfo {
        name: "SHA512",
        category: "Cryptographic Hash",
        status: PrimitiveStatus::Recommended,
        classical_bits: "256 bits (collision) / 512 bits (preimage)",
        quantum_bits: "170–256 bits (collision) / 256 bits (Grover preimage)",
        known_attacks: "Length-extension on raw Merkle-Damgard construction; no practical collision attacks",
        replacement: "None (NIST FIPS 180-4)",
        broken_assumption: "",
        kind: PrimitiveKind::Hash,
        caps: &[
            CapTag::CollisionResistant,
            CapTag::RandomOracle,
            CapTag::PqSafe,
            CapTag::ConstantTime,
            CapTag::Standardized,
        ],
        views: &[
            ViewTrait::Stateless,
            ViewTrait::Unkeyed,
            ViewTrait::DeterministicApi,
            ViewTrait::VariableLength,
            ViewTrait::SoftwareConstantTime,
        ],
        signature: SignatureSpec {
            ops: &["hash"],
            key_bits: 0,
            nonce_bits: 0,
            tag_or_out_bits: 512,
        },
        classical_bits_num: 256,
        quantum_bits_num: 170,
        assumptions: &["SHA512-CR"],
        constant_time: true,
        runtime_backed: false,
        perf_tier: 1,
    },
    PrimitiveInfo {
        name: "SHA3_256",
        category: "Cryptographic Hash (Keccak Sponge)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "128 bits (collision) / 256 bits (preimage)",
        quantum_bits: "85–128 bits (collision) / 128 bits (Grover preimage)",
        known_attacks: "Immune to length-extension attacks; no practical attacks on full 24-round Keccak-f[1600]",
        replacement: "None (NIST FIPS 202 standard)",
        broken_assumption: "",
        kind: PrimitiveKind::Hash,
        caps: &[
            CapTag::CollisionResistant,
            CapTag::LengthExtensionImmune,
            CapTag::RandomOracle,
            CapTag::PqSafe,
            CapTag::ConstantTime,
            CapTag::Standardized,
        ],
        views: &[
            ViewTrait::Stateless,
            ViewTrait::Unkeyed,
            ViewTrait::DeterministicApi,
            ViewTrait::VariableLength,
            ViewTrait::SoftwareConstantTime,
        ],
        signature: SignatureSpec {
            ops: &["hash"],
            key_bits: 0,
            nonce_bits: 0,
            tag_or_out_bits: 256,
        },
        classical_bits_num: 128,
        quantum_bits_num: 85,
        assumptions: &["Keccak-Sponge"],
        constant_time: true,
        runtime_backed: true,
        perf_tier: 2,
    },
    PrimitiveInfo {
        name: "SHA3_512",
        category: "Cryptographic Hash (Keccak Sponge)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "256 bits (collision) / 512 bits (preimage)",
        quantum_bits: "170–256 bits (collision) / 256 bits (Grover preimage)",
        known_attacks: "Immune to length-extension attacks; no practical attacks",
        replacement: "None (NIST FIPS 202 standard)",
        broken_assumption: "",
        kind: PrimitiveKind::Hash,
        caps: &[
            CapTag::CollisionResistant,
            CapTag::LengthExtensionImmune,
            CapTag::RandomOracle,
            CapTag::PqSafe,
            CapTag::ConstantTime,
            CapTag::Standardized,
        ],
        views: &[
            ViewTrait::Stateless,
            ViewTrait::Unkeyed,
            ViewTrait::DeterministicApi,
            ViewTrait::VariableLength,
            ViewTrait::SoftwareConstantTime,
        ],
        signature: SignatureSpec {
            ops: &["hash"],
            key_bits: 0,
            nonce_bits: 0,
            tag_or_out_bits: 512,
        },
        classical_bits_num: 256,
        quantum_bits_num: 170,
        assumptions: &["Keccak-Sponge"],
        constant_time: true,
        runtime_backed: false,
        perf_tier: 2,
    },
    PrimitiveInfo {
        name: "BLAKE3",
        category: "Cryptographic Hash / XOF / PRF",
        status: PrimitiveStatus::Recommended,
        classical_bits: "128 bits (collision) / 256 bits (preimage & PRF)",
        quantum_bits: "85–128 bits (collision) / 128 bits (Grover preimage)",
        known_attacks: "No practical attacks; immune to length-extension, supports keyed MAC & KDF modes",
        replacement: "None (modern high-speed Merkle-tree hash)",
        broken_assumption: "",
        kind: PrimitiveKind::Hash,
        caps: &[
            CapTag::CollisionResistant,
            CapTag::LengthExtensionImmune,
            CapTag::RandomOracle,
            CapTag::Prf,
            CapTag::Kdf,
            CapTag::Xof,
            CapTag::PqSafe,
            CapTag::ConstantTime,
        ],
        views: &[
            ViewTrait::Stateless,
            ViewTrait::Unkeyed,
            ViewTrait::Keyed,
            ViewTrait::DeterministicApi,
            ViewTrait::Streaming,
            ViewTrait::VariableLength,
            ViewTrait::SoftwareConstantTime,
        ],
        signature: SignatureSpec {
            ops: &["hash", "keyed_hash", "derive_key"],
            key_bits: 256,
            nonce_bits: 0,
            tag_or_out_bits: 256,
        },
        classical_bits_num: 128,
        quantum_bits_num: 85,
        assumptions: &["BLAKE3-Compression"],
        constant_time: true,
        runtime_backed: true,
        perf_tier: 1,
    },
    PrimitiveInfo {
        name: "MLKEM",
        category: "Post-Quantum KEM (Module-LWE)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "118–256 bits (ML-KEM-512/768/1024 Core-SVP)",
        quantum_bits: "107–232 bits (post-quantum secure)",
        known_attacks: "No practical attacks; lattice Core-SVP / BKZ sieving determines concrete parameters",
        replacement: "None (NIST FIPS 203 post-quantum KEM standard)",
        broken_assumption: "",
        kind: PrimitiveKind::Kem,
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
        signature: SignatureSpec {
            ops: &["keygen", "encaps", "decaps"],
            key_bits: 256,
            nonce_bits: 0,
            tag_or_out_bits: 256,
        },
        classical_bits_num: 192,
        quantum_bits_num: 164,
        assumptions: &["MLWE"],
        constant_time: true,
        runtime_backed: true,
        perf_tier: 2,
    },
    PrimitiveInfo {
        name: "MLDSA",
        category: "Post-Quantum Digital Signature (Module-LWE/SIS)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "128–256 bits (ML-DSA-44/65/87)",
        quantum_bits: "115–230 bits (post-quantum secure)",
        known_attacks: "No practical attacks; protect signing randomness / hedged deterministic mode",
        replacement: "None (NIST FIPS 204 post-quantum signature standard)",
        broken_assumption: "",
        kind: PrimitiveKind::Signature,
        caps: &[
            CapTag::DigitalSignature,
            CapTag::SuCma,
            CapTag::PqSafe,
            CapTag::ConstantTime,
            CapTag::Standardized,
        ],
        views: &[
            ViewTrait::Stateless,
            ViewTrait::VariableLength,
            ViewTrait::SoftwareConstantTime,
            ViewTrait::PubliclyVerifiable,
        ],
        signature: SignatureSpec {
            ops: &["keygen", "sign", "verify"],
            key_bits: 256,
            nonce_bits: 0,
            tag_or_out_bits: 0,
        },
        classical_bits_num: 192,
        quantum_bits_num: 164,
        assumptions: &["MLWE", "MSIS"],
        constant_time: true,
        runtime_backed: false,
        perf_tier: 2,
    },
    PrimitiveInfo {
        name: "P256",
        category: "Elliptic Curve Group (NIST secp256r1)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "128 bits (Pollard-rho ECDLP)",
        quantum_bits: "0 bits (broken by Shor's algorithm)",
        known_attacks: "Shor's quantum algorithm; non-constant-time scalar multiplication side channels",
        replacement: "None for classical 128-bit (use P384 for non-tight reductions, MLKEM/MLDSA for PQ)",
        broken_assumption: "",
        kind: PrimitiveKind::Group,
        caps: &[
            CapTag::PrimeOrderGroup,
            CapTag::KeyExchange,
            CapTag::PublicKey,
            CapTag::QuantumBroken,
            CapTag::ConstantTime,
            CapTag::Standardized,
        ],
        views: &[ViewTrait::Stateless, ViewTrait::SoftwareConstantTime],
        signature: SignatureSpec {
            ops: &["generator", "mul", "add", "order"],
            key_bits: 256,
            nonce_bits: 0,
            tag_or_out_bits: 256,
        },
        classical_bits_num: 128,
        quantum_bits_num: 0,
        assumptions: &["ECDLP(P256)", "DDH(P256)"],
        constant_time: true,
        runtime_backed: true,
        perf_tier: 2,
    },
    PrimitiveInfo {
        name: "P384",
        category: "Elliptic Curve Group (NIST secp384r1)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "192 bits (Pollard-rho ECDLP)",
        quantum_bits: "0 bits (broken by Shor's algorithm)",
        known_attacks: "Shor's quantum algorithm; safe margin for non-tight multi-round hybrid reductions",
        replacement: "None for classical 192-bit (use MLKEM/MLDSA for post-quantum)",
        broken_assumption: "",
        kind: PrimitiveKind::Group,
        caps: &[
            CapTag::PrimeOrderGroup,
            CapTag::KeyExchange,
            CapTag::PublicKey,
            CapTag::QuantumBroken,
            CapTag::ConstantTime,
            CapTag::Standardized,
        ],
        views: &[ViewTrait::Stateless, ViewTrait::SoftwareConstantTime],
        signature: SignatureSpec {
            ops: &["generator", "mul", "add", "order"],
            key_bits: 384,
            nonce_bits: 0,
            tag_or_out_bits: 384,
        },
        classical_bits_num: 192,
        quantum_bits_num: 0,
        assumptions: &["ECDLP(P384)", "DDH(P384)"],
        constant_time: true,
        runtime_backed: true,
        perf_tier: 3,
    },
    PrimitiveInfo {
        name: "Ristretto255",
        category: "Prime-Order Elliptic Curve Group (RFC 9496)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "126.4 bits (Pollard-rho ECDLP)",
        quantum_bits: "0 bits (broken by Shor's algorithm)",
        known_attacks: "Shor's quantum algorithm; eliminates Curve25519 cofactor-8 small-subgroup attacks",
        replacement: "None for prime-order classical protocols (use P384 if non-tight loss drops below 128b, MLKEM/MLDSA for PQ)",
        broken_assumption: "",
        kind: PrimitiveKind::Group,
        caps: &[
            CapTag::PrimeOrderGroup,
            CapTag::PublicKey,
            CapTag::QuantumBroken,
            CapTag::ConstantTime,
            CapTag::Standardized,
        ],
        views: &[ViewTrait::Stateless, ViewTrait::SoftwareConstantTime],
        signature: SignatureSpec {
            ops: &["generator", "mul", "add", "hash_to_group"],
            key_bits: 256,
            nonce_bits: 0,
            tag_or_out_bits: 256,
        },
        classical_bits_num: 126,
        quantum_bits_num: 0,
        assumptions: &["DDH(Ristretto255)"],
        constant_time: true,
        runtime_backed: true,
        perf_tier: 2,
    },
    PrimitiveInfo {
        name: "Ed25519",
        category: "Digital Signature (EdDSA)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "126.4 bits",
        quantum_bits: "0 bits (broken by Shor's algorithm)",
        known_attacks: "Shor's quantum algorithm; cofactor malleability unless strict RFC 8032 / ZIP-215 verification is enforced",
        replacement: "None for classical signatures (use MLDSA for post-quantum)",
        broken_assumption: "",
        kind: PrimitiveKind::Signature,
        caps: &[
            CapTag::DigitalSignature,
            CapTag::SuCma,
            CapTag::QuantumBroken,
            CapTag::ConstantTime,
            CapTag::Standardized,
        ],
        views: &[
            ViewTrait::Stateless,
            ViewTrait::DeterministicApi,
            ViewTrait::VariableLength,
            ViewTrait::SoftwareConstantTime,
            ViewTrait::PubliclyVerifiable,
        ],
        signature: SignatureSpec {
            ops: &["keygen", "sign", "verify"],
            key_bits: 256,
            nonce_bits: 0,
            tag_or_out_bits: 512,
        },
        classical_bits_num: 126,
        quantum_bits_num: 0,
        assumptions: &["ECDLP(Curve25519)"],
        constant_time: true,
        runtime_backed: false,
        perf_tier: 2,
    },
    PrimitiveInfo {
        name: "X25519",
        category: "Key Exchange (ECDH)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "126.4 bits",
        quantum_bits: "0 bits (broken by Shor's algorithm)",
        known_attacks: "Shor's quantum algorithm; always hash shared secret through HKDF/SHA256",
        replacement: "None for classical ECDH (combine with MLKEM for hybrid post-quantum KEM)",
        broken_assumption: "",
        kind: PrimitiveKind::KeyExchange,
        caps: &[
            CapTag::KeyExchange,
            CapTag::PublicKey,
            CapTag::QuantumBroken,
            CapTag::ConstantTime,
            CapTag::Standardized,
        ],
        views: &[ViewTrait::Stateless, ViewTrait::SoftwareConstantTime],
        signature: SignatureSpec {
            ops: &["keygen", "dh"],
            key_bits: 256,
            nonce_bits: 0,
            tag_or_out_bits: 256,
        },
        classical_bits_num: 126,
        quantum_bits_num: 0,
        assumptions: &["CDH(Curve25519)"],
        constant_time: true,
        runtime_backed: false,
        perf_tier: 2,
    },
    PrimitiveInfo {
        name: "BLS12_381",
        category: "Pairing-Friendly Elliptic Curve (Optimal Ate Pairing over Fp12)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "~126–128 bits (TNFS / Pollard-rho; concrete BLS12-381 pairing)",
        quantum_bits: "0 bits (broken by Shor's algorithm)",
        known_attacks: "Shor's quantum algorithm; rogue-key attacks on BLS aggregation without Proof-of-Possession (PoP)",
        replacement: "None for pairing-based protocols (use MLDSA / lattice proofs for post-quantum)",
        broken_assumption: "",
        kind: PrimitiveKind::PairingGroup,
        caps: &[
            CapTag::PairingFriendly,
            CapTag::PublicKey,
            CapTag::QuantumBroken,
            CapTag::ConstantTime,
        ],
        views: &[ViewTrait::Stateless, ViewTrait::SoftwareConstantTime],
        signature: SignatureSpec {
            ops: &["g1", "g2", "pairing", "mul"],
            key_bits: 255,
            nonce_bits: 0,
            tag_or_out_bits: 384,
        },
        classical_bits_num: 126,
        quantum_bits_num: 0,
        assumptions: &["SXDH(BLS12_381)", "Bilinear-CDH"],
        constant_time: true,
        runtime_backed: true,
        perf_tier: 4,
    },
    PrimitiveInfo {
        name: "Poseidon2",
        category: "ZK-Friendly Algebraic Sponge Hash (Goldilocks F_p)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "128 bits (concrete Goldilocks algebraic Poseidon2 permutation, p = 2^64 - 2^32 + 1)",
        quantum_bits: "64–128 bits (Grover / algebraic)",
        known_attacks: "Reduced-round algebraic/Gröbner-basis attacks; requires full external and internal round counts",
        replacement: "None for arithmetic ZK circuits (use SHA256/SHA3_256/BLAKE3 outside ZK)",
        broken_assumption: "",
        kind: PrimitiveKind::Hash,
        caps: &[
            CapTag::CollisionResistant,
            CapTag::LengthExtensionImmune,
            CapTag::ZkFriendly,
            CapTag::PqSafe,
            CapTag::ConstantTime,
        ],
        views: &[
            ViewTrait::Stateless,
            ViewTrait::Unkeyed,
            ViewTrait::DeterministicApi,
            ViewTrait::VariableLength,
            ViewTrait::SoftwareConstantTime,
        ],
        signature: SignatureSpec {
            ops: &["hash", "permute"],
            key_bits: 0,
            nonce_bits: 0,
            tag_or_out_bits: 256,
        },
        classical_bits_num: 128,
        quantum_bits_num: 64,
        assumptions: &["Poseidon2-Algebraic-Sponge"],
        constant_time: true,
        runtime_backed: true,
        perf_tier: 2,
    },
    PrimitiveInfo {
        name: "HMAC_SHA256",
        category: "Message Authentication Code (MAC)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "256 bits (key) / 128 bits (PRF/MAC)",
        quantum_bits: "128 bits (Grover)",
        known_attacks: "Timing leaks if tag comparison is not constant-time; immune to length-extension",
        replacement: "None (RFC 2104 / FIPS 198-1 standard)",
        broken_assumption: "",
        kind: PrimitiveKind::Mac,
        caps: &[
            CapTag::Mac,
            CapTag::SuCma,
            CapTag::Prf,
            CapTag::VarLenSafe,
            CapTag::LengthExtensionImmune,
            CapTag::PqSafe,
            CapTag::ConstantTime,
            CapTag::Standardized,
        ],
        views: &[
            ViewTrait::Stateless,
            ViewTrait::Keyed,
            ViewTrait::DeterministicApi,
            ViewTrait::VariableLength,
            ViewTrait::SoftwareConstantTime,
        ],
        signature: SignatureSpec {
            ops: &["mac", "verify"],
            key_bits: 256,
            nonce_bits: 0,
            tag_or_out_bits: 256,
        },
        classical_bits_num: 128,
        quantum_bits_num: 128,
        assumptions: &["SHA256-NMAC-PRF"],
        constant_time: true,
        runtime_backed: true,
        perf_tier: 1,
    },
    PrimitiveInfo {
        name: "HKDF",
        category: "Key Derivation Function (KDF)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "128–256 bits (per underlying hash)",
        quantum_bits: "64–128 bits",
        known_attacks: "Weak if used on low-entropy passwords (use Argon2id for passwords)",
        replacement: "None (RFC 5869 standard KDF)",
        broken_assumption: "",
        kind: PrimitiveKind::Kdf,
        caps: &[
            CapTag::Kdf,
            CapTag::Prf,
            CapTag::PqSafe,
            CapTag::ConstantTime,
            CapTag::Standardized,
        ],
        views: &[
            ViewTrait::Stateless,
            ViewTrait::Keyed,
            ViewTrait::DeterministicApi,
            ViewTrait::VariableLength,
            ViewTrait::SoftwareConstantTime,
        ],
        signature: SignatureSpec {
            ops: &["extract", "expand"],
            key_bits: 256,
            nonce_bits: 0,
            tag_or_out_bits: 256,
        },
        classical_bits_num: 128,
        quantum_bits_num: 128,
        assumptions: &["HMAC-PRF"],
        constant_time: true,
        runtime_backed: false,
        perf_tier: 1,
    },
    PrimitiveInfo {
        name: "Argon2id",
        category: "Memory-Hard Password Hashing / KDF",
        status: PrimitiveStatus::Recommended,
        classical_bits: "Configurable (memory-hard against GPU/ASIC)",
        quantum_bits: "Grover speedup mitigated by memory hardness",
        known_attacks: "Weak if configured with insufficient memory/iterations",
        replacement: "None (RFC 9106 / Password Hashing Competition winner)",
        broken_assumption: "",
        kind: PrimitiveKind::Kdf,
        caps: &[
            CapTag::Kdf,
            CapTag::MemoryHard,
            CapTag::PqSafe,
            CapTag::ConstantTime,
            CapTag::Standardized,
        ],
        views: &[
            ViewTrait::Stateless,
            ViewTrait::PublicNonce,
            ViewTrait::VariableLength,
            ViewTrait::SoftwareConstantTime,
        ],
        signature: SignatureSpec {
            ops: &["hash", "verify"],
            key_bits: 0,
            nonce_bits: 128,
            tag_or_out_bits: 256,
        },
        classical_bits_num: 128,
        quantum_bits_num: 64,
        assumptions: &["BLAKE2b-Compression", "Memory-Hardness"],
        constant_time: true,
        runtime_backed: false,
        perf_tier: 5,
    },
    PrimitiveInfo {
        name: "ElGamal",
        category: "Public-Key / Homomorphic Encryption",
        status: PrimitiveStatus::Recommended,
        classical_bits: "Per group G (128b on P256, 192b on P384)",
        quantum_bits: "0 bits (broken by Shor's algorithm)",
        known_attacks: "Malleable (IND-CPA only, not IND-CCA without ZKP/FO transform); broken by Shor",
        replacement: "Pair with SigmaBullets / FO transform for malicious/CCA security; MLKEM for PQ",
        broken_assumption: "",
        kind: PrimitiveKind::Pke,
        caps: &[
            CapTag::Pke,
            CapTag::IndCpa,
            CapTag::MultiplicativeHomomorphic,
            CapTag::QuantumBroken,
            CapTag::ConstantTime,
        ],
        views: &[ViewTrait::Stateless, ViewTrait::RandomizedApi],
        signature: SignatureSpec {
            ops: &["keygen", "encrypt", "decrypt", "rerand"],
            key_bits: 256,
            nonce_bits: 0,
            tag_or_out_bits: 512,
        },
        classical_bits_num: 128,
        quantum_bits_num: 0,
        assumptions: &["DDH"],
        constant_time: true,
        runtime_backed: true,
        perf_tier: 3,
    },
    PrimitiveInfo {
        name: "Schnorr",
        category: "Sigma Protocol / Digital Signature",
        status: PrimitiveStatus::Recommended,
        classical_bits: "Per group G (note non-tight forking-lemma loss)",
        quantum_bits: "0 bits (broken by Shor's algorithm)",
        known_attacks: "Frozen Heart (weak Fiat-Shamir), nonce reuse key recovery, concurrent ROS attack",
        replacement: "Bind full transcript in Fiat-Shamir; use fresh nonces; MLDSA for PQ",
        broken_assumption: "",
        kind: PrimitiveKind::Signature,
        caps: &[
            CapTag::DigitalSignature,
            CapTag::EufCma,
            CapTag::ZeroKnowledge,
            CapTag::KnowledgeSoundness,
            CapTag::QuantumBroken,
            CapTag::ConstantTime,
        ],
        views: &[
            ViewTrait::Stateless,
            ViewTrait::VariableLength,
            ViewTrait::NonInteractive,
            ViewTrait::PubliclyVerifiable,
        ],
        signature: SignatureSpec {
            ops: &["keygen", "sign", "verify"],
            key_bits: 256,
            nonce_bits: 256,
            tag_or_out_bits: 512,
        },
        classical_bits_num: 128,
        quantum_bits_num: 0,
        assumptions: &["DLOG", "ROM"],
        constant_time: true,
        runtime_backed: false,
        perf_tier: 2,
    },
    PrimitiveInfo {
        name: "Shamir",
        category: "Information-Theoretic Secret Sharing",
        status: PrimitiveStatus::Recommended,
        classical_bits: "Information-theoretic (infinity for < t shares)",
        quantum_bits: "Information-theoretic (post-quantum secure)",
        known_attacks: "No verifiability without Feldman/Pedersen commitments (active adversary)",
        replacement: "None (add Feldman/Pedersen VSS for malicious dealers)",
        broken_assumption: "",
        kind: PrimitiveKind::SecretSharing,
        caps: &[
            CapTag::UnconditionalIt,
            CapTag::SecretSharing,
            CapTag::ThresholdSharing,
            CapTag::ConstantTime,
        ],
        views: &[
            ViewTrait::Stateless,
            ViewTrait::RandomizedApi,
            ViewTrait::SoftwareConstantTime,
        ],
        signature: SignatureSpec {
            ops: &["split", "reconstruct"],
            key_bits: 256,
            nonce_bits: 0,
            tag_or_out_bits: 256,
        },
        classical_bits_num: u16::MAX,
        quantum_bits_num: u16::MAX,
        assumptions: &[],
        constant_time: true,
        runtime_backed: true,
        perf_tier: 1,
    },
    PrimitiveInfo {
        name: "SigmaBullets",
        category: "Zero-Knowledge Proof System — Concrete Sigma + Bulletproofs IPA",
        status: PrimitiveStatus::Recommended,
        classical_bits: "Per group G (128b+ concrete Ristretto255 Pedersen + Inner-Product Argument)",
        quantum_bits: "0 bits (discrete-log based)",
        known_attacks: "Requires strong Fiat-Shamir transcript binding and ZKP.KnowledgeSoundness for extraction",
        replacement: "None for classical transparent ZK protocols (use STARK / lattice ZK for post-quantum)",
        broken_assumption: "",
        kind: PrimitiveKind::Zkp,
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
        signature: SignatureSpec {
            ops: &["prove", "verify", "commit"],
            key_bits: 256,
            nonce_bits: 0,
            tag_or_out_bits: 0,
        },
        classical_bits_num: 126,
        quantum_bits_num: 0,
        assumptions: &["DLOG(Ristretto255)", "ROM"],
        constant_time: true,
        runtime_backed: true,
        perf_tier: 4,
    },
    PrimitiveInfo {
        name: "RSA_OAEP",
        category: "Public-Key Encryption (IND-CCA2)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "112b (2048-bit) / 128b (3072-bit) via GNFS",
        quantum_bits: "0 bits (broken by Shor's algorithm)",
        known_attacks: "GNFS factoring on small moduli (< 2048 bits), Shor's quantum algorithm, Manger oracle if unmasked",
        replacement: "Use >= 3072-bit modulus for 128-bit classical security, or MLKEM for PQ",
        broken_assumption: "",
        kind: PrimitiveKind::Pke,
        caps: &[
            CapTag::Pke,
            CapTag::IndCca2,
            CapTag::QuantumBroken,
            CapTag::ConstantTime,
            CapTag::Standardized,
        ],
        views: &[ViewTrait::Stateless, ViewTrait::RandomizedApi],
        signature: SignatureSpec {
            ops: &["keygen", "encrypt", "decrypt"],
            key_bits: 3072,
            nonce_bits: 0,
            tag_or_out_bits: 3072,
        },
        classical_bits_num: 128,
        quantum_bits_num: 0,
        assumptions: &["RSA", "ROM"],
        constant_time: true,
        runtime_backed: true,
        perf_tier: 3,
    },
    PrimitiveInfo {
        name: "RSA_PSS",
        category: "Digital Signature (EUF-CMA)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "112b (2048-bit) / 128b (3072-bit) via GNFS",
        quantum_bits: "0 bits (broken by Shor's algorithm)",
        known_attacks: "GNFS factoring on small moduli (< 2048 bits), Shor's quantum algorithm",
        replacement: "Use >= 3072-bit modulus for 128-bit classical security, or MLDSA/Ed25519",
        broken_assumption: "",
        kind: PrimitiveKind::Signature,
        caps: &[
            CapTag::DigitalSignature,
            CapTag::EufCma,
            CapTag::QuantumBroken,
            CapTag::ConstantTime,
            CapTag::Standardized,
        ],
        views: &[
            ViewTrait::Stateless,
            ViewTrait::RandomizedApi,
            ViewTrait::VariableLength,
            ViewTrait::PubliclyVerifiable,
        ],
        signature: SignatureSpec {
            ops: &["keygen", "sign", "verify"],
            key_bits: 3072,
            nonce_bits: 0,
            tag_or_out_bits: 3072,
        },
        classical_bits_num: 128,
        quantum_bits_num: 0,
        assumptions: &["RSA", "ROM"],
        constant_time: true,
        runtime_backed: true,
        perf_tier: 3,
    },
    PrimitiveInfo {
        name: "Rabin",
        category: "Public-Key Trapdoor Permutation / Encryption (Squaring mod N)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "112b (2048-bit) / 128b (3072-bit) via GNFS factoring",
        quantum_bits: "0 bits (broken by Shor's algorithm)",
        known_attacks: "Chosen-ciphertext attack (CCA) factors N via decryption oracle unless redundancy/OAEP padding is enforced; broken by Shor's quantum algorithm",
        replacement: "Enforce CCA redundancy/OAEP padding or use RSA_OAEP; use MLKEM for post-quantum",
        broken_assumption: "",
        kind: PrimitiveKind::Pke,
        caps: &[
            CapTag::Pke,
            CapTag::TrapdoorPermutation,
            CapTag::IndCpa,
            CapTag::QuantumBroken,
        ],
        views: &[ViewTrait::Stateless, ViewTrait::RandomizedApi],
        signature: SignatureSpec {
            ops: &["keygen", "encrypt", "decrypt"],
            key_bits: 3072,
            nonce_bits: 0,
            tag_or_out_bits: 3072,
        },
        classical_bits_num: 128,
        quantum_bits_num: 0,
        assumptions: &["Factoring"],
        constant_time: false,
        runtime_backed: true,
        perf_tier: 3,
    },
    PrimitiveInfo {
        name: "GoldwasserMicali",
        category: "Probabilistic Public-Key Encryption (Quadratic Residuosity, XOR-Homomorphic)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "112b (2048-bit) / 128b (3072-bit) via GNFS factoring",
        quantum_bits: "0 bits (broken by Shor's algorithm)",
        known_attacks: "IND-CPA only (XOR-homomorphic, malleable under CCA); high ciphertext expansion (1 modulus per bit); broken by Shor's quantum algorithm",
        replacement: "Use hybrid AES_GCM + RSA_OAEP/MLKEM for general-purpose PKE",
        broken_assumption: "",
        kind: PrimitiveKind::Pke,
        caps: &[
            CapTag::Pke,
            CapTag::IndCpa,
            CapTag::XorHomomorphic,
            CapTag::QuantumBroken,
        ],
        views: &[ViewTrait::Stateless, ViewTrait::RandomizedApi],
        signature: SignatureSpec {
            ops: &["keygen", "encrypt", "decrypt", "xor_ct"],
            key_bits: 3072,
            nonce_bits: 0,
            tag_or_out_bits: 3072,
        },
        classical_bits_num: 128,
        quantum_bits_num: 0,
        assumptions: &["Quadratic-Residuosity"],
        constant_time: false,
        runtime_backed: true,
        perf_tier: 4,
    },
    PrimitiveInfo {
        name: "Paillier",
        category: "Additively Homomorphic Public-Key Encryption (DCR)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "112b (2048-bit) / 128b (3072-bit) via GNFS factoring",
        quantum_bits: "0 bits (broken by Shor's algorithm)",
        known_attacks: "IND-CPA only (additively malleable, not IND-CCA without ZKP); broken by Shor's quantum algorithm",
        replacement: "Pair with ZKP range/well-formedness proofs for malicious security; use lattice/RLWE FHE for post-quantum",
        broken_assumption: "",
        kind: PrimitiveKind::Pke,
        caps: &[
            CapTag::Pke,
            CapTag::IndCpa,
            CapTag::AdditiveHomomorphic,
            CapTag::QuantumBroken,
        ],
        views: &[ViewTrait::Stateless, ViewTrait::RandomizedApi],
        signature: SignatureSpec {
            ops: &["keygen", "encrypt", "decrypt", "add_ct"],
            key_bits: 3072,
            nonce_bits: 0,
            tag_or_out_bits: 6144,
        },
        classical_bits_num: 128,
        quantum_bits_num: 0,
        assumptions: &["DCR"],
        constant_time: false,
        runtime_backed: true,
        perf_tier: 4,
    },
    // --- Frontier / Advanced Runtime-Backed Primitives (`std.adv.*`) ---
    PrimitiveInfo {
        name: "FROST",
        category: "Threshold Schnorr Signature (t-of-n)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "126.4 bits (Ristretto255 / DLOG)",
        quantum_bits: "0 bits (broken by Shor's algorithm)",
        known_attacks: "Nonce reuse across signing sessions recovers threshold secret key; broken by Shor",
        replacement: "None for classical threshold Schnorr (RFC 9591); use lattice threshold signatures for PQ",
        broken_assumption: "",
        kind: PrimitiveKind::ThresholdSig,
        caps: &[
            CapTag::Threshold,
            CapTag::EufCma,
            CapTag::QuantumBroken,
            CapTag::ConstantTime,
            CapTag::Standardized,
        ],
        views: &[
            ViewTrait::Interactive,
            ViewTrait::VariableLength,
            ViewTrait::PubliclyVerifiable,
        ],
        signature: SignatureSpec {
            ops: &["keygen", "commit", "sign_share", "aggregate", "verify"],
            key_bits: 256,
            nonce_bits: 256,
            tag_or_out_bits: 512,
        },
        classical_bits_num: 126,
        quantum_bits_num: 0,
        assumptions: &["OMDL", "ROM"],
        constant_time: true,
        runtime_backed: true,
        perf_tier: 3,
    },
    PrimitiveInfo {
        name: "AdaptorSig",
        category: "Adaptor Signature (Scriptless Scripts / Atomic Swaps)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "126.4 bits (Ristretto255 / DLOG)",
        quantum_bits: "0 bits (broken by Shor's algorithm)",
        known_attacks: "Adaptor witness extraction fails if pre-signature nonce is reused; broken by Shor",
        replacement: "None for classical adaptor signatures; use post-quantum adaptor schemes for PQ",
        broken_assumption: "",
        kind: PrimitiveKind::AdaptorSig,
        caps: &[
            CapTag::Adaptor,
            CapTag::EufCma,
            CapTag::QuantumBroken,
            CapTag::ConstantTime,
        ],
        views: &[
            ViewTrait::Stateless,
            ViewTrait::VariableLength,
            ViewTrait::PubliclyVerifiable,
        ],
        signature: SignatureSpec {
            ops: &["presign", "preverify", "adapt", "extract", "verify"],
            key_bits: 256,
            nonce_bits: 256,
            tag_or_out_bits: 512,
        },
        classical_bits_num: 126,
        quantum_bits_num: 0,
        assumptions: &["DLOG", "ROM"],
        constant_time: true,
        runtime_backed: true,
        perf_tier: 3,
    },
    PrimitiveInfo {
        name: "TraitorTracing",
        category: "Traitor Tracing Broadcast Encryption",
        status: PrimitiveStatus::Recommended,
        classical_bits: "128 bits (pairing / DDH subgroup)",
        quantum_bits: "0 bits (broken by Shor's algorithm)",
        known_attacks: "Collusion-resistance depends on group/pairing parameter size; broken by Shor",
        replacement: "Use lattice traitor-tracing schemes for post-quantum security",
        broken_assumption: "",
        kind: PrimitiveKind::TraitorTracing,
        caps: &[
            CapTag::TraitorTracing,
            CapTag::IndCpa,
            CapTag::QuantumBroken,
        ],
        views: &[ViewTrait::Stateless, ViewTrait::RandomizedApi],
        signature: SignatureSpec {
            ops: &["setup", "keygen", "encrypt", "decrypt", "trace"],
            key_bits: 256,
            nonce_bits: 0,
            tag_or_out_bits: 512,
        },
        classical_bits_num: 128,
        quantum_bits_num: 0,
        assumptions: &["DDH", "Bilinear-Subgroup"],
        constant_time: false,
        runtime_backed: true,
        perf_tier: 4,
    },
    PrimitiveInfo {
        name: "BroadcastEnc",
        category: "Broadcast Encryption",
        status: PrimitiveStatus::Recommended,
        classical_bits: "128 bits",
        quantum_bits: "0 bits (broken by Shor's algorithm)",
        known_attacks: "Static receiver set unless dynamic broadcast encryption is used; broken by Shor",
        replacement: "Use lattice broadcast encryption for post-quantum security",
        broken_assumption: "",
        kind: PrimitiveKind::BroadcastEnc,
        caps: &[
            CapTag::Broadcast,
            CapTag::IndCpa,
            CapTag::QuantumBroken,
        ],
        views: &[ViewTrait::Stateless, ViewTrait::RandomizedApi],
        signature: SignatureSpec {
            ops: &["setup", "keygen", "encrypt", "decrypt"],
            key_bits: 256,
            nonce_bits: 0,
            tag_or_out_bits: 512,
        },
        classical_bits_num: 128,
        quantum_bits_num: 0,
        assumptions: &["BDHE"],
        constant_time: false,
        runtime_backed: true,
        perf_tier: 4,
    },
    PrimitiveInfo {
        name: "IPFE",
        category: "Inner-Product Functional Encryption",
        status: PrimitiveStatus::Recommended,
        classical_bits: "128 bits (DDH)",
        quantum_bits: "0 bits (broken by Shor's algorithm)",
        known_attacks: "Function-hiding requires additional pairing layer; discrete-log recovery limits inner-product range",
        replacement: "Use LWE-based IPFE for post-quantum security",
        broken_assumption: "",
        kind: PrimitiveKind::FunctionalEnc,
        caps: &[
            CapTag::FunctionalEncryption,
            CapTag::IndCpa,
            CapTag::QuantumBroken,
        ],
        views: &[ViewTrait::Stateless, ViewTrait::RandomizedApi],
        signature: SignatureSpec {
            ops: &["setup", "keygen", "encrypt", "decrypt"],
            key_bits: 256,
            nonce_bits: 0,
            tag_or_out_bits: 512,
        },
        classical_bits_num: 128,
        quantum_bits_num: 0,
        assumptions: &["DDH"],
        constant_time: false,
        runtime_backed: true,
        perf_tier: 4,
    },
    PrimitiveInfo {
        name: "ABE",
        category: "Attribute-Based Encryption (CP-ABE)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "128 bits (pairing)",
        quantum_bits: "0 bits (broken by Shor's algorithm)",
        known_attacks: "Policy leakage in public ciphertext headers; broken by Shor",
        replacement: "Use LWE-based ABE for post-quantum security",
        broken_assumption: "",
        kind: PrimitiveKind::AttributeEnc,
        caps: &[
            CapTag::AttributeBased,
            CapTag::IndCpa,
            CapTag::QuantumBroken,
        ],
        views: &[ViewTrait::Stateless, ViewTrait::RandomizedApi],
        signature: SignatureSpec {
            ops: &["setup", "keygen", "encrypt", "decrypt"],
            key_bits: 256,
            nonce_bits: 0,
            tag_or_out_bits: 512,
        },
        classical_bits_num: 128,
        quantum_bits_num: 0,
        assumptions: &["Bilinear-DDH"],
        constant_time: false,
        runtime_backed: true,
        perf_tier: 5,
    },
    PrimitiveInfo {
        name: "PuncturedPRF",
        category: "Puncturable Pseudorandom Function (GGM Tree)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "128 bits",
        quantum_bits: "64 bits (Grover)",
        known_attacks: "Requires PRG security of underlying doubling generator",
        replacement: "None (standard GGM puncturable PRF)",
        broken_assumption: "",
        kind: PrimitiveKind::PuncturedPrf,
        caps: &[
            CapTag::Puncturable,
            CapTag::PqSafe,
            CapTag::ConstantTime,
        ],
        views: &[
            ViewTrait::Stateless,
            ViewTrait::Keyed,
            ViewTrait::DeterministicApi,
            ViewTrait::SoftwareConstantTime,
        ],
        signature: SignatureSpec {
            ops: &["keygen", "eval", "puncture", "eval_punctured"],
            key_bits: 128,
            nonce_bits: 0,
            tag_or_out_bits: 128,
        },
        classical_bits_num: 128,
        quantum_bits_num: 64,
        assumptions: &["PRG"],
        constant_time: true,
        runtime_backed: true,
        perf_tier: 2,
    },
    PrimitiveInfo {
        name: "VDF",
        category: "Verifiable Delay Function (Wesolowski Repeated Squaring)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "128 bits (RSA / class-group sequential squaring)",
        quantum_bits: "0 bits (broken by Shor's algorithm)",
        known_attacks: "Trusted RSA modulus setup or class-group order computation; broken by Shor",
        replacement: "Use post-quantum isogeny/hash-based delay functions for PQ",
        broken_assumption: "",
        kind: PrimitiveKind::Vdf,
        caps: &[
            CapTag::VerifiableDelay,
            CapTag::QuantumBroken,
        ],
        views: &[
            ViewTrait::Stateless,
            ViewTrait::DeterministicApi,
            ViewTrait::PubliclyVerifiable,
        ],
        signature: SignatureSpec {
            ops: &["setup", "eval", "verify"],
            key_bits: 2048,
            nonce_bits: 0,
            tag_or_out_bits: 2048,
        },
        classical_bits_num: 128,
        quantum_bits_num: 0,
        assumptions: &["RSW-Sequential-Squaring", "Adaptive-Root"],
        constant_time: false,
        runtime_backed: true,
        perf_tier: 5,
    },
    PrimitiveInfo {
        name: "TLP",
        category: "Time-Lock Puzzle (Rivest-Shamir-Wagner)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "128 bits (RSW sequential squaring)",
        quantum_bits: "0 bits (broken by Shor's algorithm)",
        known_attacks: "Factoring modulus collapses time-lock instantaneously; broken by Shor",
        replacement: "Use large RSA moduli (>= 3072 bits) or post-quantum time-lock puzzles (LatticeTLP)",
        broken_assumption: "",
        kind: PrimitiveKind::TimeLockPuzzle,
        caps: &[
            CapTag::TimeLock,
            CapTag::QuantumBroken,
        ],
        views: &[ViewTrait::Stateless, ViewTrait::RandomizedApi],
        signature: SignatureSpec {
            ops: &["generate", "solve"],
            key_bits: 2048,
            nonce_bits: 0,
            tag_or_out_bits: 2048,
        },
        classical_bits_num: 128,
        quantum_bits_num: 0,
        assumptions: &["RSW-Sequential-Squaring"],
        constant_time: false,
        runtime_backed: true,
        perf_tier: 5,
    },
    PrimitiveInfo {
        name: "LatticeTLP",
        category: "Post-Quantum Time-Lock Puzzle",
        status: PrimitiveStatus::Recommended,
        classical_bits: "128 bits (CircSmallSecretLWE / MLWE Core-SVP)",
        quantum_bits: "128 bits (post-quantum secure)",
        known_attacks: "Quantum-safe sequential depth requires concrete LWE dimension calibration (Agrawal et al. 2024)",
        replacement: "None (post-quantum lattice time-lock puzzle; std.adv.LatticeTLP)",
        broken_assumption: "",
        kind: PrimitiveKind::TimeLockPuzzle,
        caps: &[
            CapTag::TimeLock,
            CapTag::PqSafe,
            CapTag::IndCpa,
            CapTag::ConstantTime,
        ],
        views: &[
            ViewTrait::Stateless,
            ViewTrait::RandomizedApi,
            ViewTrait::SoftwareConstantTime,
        ],
        signature: SignatureSpec {
            ops: &["setup", "lock", "unlock", "trapdoor_unlock"],
            key_bits: 256,
            nonce_bits: 256,
            tag_or_out_bits: 256,
        },
        classical_bits_num: 128,
        quantum_bits_num: 128,
        assumptions: &["CircSmallSecretLWE", "MLWE"],
        constant_time: true,
        runtime_backed: true,
        perf_tier: 4,
    },
    PrimitiveInfo {
        name: "PathORAM",
        category: "Oblivious RAM (Tree-Based Path ORAM)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "128 bits (symmetric encryption + statistical stash overflow bound)",
        quantum_bits: "64 bits (Grover on symmetric layer)",
        known_attacks: "Stash overflow if bucket parameter Z is too small; requires IND-CPA encryption on nodes",
        replacement: "None (standard Path ORAM construction)",
        broken_assumption: "",
        kind: PrimitiveKind::Oram,
        caps: &[
            CapTag::ObliviousRam,
            CapTag::PqSafe,
            CapTag::ConstantTime,
        ],
        views: &[ViewTrait::Stateful, ViewTrait::Keyed, ViewTrait::RandomizedApi],
        signature: SignatureSpec {
            ops: &["init", "access", "read", "write"],
            key_bits: 128,
            nonce_bits: 96,
            tag_or_out_bits: 0,
        },
        classical_bits_num: 128,
        quantum_bits_num: 64,
        assumptions: &["IND-CPA-SymEnc"],
        constant_time: true,
        runtime_backed: true,
        perf_tier: 4,
    },
    // --- Legacy / Weak primitives (W_LEGACY_PRIMITIVE, BURNT WEAK) ---
    PrimitiveInfo {
        name: "CBC_MAC",
        category: "Legacy Message Authentication Code (Fixed-Length Only)",
        status: PrimitiveStatus::Legacy,
        classical_bits: "0 bits on variable-length messages / 64 bits (block birthday) on fixed-length",
        quantum_bits: "64 bits (Grover, fixed-length only)",
        known_attacks: "Trivial length-extension / concatenation forgery on variable-length messages (m || (m' xor t))",
        replacement: "AES_CMAC or HMAC_SHA256",
        broken_assumption: "Raw CBC-MAC is forgeable on variable-length messages unless strictly domain-restricted to fixed-length inputs",
        kind: PrimitiveKind::Mac,
        caps: &[CapTag::Mac, CapTag::PqSafe],
        views: &[ViewTrait::Stateless, ViewTrait::Keyed, ViewTrait::FixedLength, ViewTrait::DeterministicApi],
        signature: SignatureSpec {
            ops: &["mac"],
            key_bits: 128,
            nonce_bits: 0,
            tag_or_out_bits: 128,
        },
        classical_bits_num: 64,
        quantum_bits_num: 64,
        assumptions: &["AES-PRP"],
        constant_time: false,
        runtime_backed: true,
        perf_tier: 2,
    },
    PrimitiveInfo {
        name: "TripleDES",
        category: "Legacy Block Cipher (64-bit block)",
        status: PrimitiveStatus::Legacy,
        classical_bits: "32 bits (Sweet32 64-bit block birthday) / 112 bits (key)",
        quantum_bits: "32 bits (bounded by Sweet32 64-bit block birthday; 56 bits Grover key search)",
        known_attacks: "Sweet32 birthday collision after 2^32 blocks (~32 GB), meet-in-the-middle; NIST SP 800-131A disallowed",
        replacement: "AES_GCM (AES128/AES256) or ChaCha20Poly1305",
        broken_assumption: "64-bit block size vulnerable to Sweet32 birthday collisions (~2^32 blocks) and deprecated 112-bit effective key strength",
        kind: PrimitiveKind::BlockCipher,
        caps: &[CapTag::Prp],
        views: &[ViewTrait::Stateless, ViewTrait::Keyed, ViewTrait::FixedLength, ViewTrait::DeterministicApi],
        signature: SignatureSpec {
            ops: &["encrypt", "decrypt"],
            key_bits: 168,
            nonce_bits: 0,
            tag_or_out_bits: 64,
        },
        classical_bits_num: 32,
        quantum_bits_num: 32,
        assumptions: &["3DES-PRP"],
        constant_time: false,
        runtime_backed: true,
        perf_tier: 3,
    },
    PrimitiveInfo {
        name: "AES_CBC_NoMAC",
        category: "Legacy Unauthenticated Encryption Mode",
        status: PrimitiveStatus::Legacy,
        classical_bits: "0 bits integrity (IND-CCA broken) / 128–256 bits confidentiality only",
        quantum_bits: "0 bits integrity",
        known_attacks: "Vaudenay CBC padding-oracle plaintext recovery, bit-flipping malleability (fails IND-CCA / INT-CTXT)",
        replacement: "AES_GCM or ChaCha20Poly1305 (or Encrypt-then-MAC with HMAC_SHA256)",
        broken_assumption: "Unauthenticated CBC mode fails IND-CCA / INT-CTXT and is vulnerable to padding-oracle and ciphertext malleability attacks",
        kind: PrimitiveKind::SymEncMode,
        caps: &[CapTag::IndCpa],
        views: &[ViewTrait::Stateless, ViewTrait::PublicNonce, ViewTrait::Keyed, ViewTrait::VariableLength],
        signature: SignatureSpec {
            ops: &["encrypt", "decrypt"],
            key_bits: 128,
            nonce_bits: 128,
            tag_or_out_bits: 0,
        },
        classical_bits_num: 128,
        quantum_bits_num: 64,
        assumptions: &["AES-PRP"],
        constant_time: false,
        runtime_backed: true,
        perf_tier: 2,
    },
    // --- Broken / Toy primitives (W_BROKEN_PRIMITIVE, BURNT) ---
    PrimitiveInfo {
        name: "MD5",
        category: "Broken Hash Function",
        status: PrimitiveStatus::Broken,
        classical_bits: "~18 bits (collision) — BROKEN",
        quantum_bits: "~18 bits — BROKEN",
        known_attacks: "Practical collisions in milliseconds (Wang et al. 2004), chosen-prefix collisions (Stevens et al., Flame CA forgery)",
        replacement: "SHA256 or BLAKE3 (std.hash.SHA256 / std.hash.BLAKE3)",
        broken_assumption: "MD5 collision resistance is completely broken (~2^18 operations; practical chosen-prefix collisions)",
        kind: PrimitiveKind::Hash,
        caps: &[],
        views: &[ViewTrait::Stateless, ViewTrait::Unkeyed, ViewTrait::DeterministicApi, ViewTrait::VariableLength],
        signature: SignatureSpec {
            ops: &["hash"],
            key_bits: 0,
            nonce_bits: 0,
            tag_or_out_bits: 128,
        },
        classical_bits_num: 18,
        quantum_bits_num: 18,
        assumptions: &["MD5-CR-BROKEN"],
        constant_time: false,
        runtime_backed: true,
        perf_tier: 1,
    },
    PrimitiveInfo {
        name: "SHA1",
        category: "Broken Hash Function",
        status: PrimitiveStatus::Broken,
        classical_bits: "~63 bits (collision) — BROKEN",
        quantum_bits: "~63 bits — BROKEN",
        known_attacks: "SHAttered practical collision (Stevens et al. 2017), chosen-prefix collision (~2^63.4, Leurent-Peyrin 2020)",
        replacement: "SHA256, SHA3_256, or BLAKE3",
        broken_assumption: "SHA-1 collision resistance is broken (SHAttered / chosen-prefix collisions at ~2^63 work)",
        kind: PrimitiveKind::Hash,
        caps: &[],
        views: &[ViewTrait::Stateless, ViewTrait::Unkeyed, ViewTrait::DeterministicApi, ViewTrait::VariableLength],
        signature: SignatureSpec {
            ops: &["hash"],
            key_bits: 0,
            nonce_bits: 0,
            tag_or_out_bits: 160,
        },
        classical_bits_num: 63,
        quantum_bits_num: 63,
        assumptions: &["SHA1-CR-BROKEN"],
        constant_time: false,
        runtime_backed: true,
        perf_tier: 1,
    },
    PrimitiveInfo {
        name: "DES",
        category: "Broken Block Cipher (56-bit key)",
        status: PrimitiveStatus::Broken,
        classical_bits: "56 bits (key) / 32 bits (block birthday) — BROKEN",
        quantum_bits: "28 bits (Grover) — BROKEN",
        known_attacks: "Trivial 56-bit exhaustive key search (EFF Deep Crack 1998, FPGA clusters < 1 day), linear/differential cryptanalysis",
        replacement: "AES_GCM or ChaCha20",
        broken_assumption: "DES 56-bit key space is trivially broken by brute-force exhaustive search and 64-bit block collisions",
        kind: PrimitiveKind::BlockCipher,
        caps: &[CapTag::Deterministic],
        views: &[ViewTrait::Stateless, ViewTrait::Keyed, ViewTrait::FixedLength, ViewTrait::DeterministicApi],
        signature: SignatureSpec {
            ops: &["encrypt", "decrypt"],
            key_bits: 56,
            nonce_bits: 0,
            tag_or_out_bits: 64,
        },
        classical_bits_num: 56,
        quantum_bits_num: 28,
        assumptions: &["DES-BROKEN"],
        constant_time: false,
        runtime_backed: true,
        perf_tier: 2,
    },
    PrimitiveInfo {
        name: "DoubleDES",
        category: "Broken Block Cipher (2-Key DES, Meet-in-the-Middle)",
        status: PrimitiveStatus::Broken,
        classical_bits: "~57 bits (Meet-in-the-Middle) / 32 bits (64-bit block birthday) — BROKEN",
        quantum_bits: "~28–56 bits — BROKEN",
        known_attacks: "Meet-in-the-Middle attack (Diffie–Hellman 1977) reduces 112-bit key to ~2^57 time and 2^56 space; Sweet32 64-bit block collisions",
        replacement: "AES_GCM or ChaCha20_Poly1305",
        broken_assumption: "Double-DES provides only ~57 bits of effective security due to Meet-in-the-Middle attacks",
        kind: PrimitiveKind::BlockCipher,
        caps: &[CapTag::Deterministic],
        views: &[ViewTrait::Stateless, ViewTrait::Keyed, ViewTrait::FixedLength, ViewTrait::DeterministicApi],
        signature: SignatureSpec {
            ops: &["encrypt", "decrypt"],
            key_bits: 112,
            nonce_bits: 0,
            tag_or_out_bits: 64,
        },
        classical_bits_num: 57,
        quantum_bits_num: 28,
        assumptions: &["DoubleDES-BROKEN"],
        constant_time: false,
        runtime_backed: true,
        perf_tier: 3,
    },
    PrimitiveInfo {
        name: "RC4",
        category: "Broken Stream Cipher",
        status: PrimitiveStatus::Broken,
        classical_bits: "Broken (keystream biases, RFC 7465 prohibited)",
        quantum_bits: "Broken classically",
        known_attacks: "Fluhrer-Mantin-Shamir (WEP), Royal Holloway multi-session biases, Bar-Mitzvah & NOMORE attacks",
        replacement: "ChaCha20 or AES_GCM",
        broken_assumption: "RC4 keystream is severely biased and distinguishable from uniform (prohibited by RFC 7465)",
        kind: PrimitiveKind::StreamCipher,
        caps: &[],
        views: &[ViewTrait::Stateful, ViewTrait::Keyed, ViewTrait::Streaming, ViewTrait::VariableLength],
        signature: SignatureSpec {
            ops: &["encrypt", "decrypt"],
            key_bits: 128,
            nonce_bits: 0,
            tag_or_out_bits: 0,
        },
        classical_bits_num: 0,
        quantum_bits_num: 0,
        assumptions: &["RC4-BROKEN"],
        constant_time: false,
        runtime_backed: true,
        perf_tier: 1,
    },
    PrimitiveInfo {
        name: "AES_ECB",
        category: "Broken Encryption Mode (Deterministic ECB)",
        status: PrimitiveStatus::Broken,
        classical_bits: "0 bits (IND-CPA broken)",
        quantum_bits: "0 bits (IND-CPA broken)",
        known_attacks: "Deterministic identical-block leakage (ECB penguin), cut-and-paste block rearrangement (BRK-ECB)",
        replacement: "AES_GCM or ChaCha20Poly1305",
        broken_assumption: "ECB mode is deterministic and fails IND-CPA by leaking equality of plaintext blocks",
        kind: PrimitiveKind::SymEncMode,
        caps: &[CapTag::Deterministic],
        views: &[ViewTrait::Stateless, ViewTrait::Keyed, ViewTrait::DeterministicApi, ViewTrait::VariableLength],
        signature: SignatureSpec {
            ops: &["encrypt", "decrypt"],
            key_bits: 128,
            nonce_bits: 0,
            tag_or_out_bits: 0,
        },
        classical_bits_num: 0,
        quantum_bits_num: 0,
        assumptions: &["ECB-BROKEN"],
        constant_time: false,
        runtime_backed: true,
        perf_tier: 1,
    },
    PrimitiveInfo {
        name: "TextbookRSA",
        category: "Broken Public-Key Scheme (Unpadded RSA)",
        status: PrimitiveStatus::Broken,
        classical_bits: "0 bits (IND-CPA / EUF-CMA broken)",
        quantum_bits: "0 bits (broken classically & by Shor)",
        known_attacks: "Deterministic encryption, multiplicative malleability, Hastad e=3 CRT broadcast, Coppersmith short-pad, Wiener small-d",
        replacement: "RSA_OAEP (encryption) / RSA_PSS (signatures), or MLKEM / MLDSA",
        broken_assumption: "Unpadded Textbook RSA is deterministic, multiplicatively malleable, and vulnerable to Hastad/Coppersmith attacks",
        kind: PrimitiveKind::Pke,
        caps: &[CapTag::Pke, CapTag::Deterministic, CapTag::QuantumBroken],
        views: &[ViewTrait::Stateless, ViewTrait::DeterministicApi],
        signature: SignatureSpec {
            ops: &["encrypt", "decrypt"],
            key_bits: 2048,
            nonce_bits: 0,
            tag_or_out_bits: 2048,
        },
        classical_bits_num: 0,
        quantum_bits_num: 0,
        assumptions: &["TextbookRSA-BROKEN"],
        constant_time: false,
        runtime_backed: true,
        perf_tier: 3,
    },
    PrimitiveInfo {
        name: "CRC32",
        category: "Non-Cryptographic Checksum",
        status: PrimitiveStatus::Broken,
        classical_bits: "0 bits (linear over GF(2), NOT cryptographic)",
        quantum_bits: "0 bits",
        known_attacks: "Trivial algebraic collision & arbitrary forgery in O(1) via linearity over GF(2)",
        replacement: "SHA256, BLAKE3, or HMAC_SHA256",
        broken_assumption: "CRC32 is a linear error-detecting checksum with zero cryptographic collision or integrity security",
        kind: PrimitiveKind::Checksum,
        caps: &[],
        views: &[ViewTrait::Stateless, ViewTrait::Unkeyed, ViewTrait::DeterministicApi, ViewTrait::VariableLength],
        signature: SignatureSpec {
            ops: &["checksum"],
            key_bits: 0,
            nonce_bits: 0,
            tag_or_out_bits: 32,
        },
        classical_bits_num: 0,
        quantum_bits_num: 0,
        assumptions: &["CRC32-NON-CRYPTO"],
        constant_time: false,
        runtime_backed: true,
        perf_tier: 1,
    },
    PrimitiveInfo {
        name: "Caesar",
        category: "Broken Classical Cipher (Toy)",
        status: PrimitiveStatus::Broken,
        classical_bits: "4.7 bits (26 keys) — BROKEN",
        quantum_bits: "2.3 bits — BROKEN",
        known_attacks: "Trivial 26-key brute force & chi-squared English frequency recovery (BRK-19)",
        replacement: "AES_GCM or ChaCha20",
        broken_assumption: "Caesar shift cipher has only 26 keys and is broken instantaneously by frequency analysis or brute force (BRK-19)",
        kind: PrimitiveKind::ClassicalCipher,
        caps: &[CapTag::Deterministic],
        views: &[ViewTrait::Stateless, ViewTrait::Keyed, ViewTrait::DeterministicApi],
        signature: SignatureSpec {
            ops: &["encrypt", "decrypt"],
            key_bits: 5,
            nonce_bits: 0,
            tag_or_out_bits: 0,
        },
        classical_bits_num: 4,
        quantum_bits_num: 2,
        assumptions: &["Caesar-BROKEN"],
        constant_time: false,
        runtime_backed: true,
        perf_tier: 1,
    },
    PrimitiveInfo {
        name: "Vigenere",
        category: "Broken Classical Cipher (Toy)",
        status: PrimitiveStatus::Broken,
        classical_bits: "0 bits (repeating key) — BROKEN",
        quantum_bits: "0 bits — BROKEN",
        known_attacks: "Kasiski examination, Index of Coincidence key-length detection, column chi-squared key recovery (BRK-20)",
        replacement: "AES_GCM or ChaCha20 (or a true single-use One-Time Pad with |key| >= |msg|)",
        broken_assumption: "Repeating-key Vigenere leaks periodic letter frequencies and is broken by Kasiski/Friedman cryptanalysis (BRK-20)",
        kind: PrimitiveKind::ClassicalCipher,
        caps: &[CapTag::Deterministic],
        views: &[ViewTrait::Stateless, ViewTrait::Keyed, ViewTrait::DeterministicApi],
        signature: SignatureSpec {
            ops: &["encrypt", "decrypt"],
            key_bits: 0,
            nonce_bits: 0,
            tag_or_out_bits: 0,
        },
        classical_bits_num: 0,
        quantum_bits_num: 0,
        assumptions: &["Vigenere-BROKEN"],
        constant_time: false,
        runtime_backed: true,
        perf_tier: 1,
    },
    PrimitiveInfo {
        name: "Affine",
        category: "Broken Classical Cipher (Toy)",
        status: PrimitiveStatus::Broken,
        classical_bits: "8.3 bits (312 keys) — BROKEN",
        quantum_bits: "4.1 bits — BROKEN",
        known_attacks: "312-key brute force, frequency analysis, 2-character known-plaintext linear solve over Z_26",
        replacement: "AES_GCM or ChaCha20",
        broken_assumption: "Affine cipher over Z_26 has only 312 keys and breaks under frequency or 2-letter known-plaintext attack",
        kind: PrimitiveKind::ClassicalCipher,
        caps: &[CapTag::Deterministic],
        views: &[ViewTrait::Stateless, ViewTrait::Keyed, ViewTrait::DeterministicApi],
        signature: SignatureSpec {
            ops: &["encrypt", "decrypt"],
            key_bits: 8,
            nonce_bits: 0,
            tag_or_out_bits: 0,
        },
        classical_bits_num: 8,
        quantum_bits_num: 4,
        assumptions: &["Affine-BROKEN"],
        constant_time: false,
        runtime_backed: true,
        perf_tier: 1,
    },
    PrimitiveInfo {
        name: "Substitution",
        category: "Broken Classical Cipher (Toy)",
        status: PrimitiveStatus::Broken,
        classical_bits: "Broken (monoalphabetic frequency & bigram/trigram hill-climbing)",
        quantum_bits: "Broken classically",
        known_attacks: "Unigram/bigram/trigram frequency analysis & simulated annealing recovers key from ~50 letters",
        replacement: "AES_GCM or ChaCha20",
        broken_assumption: "Monoalphabetic substitution preserves plaintext letter frequencies and breaks under statistical cryptanalysis",
        kind: PrimitiveKind::ClassicalCipher,
        caps: &[CapTag::Deterministic],
        views: &[ViewTrait::Stateless, ViewTrait::Keyed, ViewTrait::DeterministicApi],
        signature: SignatureSpec {
            ops: &["encrypt", "decrypt"],
            key_bits: 0,
            nonce_bits: 0,
            tag_or_out_bits: 0,
        },
        classical_bits_num: 0,
        quantum_bits_num: 0,
        assumptions: &["Substitution-BROKEN"],
        constant_time: false,
        runtime_backed: true,
        perf_tier: 1,
    },
    PrimitiveInfo {
        name: "Hill",
        category: "Broken Classical Cipher (Toy)",
        status: PrimitiveStatus::Broken,
        classical_bits: "0 bits (KPA linear algebra over Z_26) — BROKEN",
        quantum_bits: "0 bits — BROKEN",
        known_attacks: "Linear matrix cipher over Z_26: trivially broken by Gaussian elimination on m known plaintext-ciphertext blocks",
        replacement: "AES_GCM or ChaCha20",
        broken_assumption: "Hill cipher is purely linear over Z_26 and trivially broken by known-plaintext Gaussian elimination",
        kind: PrimitiveKind::ClassicalCipher,
        caps: &[CapTag::Deterministic],
        views: &[ViewTrait::Stateless, ViewTrait::Keyed, ViewTrait::DeterministicApi],
        signature: SignatureSpec {
            ops: &["encrypt", "decrypt"],
            key_bits: 0,
            nonce_bits: 0,
            tag_or_out_bits: 0,
        },
        classical_bits_num: 0,
        quantum_bits_num: 0,
        assumptions: &["Hill-BROKEN"],
        constant_time: false,
        runtime_backed: true,
        perf_tier: 1,
    },
    PrimitiveInfo {
        name: "RailFence",
        category: "Broken Classical Transposition Cipher (Educational / Toy)",
        status: PrimitiveStatus::Broken,
        classical_bits: "~3–5 bits (tiny rail-count keyspace) — BROKEN",
        quantum_bits: "0 bits — BROKEN",
        known_attacks: "Trivial rail-count brute force (2..N rails) and bigram/word-scoring cryptanalysis",
        replacement: "AES_GCM or ChaCha20_Poly1305",
        broken_assumption: "Rail Fence transposition cipher has a tiny keyspace and provides zero modern cryptographic security",
        kind: PrimitiveKind::ClassicalCipher,
        caps: &[CapTag::Deterministic],
        views: &[ViewTrait::Stateless, ViewTrait::Keyed, ViewTrait::DeterministicApi],
        signature: SignatureSpec {
            ops: &["encrypt", "decrypt"],
            key_bits: 4,
            nonce_bits: 0,
            tag_or_out_bits: 0,
        },
        classical_bits_num: 4,
        quantum_bits_num: 0,
        assumptions: &["RailFence-BROKEN"],
        constant_time: false,
        runtime_backed: true,
        perf_tier: 1,
    },
];

/// Return the complete static registry of stdlib cryptographic primitives.
pub fn all_primitives() -> &'static [PrimitiveInfo] {
    STDLIB_PRIMITIVES
}

/// Resolve a known primitive alias (such as `ChaCha20Poly1305` -> `ChaCha20_Poly1305`)
/// to its single canonical identifier in [`STDLIB_PRIMITIVES`].
pub fn resolve_primitive_alias(name: &str) -> &str {
    match name {
        "ChaCha20Poly1305" | "ChaCha20-Poly1305" => "ChaCha20_Poly1305",
        "ML_KEM" | "MLKEM512" | "MLKEM768" | "MLKEM1024" | "ML_KEM_768" => "MLKEM",
        "ML_DSA" | "MLDSA44" | "MLDSA65" | "MLDSA87" | "ML_DSA_65" => "MLDSA",
        "3DES" | "TDES" | "DES3" => "TripleDES",
        "2DES" | "Double_DES" | "DES2" => "DoubleDES",
        "Rail_Fence" => "RailFence",
        "Goldwasser_Micali" => "GoldwasserMicali",
        "CBC-MAC" => "CBC_MAC",
        "AES-CMAC" => "AES_CMAC",
        "AES-GCM" => "AES_GCM",
        "AES-CTR" => "AES_CTR",
        "AES-CFB" => "AES_CFB",
        "AES-OFB" => "AES_OFB",
        "SHA_1" | "SHA-1" => "SHA1",
        "SHA_256" | "SHA-256" => "SHA256",
        "SHA_512" | "SHA-512" => "SHA512",
        "AES_128" | "AES-128" => "AES128",
        "AES_256" | "AES-256" => "AES256",
        "AES_CBC" => "AES_CBC_NoMAC",
        "Curve25519" => "X25519",
        other => other,
    }
}

/// Look up security metadata for any known stdlib primitive (modern, legacy, or broken),
/// resolving canonical aliases cleanly.
pub fn lookup_primitive(name: &str) -> Option<&'static PrimitiveInfo> {
    let canonical = resolve_primitive_alias(name.trim());
    STDLIB_PRIMITIVES.iter().find(|p| p.name == canonical)
}

/// Look up a stdlib primitive by canonical name, registered alias, or `std.<ns>.<name>`
/// qualified path.
pub fn lookup_primitive_or_alias(name: &str) -> Option<&'static PrimitiveInfo> {
    let trimmed = name.trim();
    if trimmed.is_empty() {
        return None;
    }
    if let Some(info) = lookup_primitive(trimmed) {
        return Some(info);
    }
    if let Some((_, short)) = trimmed.rsplit_once('.') {
        return lookup_primitive(short);
    }
    None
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

static PRIMITIVE_META_REGISTRY: &[PrimitiveMeta] = &[
    // ========================================================================
    // Modern Cryptographic Primitives
    // ========================================================================
    PrimitiveMeta {
        id: "AES128",
        namespace: "std.crypto",
        status: SecurityStatus::Secure,
        assumptions: "PRP security of AES-128 permutation (10-round SPN)",
        classical_bits: "128",
        quantum_bits: "64 (Grover)",
        standards: "FIPS 197, NIST SP 800-38D (GCM)",
        known_attacks: "Biclique attack (~2^126.1); cache-timing if table-based; must use authenticated mode (GCM/GCM-SIV)",
        detection: "Verify authenticated encryption mode (avoid raw ECB or unauthenticated CBC)",
        replacement: "AES-256-GCM or ChaCha20-Poly1305 for 128-bit post-quantum symmetric margin",
    },
    PrimitiveMeta {
        id: "AES256",
        namespace: "std.crypto",
        status: SecurityStatus::Secure,
        assumptions: "PRP security of AES-256 permutation (14-round SPN)",
        classical_bits: "256",
        quantum_bits: "128 (Grover)",
        standards: "FIPS 197",
        known_attacks: "Related-key attacks (theoretical); no practical single-key attacks",
        detection: "Verify authenticated encryption mode before using as a raw block cipher",
        replacement: "Pair with an authenticated mode (AES-256-GCM or ChaCha20-Poly1305)",
    },
    PrimitiveMeta {
        id: "ChaCha20",
        namespace: "std.crypto",
        status: SecurityStatus::Secure,
        assumptions: "PRF / stream cipher indistinguishability of 20-round ARX core",
        classical_bits: "256",
        quantum_bits: "128 (Grover)",
        standards: "RFC 8439",
        known_attacks: "Nonce reuse breaks confidentiality (two-time pad); must pair with Poly1305 MAC for integrity",
        detection: "Audit nonce uniqueness and AEAD pairing (ChaCha20-Poly1305)",
        replacement: "XChaCha20-Poly1305 when random nonces are required",
    },
    PrimitiveMeta {
        id: "SHA256",
        namespace: "std.hash",
        status: SecurityStatus::Secure,
        assumptions: "Collision resistance, preimage & second-preimage resistance (Merkle-Damgard)",
        classical_bits: "128 (collision) / 256 (preimage)",
        quantum_bits: "85 (BHT collision) / 128 (Grover preimage)",
        standards: "FIPS 180-4",
        known_attacks: "Length-extension attacks if misused as H(key || msg) instead of HMAC",
        detection: "Flag direct keyed hashing SHA256(key || msg); prefer HMAC_SHA256 or SHA3/BLAKE3",
        replacement: "SHA256 (current standard), HMAC_SHA256 for MACs, or SHA3_256 / BLAKE3",
    },
    PrimitiveMeta {
        id: "SHA3_256",
        namespace: "std.hash",
        status: SecurityStatus::Secure,
        assumptions: "Keccak-f[1600] sponge indifferentiability (capacity c = 512)",
        classical_bits: "128 (collision) / 256 (preimage)",
        quantum_bits: "85 (collision) / 128 (preimage)",
        standards: "FIPS 202",
        known_attacks: "No practical attacks on full 24-round Keccak; immune to length-extension",
        detection: "Recommended modern hash primitive",
        replacement: "SHA3_256 (current standard)",
    },
    PrimitiveMeta {
        id: "BLAKE3",
        namespace: "std.hash",
        status: SecurityStatus::Secure,
        assumptions: "Reduced-round ChaCha-like compression in Merkle tree mode",
        classical_bits: "128 (collision) / 256 (preimage)",
        quantum_bits: "85 (collision) / 128 (preimage)",
        standards: "BLAKE3 Specification (IETF draft / widely deployed)",
        known_attacks: "No practical attacks; immune to length-extension; supports keyed/KDF modes natively",
        detection: "Recommended modern high-throughput hash primitive",
        replacement: "BLAKE3 (current standard)",
    },
    PrimitiveMeta {
        id: "HMAC_SHA256",
        namespace: "std.hash",
        status: SecurityStatus::Secure,
        assumptions: "PRF security of SHA-256 compression function",
        classical_bits: "256 (MAC forgery / PRF)",
        quantum_bits: "128 (Grover)",
        standards: "RFC 2104, FIPS 198-1",
        known_attacks: "Timing leaks if tag comparison is non-constant-time",
        detection: "Verify constant-time tag verification and non-truncated or >=128-bit tags",
        replacement: "HMAC_SHA256 (current standard) or KMAC256",
    },
    PrimitiveMeta {
        id: "P256",
        namespace: "std.ec",
        status: SecurityStatus::Secure,
        assumptions: "ECDLP / CDH / DDH in NIST P-256 (secp256r1) prime-order group",
        classical_bits: "128",
        quantum_bits: "0 (broken by Shor's algorithm)",
        standards: "FIPS 186-5, SEC 2, RFC 8446",
        known_attacks: "Invalid-curve attacks if on-curve checks omitted; Shor's algorithm on CRQC",
        detection: "Verify point-on-curve validation; flag for post-quantum migration roadmap",
        replacement: "MLKEM (FIPS 203) + ML-DSA (FIPS 204) or hybrid P256+MLKEM for quantum resistance",
    },
    PrimitiveMeta {
        id: "P384",
        namespace: "std.ec",
        status: SecurityStatus::Secure,
        assumptions: "ECDLP / CDH / DDH in NIST P-384 (secp384r1) prime-order group",
        classical_bits: "192",
        quantum_bits: "0 (broken by Shor's algorithm)",
        standards: "FIPS 186-5, SEC 2, RFC 8446",
        known_attacks: "Shor's algorithm on CRQC; safe margin for non-tight multi-round hybrid reductions",
        detection: "Verify point-on-curve validation; flag for post-quantum migration roadmap",
        replacement: "MLKEM (FIPS 203) + ML-DSA (FIPS 204) or hybrid P384+MLKEM for quantum resistance",
    },
    PrimitiveMeta {
        id: "Ristretto255",
        namespace: "std.ec",
        status: SecurityStatus::Secure,
        assumptions: "ECDLP / CDH / DDH in prime-order quotient group over Curve25519",
        classical_bits: "126",
        quantum_bits: "0 (broken by Shor's algorithm)",
        standards: "RFC 9496",
        known_attacks: "Eliminates Curve25519 cofactor=8 pitfalls; vulnerable to Shor's algorithm on CRQC",
        detection: "Recommended classical prime-order group; plan hybrid PQC migration for long-term secrets",
        replacement: "MLKEM / ML-DSA for post-quantum security",
    },
    PrimitiveMeta {
        id: "BLS12_381",
        namespace: "std.ec",
        status: SecurityStatus::Secure,
        assumptions: "Pairing-friendly Type-3 ECDLP / BDH / q-SDH on BLS12-381 (G1, G2, GT) with concrete ark-bls12-381 optimal Ate pairings and prime-order subgroup checks",
        classical_bits: "128 (conservative ~120-126 under TNFS)",
        quantum_bits: "0 (broken by Shor's algorithm)",
        standards: "IETF draft-irtf-cfrg-pairing-friendly-curves, EIP-2537, IETF BLS Signatures",
        known_attacks: "Subgroup attacks if membership checks skipped; rogue-key attacks without PoP; Shor's algorithm on CRQC",
        detection: "Require subgroup membership checks on deserialization and Proof-of-Possession for BLS aggregation",
        replacement: "Hash/lattice-based signatures & STARKs for post-quantum deployments",
    },
    PrimitiveMeta {
        id: "Poseidon2",
        namespace: "std.hash",
        status: SecurityStatus::Secure,
        assumptions: "ZK-friendly algebraic sponge permutation over Goldilocks prime p = 2^64 - 2^32 + 1 (t = 8, d = 7, R_F = 8 full external + R_P = 22 partial internal rounds)",
        classical_bits: "128",
        quantum_bits: "64-128 (Grover / algebraic)",
        standards: "Grassi et al. (2023) Poseidon2 (concrete Goldilocks permutation)",
        known_attacks: "Reduced-round algebraic/Grobner-basis attacks if round count is lowered",
        detection: "Verify full recommended round counts (R_F >= 8, R_P >= 22)",
        replacement: "Poseidon2 (ZK-friendly standard) or SHA256 / SHA3_256 / BLAKE3 outside ZK circuits",
    },
    PrimitiveMeta {
        id: "AES_GCM",
        namespace: "std.crypto",
        status: SecurityStatus::Secure,
        assumptions: "PRP security of AES-128 + GHASH universal hash over GF(2^128) with unique nonces",
        classical_bits: "128",
        quantum_bits: "64 (Grover)",
        standards: "NIST SP 800-38D",
        known_attacks: "Nonce reuse catastrophically leaks GHASH key H and XOR of plaintexts (Forbidden Attack)",
        detection: "Verify strict nonce uniqueness per key and constant-time tag verification",
        replacement: "AES-256-GCM or AES-GCM-SIV for nonce-misuse resistance",
    },
    PrimitiveMeta {
        id: "ChaCha20_Poly1305",
        namespace: "std.crypto",
        status: SecurityStatus::Secure,
        assumptions: "ChaCha20 PRF + Poly1305 one-time authenticator mod 2^130 - 5 with unique 96-bit nonces",
        classical_bits: "256 (confidentiality) / 128 (tag)",
        quantum_bits: "128 (Grover)",
        standards: "RFC 8439",
        known_attacks: "Nonce reuse breaks confidentiality and leaks Poly1305 one-time key",
        detection: "Verify strict nonce uniqueness and constant-time tag check",
        replacement: "ChaCha20_Poly1305 (current standard) or XChaCha20-Poly1305 for random nonces",
    },
    PrimitiveMeta {
        id: "AES_CMAC",
        namespace: "std.crypto",
        status: SecurityStatus::Secure,
        assumptions: "PRP security of AES-128 with subkeys K1, K2 preventing variable-length CBC-MAC forgery",
        classical_bits: "128",
        quantum_bits: "64 (Grover)",
        standards: "NIST SP 800-38B, RFC 4493",
        known_attacks: "Birthday collisions after ~2^64 blocks under a single key",
        detection: "Verify constant-time tag verification and re-keying well below 2^48 blocks",
        replacement: "AES_CMAC (current standard) or HMAC_SHA256 / KMAC256",
    },
    PrimitiveMeta {
        id: "AES_CFB",
        namespace: "std.crypto",
        status: SecurityStatus::Legacy,
        assumptions: "AES-128 in 128-bit Cipher Feedback mode (confidentiality only, unauthenticated)",
        classical_bits: "128 (CPA only, no integrity)",
        quantum_bits: "64 (Grover)",
        standards: "NIST SP 800-38A",
        known_attacks: "Malleable without MAC (1-bit ciphertext flip corrupts 1 bit in current block and full next block); IV reuse leaks plaintext XOR",
        detection: "Ensure Encrypt-then-MAC or migrate to AEAD (AES_GCM / ChaCha20_Poly1305)",
        replacement: "AES_GCM or ChaCha20_Poly1305",
    },
    PrimitiveMeta {
        id: "AES_OFB",
        namespace: "std.crypto",
        status: SecurityStatus::Legacy,
        assumptions: "AES-128 in 128-bit Output Feedback stream mode (confidentiality only, unauthenticated)",
        classical_bits: "128 (CPA only, no integrity)",
        quantum_bits: "64 (Grover)",
        standards: "NIST SP 800-38A",
        known_attacks: "Bit-flipping malleability without MAC; IV reuse is a two-time pad",
        detection: "Ensure Encrypt-then-MAC or migrate to AEAD (AES_GCM / ChaCha20_Poly1305)",
        replacement: "AES_GCM or ChaCha20_Poly1305",
    },
    PrimitiveMeta {
        id: "AES_CTR",
        namespace: "std.crypto",
        status: SecurityStatus::Legacy,
        assumptions: "AES-128 in 128-bit Counter mode (confidentiality only, unauthenticated)",
        classical_bits: "128 (CPA only, no integrity)",
        quantum_bits: "64 (Grover)",
        standards: "NIST SP 800-38A",
        known_attacks: "Bit-flipping malleability without MAC; nonce/counter reuse is a two-time pad",
        detection: "Ensure Encrypt-then-MAC or migrate to AEAD (AES_GCM / ChaCha20_Poly1305)",
        replacement: "AES_GCM or ChaCha20_Poly1305",
    },
    PrimitiveMeta {
        id: "Rabin",
        namespace: "std.crypto",
        status: SecurityStatus::Theoretical,
        assumptions: "Integer factoring / Quadratic Residuosity on Blum integers n = p*q (p == q == 3 mod 4)",
        classical_bits: "Factoring-equivalent (112+ bits for >=2048-bit n)",
        quantum_bits: "0 (broken by Shor's algorithm)",
        standards: "Rabin (1979) trapdoor permutation (educational / theoretical without OAEP)",
        known_attacks: "Chosen-ciphertext attack directly factors n via square-root oracle; Shor's algorithm",
        detection: "Never expose raw Rabin inversion oracle without CCA padding",
        replacement: "RSA-OAEP or MLKEM for production encryption",
    },
    PrimitiveMeta {
        id: "GoldwasserMicali",
        namespace: "std.crypto",
        status: SecurityStatus::Theoretical,
        assumptions: "Quadratic Residuosity Assumption (QRA) mod n = p*q (IND-CPA, XOR-homomorphic)",
        classical_bits: "Factoring / QR hardness (for >=2048-bit n)",
        quantum_bits: "0 (broken by Shor's algorithm)",
        standards: "Goldwasser & Micali (1982)",
        known_attacks: "High ciphertext expansion (1 bit per |n|-bit block); malleable (IND-CPA only, not IND-CCA2)",
        detection: "Educational / homomorphic-XOR primitive only; not IND-CCA2",
        replacement: "Paillier / BFV / CKKS for practical homomorphic encryption, or AES_GCM / MLKEM for general encryption",
    },
    PrimitiveMeta {
        id: "Paillier",
        namespace: "std.crypto",
        status: SecurityStatus::Secure,
        assumptions: "Decisional Composite Residuosity Assumption (DCRA) mod n^2 (IND-CPA, additively homomorphic)",
        classical_bits: "112+ (for >=2048-bit n)",
        quantum_bits: "0 (broken by Shor's algorithm)",
        standards: "Paillier (1999), ISO/IEC 18033-6",
        known_attacks: "Malleable by design (additive homomorphism, not IND-CCA2); Shor's algorithm",
        detection: "Verify modulus >= 2048 bits and pair with ZK proofs in malicious MPC/voting protocols",
        replacement: "Lattice-based additive/FHE schemes (BFV/BGV/TFHE) for post-quantum homomorphic encryption",
    },
    PrimitiveMeta {
        id: "MLKEM",
        namespace: "std.crypto",
        status: SecurityStatus::StandardizedPqc,
        assumptions: "Module Learning With Errors (MLWE) over R_q = Z_3329[X]/(X^256+1)",
        classical_bits: "128 / 192 / 256 (ML-KEM-512 / 768 / 1024)",
        quantum_bits: "118 / 176 / 233 (Core-SVP quantum estimates)",
        standards: "NIST FIPS 203 (ML-KEM / CRYSTALS-Kyber)",
        known_attacks: "Side-channel leakage during decapsulation if non-constant-time (KyberSlash)",
        detection: "Ensure constant-time FO re-encryption and implicit rejection",
        replacement: "MLKEM (FIPS 203 standardized post-quantum KEM)",
    },
    PrimitiveMeta {
        id: "Shamir",
        namespace: "std.crypto",
        status: SecurityStatus::Secure,
        assumptions: "Information-theoretic (perfect t-out-of-n threshold secrecy over F_p)",
        classical_bits: "Information-theoretic (unconditional)",
        quantum_bits: "Information-theoretic (unconditional)",
        standards: "Shamir (1979), SLIP-0039",
        known_attacks: "No integrity against malicious dealers/shareholders without VSS (Feldman/Pedersen)",
        detection: "Check whether verifiable secret sharing (VSS) is needed for active adversaries",
        replacement: "Feldman/Pedersen VSS or proactive secret sharing when active corruption is possible",
    },
    PrimitiveMeta {
        id: "ElGamal",
        namespace: "std.crypto",
        status: SecurityStatus::Secure,
        assumptions: "DDH (IND-CPA) / CDH in prime-order elliptic curve group",
        classical_bits: "128 (on P256 / Ristretto255)",
        quantum_bits: "0 (broken by Shor's algorithm)",
        standards: "ElGamal (1985), ISO/IEC 18033-2 (DHIES/ECIES)",
        known_attacks: "Malleable (only IND-CPA, not IND-CCA2) unless wrapped with Fujisaki-Okamoto/ZKP; Shor's algorithm",
        detection: "Flag raw ElGamal without CCA protection or NIZK proof of plaintext knowledge",
        replacement: "ECIES / HPKE (RFC 9180) for encryption, or MLKEM for post-quantum KEM",
    },
    PrimitiveMeta {
        id: "RSA_OAEP",
        namespace: "std.pk",
        status: SecurityStatus::Secure,
        assumptions: "RSA trapdoor permutation + Random Oracle Model (SHA-256 + MGF1-SHA256 OAEP padding, IND-CCA2)",
        classical_bits: "112 (2048-bit) / 128 (3072-bit)",
        quantum_bits: "0 (broken by Shor's algorithm)",
        standards: "RFC 8017 §7.1 (PKCS #1 v2.2 RSAES-OAEP), NIST SP 800-56B",
        known_attacks: "Manger's padding oracle attack if decryption distinguishes Y != 0, lHash mismatch, or PS/0x01 errors; Shor's algorithm on CRQC",
        detection: "Verify >= 2048-bit (ideally 3072-bit) modulus and constant-time uniform decryption error handling; plan post-quantum KEM migration",
        replacement: "MLKEM (FIPS 203) or hybrid X25519+MLKEM for post-quantum encryption",
    },
    PrimitiveMeta {
        id: "RSA_PSS",
        namespace: "std.pk",
        status: SecurityStatus::Secure,
        assumptions: "RSA problem + Random Oracle Model (SHA-256 + MGF1-SHA256 PSS encoding, EUF-CMA)",
        classical_bits: "112 (2048-bit) / 128 (3072-bit)",
        quantum_bits: "0 (broken by Shor's algorithm)",
        standards: "RFC 8017 §8.1 / §9.1 (PKCS #1 v2.2 RSASSA-PSS), FIPS 186-5",
        known_attacks: "Fault attacks on CRT signing if signature is not verified; small/shared primes; Shor's algorithm on CRQC",
        detection: "Verify >= 2048-bit (ideally 3072-bit) modulus, fresh random salt (default 32 bytes), and strict 0xBC/top-zero-bit verification",
        replacement: "Ed25519 (classical) or ML-DSA (FIPS 204) for post-quantum digital signatures",
    },
    PrimitiveMeta {
        id: "SPECK",
        namespace: "std.crypto",
        status: SecurityStatus::Secure,
        assumptions: "ARX block cipher PRP security (Beaulieu et al. SPECK-128/128: 32 rounds; 32/64 & 64/128 are small-block/benchmark variants)",
        classical_bits: "128 (SPECK-128/128); 32/64-bit block variants have small-block birthday bounds",
        quantum_bits: "64 (Grover on SPECK-128/128)",
        standards: "Beaulieu et al. (NSA 2013, IACR ePrint 2013/404), ISO/IEC 29167-22",
        known_attacks: "Small-block variants (SPECK-32/64, SPECK-64/128) suffer birthday collisions and reduced-round ARX differential/linear trails; raw block cipher lacks integrity without AEAD",
        detection: "Avoid 32-bit/64-bit block variants for production confidentiality; wrap in AEAD or prefer Ascon/AES_GCM/ChaCha20_Poly1305",
        replacement: "Ascon (NIST SP 800-232), AES_GCM, or ChaCha20_Poly1305",
    },
    PrimitiveMeta {
        id: "Ascon",
        namespace: "std.crypto",
        status: SecurityStatus::Secure,
        assumptions: "320-bit Ascon-p sponge/duplex permutation indifferentiability (Ascon-AEAD128: a=12, b=8, r=128; Ascon-Hash256: a=12, r=64)",
        classical_bits: "128 (AEAD & hash collision) / 256 (hash preimage)",
        quantum_bits: "64 (Grover AEAD) / 85-128 (hash)",
        standards: "NIST SP 800-232 (Ascon-Based Lightweight Cryptography Standards)",
        known_attacks: "Nonce reuse in Ascon-AEAD128 breaks confidentiality and leaks outer state; non-constant-time tag verification leaks tag bytes",
        detection: "Verify strict 128-bit nonce uniqueness per key and constant-time tag verification",
        replacement: "Ascon (NIST SP 800-232 current lightweight standard) or AES-256-GCM / ChaCha20_Poly1305",
    },
    PrimitiveMeta {
        id: "SigmaBullets",
        namespace: "std.zk",
        status: SecurityStatus::Secure,
        assumptions: "DLOG in Ristretto255 prime-order group + Random Oracle Model (SHA-256 Fiat-Shamir) with concrete Schnorr Sigma proofs and logarithmic-round Bulletproofs-style IPA Pedersen vector commitments",
        classical_bits: "126 (Ristretto255 prime-order subgroup)",
        quantum_bits: "0 (DLOG broken by Shor's algorithm)",
        standards: "Bulletproofs (Bunz et al. 2018), Schnorr Sigma Protocols (RFC 9496 Ristretto255)",
        known_attacks: "Frozen Heart (Fiat-Shamir transcript omission) breaks soundness if public inputs omitted; Shor's algorithm on CRQC",
        detection: "Verify all public statement elements and commitments are bound into the SHA-256 Fiat-Shamir transcript",
        replacement: "Hash-based SNARKs/STARKs or lattice ZKPs for post-quantum soundness",
    },
    // ========================================================================
    // Frontier & Advanced Cryptographic Primitives (`std.adv.*`)
    // ========================================================================
    PrimitiveMeta {
        id: "TraitorTracing",
        namespace: "std.adv",
        status: SecurityStatus::Secure,
        assumptions: "DDH in Ristretto255 prime-order group + SHA-256/ChaCha20-HMAC AEAD (PLBE / Boneh-Sahai-Waters index-hiding traitor tracing)",
        classical_bits: "126 (Ristretto255 DDH)",
        quantum_bits: "0 (broken by Shor's algorithm)",
        standards: "Boneh-Sahai-Waters (2006) PLBE Traitor Tracing",
        known_attacks: "Ciphertext size is O(n) in basic PLBE; pirate decoders with very low advantage require statistical jump estimation; Shor's algorithm on CRQC",
        detection: "Verify index-hiding slots are indistinguishable under DDH and tracer uses black-box encrypt_index probes",
        replacement: "Lattice-based PLBE / functional-encryption traitor tracing for post-quantum security",
    },
    PrimitiveMeta {
        id: "BroadcastEnc",
        namespace: "std.adv",
        status: SecurityStatus::Secure,
        assumptions: "DDH in Ristretto255 + Complete Subtree (NNL01) Subset-Cover with ChaCha20-HMAC AEAD bound to recipient set",
        classical_bits: "126 (Ristretto255 DDH)",
        quantum_bits: "0 (broken by Shor's algorithm)",
        standards: "Naor-Naor-Lotspiech (2001) Complete Subtree / BGW05 Broadcast Encryption",
        known_attacks: "Header size scales as O(r log(n/r)) with r revoked users; omitting recipient_set from AAD enables subset-substitution malleability",
        detection: "Verify recipient_set is authenticated as AAD and revoked users hold no node key in the cover",
        replacement: "MLKEM-based Complete Subtree / Subset-Difference broadcast encryption for post-quantum security",
    },
    PrimitiveMeta {
        id: "IPFE",
        namespace: "std.adv",
        status: SecurityStatus::Secure,
        assumptions: "DDH in Ristretto255 prime-order group (ABDP15 Inner-Product Functional Encryption, IND-CPA / s-IND-CPA)",
        classical_bits: "126 (Ristretto255 DDH)",
        quantum_bits: "0 (broken by Shor's algorithm)",
        standards: "Abdalla-Bourse-De Caro-Pointcheval (PKC 2015) DDH IPFE",
        known_attacks: "Linearly independent functional keys reveal the full plaintext vector x; BSGS decryption requires small bounded inner products; Shor's algorithm",
        detection: "Audit the number and linear span of issued functional keys sk_y and bound inner product range",
        replacement: "LWE-based IPFE (ABDP15 LWE variant) for post-quantum security",
    },
    PrimitiveMeta {
        id: "ABE",
        namespace: "std.adv",
        status: SecurityStatus::Secure,
        assumptions: "Bilinear Diffie-Hellman / Generic Group Model on BLS12-381 Type-3 pairings (BSW07 Threshold CP-ABE with per-user randomizer collusion resistance)",
        classical_bits: "128 (BLS12-381 conservative ~120-126)",
        quantum_bits: "0 (broken by Shor's algorithm)",
        standards: "Bethencourt-Sahai-Waters (IEEE S&P 2007) CP-ABE",
        known_attacks: "Key escrow at MSK authority; omitting per-user randomizer r_u breaks collusion resistance; Shor's algorithm on CRQC",
        detection: "Verify fresh per-user randomizer r_u in keygen and subgroup membership checks on BLS12-381 points",
        replacement: "LWE-based KP/CP-ABE (BGG+14) for post-quantum attribute-based encryption",
    },
    PrimitiveMeta {
        id: "PuncturedPRF",
        namespace: "std.adv",
        status: SecurityStatus::Secure,
        assumptions: "PRF / PRG security of SHA-256 in 128-level Goldreich-Goldwasser-Micali (GGM) binary tree with copath puncturing",
        classical_bits: "128 (collision/path) / 256 (PRG seed)",
        quantum_bits: "64-128 (Grover)",
        standards: "Goldreich-Goldwasser-Micali (1986), Sahai-Waters (STOC 2014) Constrained/Punctured PRF",
        known_attacks: "Leaking original seed alongside punctured key breaks pseudorandomness at x_star",
        detection: "Ensure punctured key contains only copath siblings and never root seed or leaf at x_star",
        replacement: "PuncturedPRF (SHA-256 / BLAKE3 GGM is post-quantum secure)",
    },
    PrimitiveMeta {
        id: "iO",
        namespace: "std.adv",
        status: SecurityStatus::Theoretical,
        assumptions: "Indistinguishability Obfuscation (iO) circuit equivalence model + Sahai-Waters (2014) PKE from iO + PuncturedPRF + PRG",
        classical_bits: "Theoretical (concrete table-canonicalization model for educational & hybrid-proof workflows)",
        quantum_bits: "Theoretical (depends on underlying iO assumption, e.g. JLS21 / lattice-iO)",
        standards: "Barak et al. (2001), Sahai & Waters (STOC 2014), Jain-Lin-Sahai (STOC 2021)",
        known_attacks: "Not VBB obfuscation; concrete table model is for protocol modeling and hybrid proofs, not standalone white-box DRM",
        detection: "Verify iO usage is restricted to functionally equivalent circuits (iO.check_equiv) in proof reductions",
        replacement: "Use concrete standard primitives (AEAD/KEM/Signatures) for production unless specialized FE/iO is required",
    },
    PrimitiveMeta {
        id: "VDF",
        namespace: "std.adv",
        status: SecurityStatus::Secure,
        assumptions: "Repeated Squaring Assumption (RSW) + Adaptive Root Assumption in RSA/hidden-order groups (Wesolowski 2019 VDF)",
        classical_bits: "112+ (for >=2048-bit RSA modulus N with unknown factorization; 128-bit prime challenge l)",
        quantum_bits: "0 (Shor's algorithm factors N and computes order)",
        standards: "Wesolowski (EUROCRYPT 2019) Efficient Verifiable Delay Functions",
        known_attacks: "Knowing phi(N) completely breaks sequentiality; weak/non-prime challenge l breaks soundness; class-group setup avoids trusted RSA setup",
        detection: "Ensure modulus N has unknown factorization (trusted ceremony or class group) and 128-bit prime challenge H_prime(g, y, T)",
        replacement: "Class-group Wesolowski VDF (transparent setup) or isogeny/STARK-based iterated hash VDF for post-quantum delay",
    },
    PrimitiveMeta {
        id: "TLP",
        namespace: "std.adv",
        status: SecurityStatus::Secure,
        assumptions: "RSW Repeated Squaring Assumption modulo RSA composite N = p*q with secret trapdoor phi(N) = (p-1)(q-1)",
        classical_bits: "112+ (for >=2048-bit RSA modulus N)",
        quantum_bits: "0 (Shor's algorithm factors N)",
        standards: "Rivest-Shamir-Wagner (MIT LCS 1996) Time-Lock Puzzles",
        known_attacks: "Leaking phi(N) or small primes p, q allows O(log T) trapdoor bypass; ASIC squaring speedups affect wall-clock calibration",
        detection: "Verify strong RSA primes (>=1024-bit each in production) and keep phi_N strictly secret from solvers",
        replacement: "RSW TLP with >=2048-bit N for classical settings; std.adv.LatticeTLP for post-quantum delay",
    },
    PrimitiveMeta {
        id: "LatticeTLP",
        namespace: "std.adv",
        status: SecurityStatus::Secure,
        assumptions: "Iterated CircSmallSecretLWE sequential chain over Z_q[X]/(X^n+1) + MLWE authenticated trapdoor shortcut (Agrawal et al. 2024)",
        classical_bits: "128+ (CircSmallSecretLWE / MLWE Core-SVP at n=256, k=3, q=3329)",
        quantum_bits: "128+ (post-quantum secure; zero Shor-broken assumptions)",
        standards: "Agrawal et al. (2024) Post-Quantum Lattice Time-Lock Puzzles",
        known_attacks: "Quantum-safe sequential depth requires concrete LWE dimension calibration (Agrawal et al. 2024)",
        detection: "Verify post-quantum CircSmallSecretLWE/MLWE parameter calibration and constant-time AEAD tag checks",
        replacement: "None (post-quantum lattice time-lock puzzle; std.adv.LatticeTLP)",
    },
    PrimitiveMeta {
        id: "FROST",
        namespace: "std.adv",
        status: SecurityStatus::Secure,
        assumptions: "One-More Discrete Logarithm (OMDL) in Ristretto255 + Random Oracle Model (SHA-256 binding factor rho_i prevents Drijvers/Wagner ROS attacks)",
        classical_bits: "126 (Ristretto255 prime-order group)",
        quantum_bits: "0 (broken by Shor's algorithm)",
        standards: "Komlo & Goldberg (SAC 2020), IETF RFC 9591 (FROST Two-Round Threshold Schnorr)",
        known_attacks: "Nonce reuse across two signing sessions leaks long-term secret share; omitting binding factor rho_i enables ROS/Drijvers concurrent forgery",
        detection: "Verify single-use nonce commitments (D_i, E_i) and binding factor rho_i = H(i, msg, all_comms)",
        replacement: "FROST (RFC 9591 classical standard); threshold Dilithium/ML-DSA for post-quantum threshold signing",
    },
    PrimitiveMeta {
        id: "AdaptorSig",
        namespace: "std.adv",
        status: SecurityStatus::Secure,
        assumptions: "DLOG in Ristretto255 + Random Oracle Model (Schnorr Adaptor Signatures with witness extractability & pre-signature unforgeability)",
        classical_bits: "126 (Ristretto255 prime-order group)",
        quantum_bits: "0 (broken by Shor's algorithm)",
        standards: "Poelstra (2017) Scriptless Scripts, Aumayr et al. (ASIACRYPT 2021) Generalized Adaptor Signatures",
        known_attacks: "Reusing nonce k across pre-signatures leaks signing key sk; omitting stmt_T from challenge hash breaks witness extractability",
        detection: "Verify R_adapted = R + T is bound inside the Schnorr challenge hash and pre_verify passes before locking funds",
        replacement: "Schnorr Adaptor Signatures (classical standard); lattice-based adaptor signatures for post-quantum scriptless scripts",
    },
    PrimitiveMeta {
        id: "PathORAM",
        namespace: "std.adv",
        status: SecurityStatus::Secure,
        assumptions: "Statistical access-pattern obliviousness (independent uniform leaf remapping on every access) + IND-CPA bucket encryption",
        classical_bits: "Information-theoretic access-pattern hiding (with IND-CPA storage encryption)",
        quantum_bits: "Information-theoretic access-pattern hiding (with post-quantum symmetric cipher)",
        standards: "Stefanov et al. (ACM CCS 2013) Path ORAM",
        known_attacks: "Failing to remap pos_map[addr] on read leaks repeated accesses; too-small bucket_size (Z < 4) increases stash overflow probability",
        detection: "Verify bucket_size >= 4, position map remapping on every read/write, and full path read + bottom-up eviction",
        replacement: "PathORAM (current standard) or Ring ORAM for reduced bandwidth",
    },
    // ========================================================================
    // Classical Educational Ciphers (`std.classical.*`)
    // ========================================================================
    PrimitiveMeta {
        id: "Caesar",
        namespace: "std.classical",
        status: SecurityStatus::Toy,
        assumptions: "None (26-key monoalphabetic shift cipher)",
        classical_bits: "4.7 (log2 26)",
        quantum_bits: "0",
        standards: "Historical / educational only",
        known_attacks: "Trivial brute force over all 26 shifts; frequency analysis",
        detection: "Any use of std.classical.Caesar in production code is insecure",
        replacement: "AES128 (GCM) or ChaCha20-Poly1305",
    },
    PrimitiveMeta {
        id: "Vigenere",
        namespace: "std.classical",
        status: SecurityStatus::Toy,
        assumptions: "None (periodic polyalphabetic substitution over Z_26)",
        classical_bits: "0 (broken by Kasiski / Friedman / chi-squared)",
        quantum_bits: "0",
        standards: "Historical / educational only",
        known_attacks: "Kasiski examination, Index of Coincidence key-length recovery, per-column frequency analysis",
        detection: "Any use of std.classical.Vigenere in production code is insecure",
        replacement: "AES128 (GCM) or ChaCha20-Poly1305",
    },
    PrimitiveMeta {
        id: "Affine",
        namespace: "std.classical",
        status: SecurityStatus::Toy,
        assumptions: "None (312-key monoalphabetic linear map (a*x + b) mod 26)",
        classical_bits: "8.3 (log2 312)",
        quantum_bits: "0",
        standards: "Historical / educational only",
        known_attacks: "Trivial 312-key brute force; 2 known plaintext characters solve (a, b) algebraically",
        detection: "Any use of std.classical.Affine in production code is insecure",
        replacement: "AES128 (GCM) or ChaCha20-Poly1305",
    },
    PrimitiveMeta {
        id: "Substitution",
        namespace: "std.classical",
        status: SecurityStatus::Toy,
        assumptions: "None (monoalphabetic bijection over 26 letters)",
        classical_bits: "0 (practical ciphertext-only break via n-gram statistics)",
        quantum_bits: "0",
        standards: "Historical / educational only",
        known_attacks: "Unigram/bigram/trigram frequency analysis, hill-climbing / MCMC ciphertext-only attack",
        detection: "Any use of std.classical.Substitution in production code is insecure",
        replacement: "AES128 (GCM) or ChaCha20-Poly1305",
    },
    PrimitiveMeta {
        id: "Hill",
        namespace: "std.classical",
        status: SecurityStatus::Toy,
        assumptions: "None (linear matrix multiplication over Z_26)",
        classical_bits: "0 (broken by known-plaintext linear algebra)",
        quantum_bits: "0",
        standards: "Historical / educational only (Hill 1929)",
        known_attacks: "Trivial known-plaintext attack: 2 linearly independent digrams recover 2x2 key matrix K = C * P^-1 mod 26",
        detection: "Any use of std.classical.Hill in production code is insecure",
        replacement: "AES128 (GCM) or ChaCha20-Poly1305",
    },
    PrimitiveMeta {
        id: "OTP",
        namespace: "std.classical",
        status: SecurityStatus::Theoretical,
        assumptions: "True uniform random key, |key| >= |msg|, single-use only, secure out-of-band key distribution",
        classical_bits: "Information-theoretic (if key is truly random & never reused)",
        quantum_bits: "Information-theoretic (if key is truly random & never reused)",
        standards: "Shannon (1949) theoretical benchmark",
        known_attacks: "Key reuse (crib-dragging / two-time pad) completely breaks confidentiality; provides zero integrity/malleability protection",
        detection: "Flag OTP key reuse or missing MAC (e.g. Wegman-Carter / HMAC_SHA256)",
        replacement: "ChaCha20-Poly1305 or AES-GCM for practical authenticated encryption",
    },
    PrimitiveMeta {
        id: "RailFence",
        namespace: "std.classical",
        status: SecurityStatus::Toy,
        assumptions: "None (zigzag transposition cipher over k rails)",
        classical_bits: "0 (trivial brute force over rail count k)",
        quantum_bits: "0",
        standards: "Historical / educational only",
        known_attacks: "Trivial brute force over rail count k < len(ct); preserves character frequency distribution",
        detection: "Any use of std.classical.RailFence in production code is insecure",
        replacement: "AES_GCM or ChaCha20_Poly1305",
    },
    // ========================================================================
    // Legacy & Broken Primitives (`std.legacy.*`)
    // ========================================================================
    PrimitiveMeta {
        id: "DES",
        namespace: "std.legacy",
        status: SecurityStatus::Broken,
        assumptions: "56-bit key 16-round Feistel block cipher (64-bit block)",
        classical_bits: "56 (practically broken)",
        quantum_bits: "28 (Grover)",
        standards: "FIPS 46-3 (withdrawn 2005)",
        known_attacks: "Exhaustive key search (EFF Deep Crack 1998, COPACOBANA, cloud GPUs in hours); Sweet32 64-bit block collisions; linear/differential cryptanalysis",
        detection: "Lint error on any DES usage outside educational/legacy-interoperability tests",
        replacement: "AES128 / AES-256 (GCM) or ChaCha20-Poly1305",
    },
    PrimitiveMeta {
        id: "TripleDES",
        namespace: "std.legacy",
        status: SecurityStatus::Legacy,
        assumptions: "3-key EDE DES (168-bit key, 112-bit effective security, 64-bit block)",
        classical_bits: "112 (meet-in-the-middle) / 32 (Sweet32 block birthday)",
        quantum_bits: "56 (Grover)",
        standards: "NIST SP 800-67 (disallowed for new applications after 2023)",
        known_attacks: "Sweet32 birthday attack on 64-bit blocks (~32 GB); meet-in-the-middle reduces 3-key 3DES to 112 bits; 2-key 3DES has ~80-bit security",
        detection: "Deprecation warning on TripleDES / 3DES usage; enforce re-keying well below 2^20 blocks if legacy interop required",
        replacement: "AES128 / AES-256 (GCM) or ChaCha20-Poly1305",
    },
    PrimitiveMeta {
        id: "DoubleDES",
        namespace: "std.legacy",
        status: SecurityStatus::Broken,
        assumptions: "2-key cascaded DES E_{k2}(E_{k1}(m)) (112-bit key, ~57-bit effective security)",
        classical_bits: "57 (broken by Meet-in-the-Middle attack)",
        quantum_bits: "28",
        standards: "Educational counterexample (Diffie & Hellman 1977)",
        known_attacks: "Meet-in-the-Middle (MITM) recovers (k1, k2) in 2^57 time and 2^56 space given 2 plaintext-ciphertext pairs",
        detection: "Hard error on DoubleDES usage outside educational MITM demonstrations",
        replacement: "AES_GCM or ChaCha20_Poly1305",
    },
    PrimitiveMeta {
        id: "RC4",
        namespace: "std.legacy",
        status: SecurityStatus::Broken,
        assumptions: "256-byte permutation stream cipher (KSA + PRGA)",
        classical_bits: "0 (keystream biases & WEP key recovery)",
        quantum_bits: "0",
        standards: "RFC 6229 (test vectors), RFC 7465 (prohibited in TLS)",
        known_attacks: "Fluhrer-Mantin-Shamir (WEP), Mantin digraph biases, Royal Holloway/NOMORE multi-session plaintext recovery, Bar-Mitzvah attack",
        detection: "Hard error on RC4 usage in any new protocol or TLS cipher suite",
        replacement: "ChaCha20-Poly1305 or AES-GCM",
    },
    PrimitiveMeta {
        id: "MD5",
        namespace: "std.legacy",
        status: SecurityStatus::Broken,
        assumptions: "128-bit Merkle-Damgard hash (collision resistance completely broken)",
        classical_bits: "18 (chosen-prefix/identical-prefix collisions in seconds)",
        quantum_bits: "0",
        standards: "RFC 1321 (deprecated for security by RFC 6151)",
        known_attacks: "Wang et al. (2004) collisions, Stevens et al. chosen-prefix collisions (Flame malware, rogue CA certs), length extension",
        detection: "Hard error on MD5 for signatures, certificates, integrity, or password hashing",
        replacement: "SHA256, SHA3_256, or BLAKE3 (and Argon2id for passwords)",
    },
    PrimitiveMeta {
        id: "SHA1",
        namespace: "std.legacy",
        status: SecurityStatus::Broken,
        assumptions: "160-bit Merkle-Damgard hash (collision resistance broken)",
        classical_bits: "61-63 (SHAttered / chosen-prefix collisions practical)",
        quantum_bits: "0",
        standards: "FIPS 180-4 (disallowed for digital signatures by NIST SP 800-131A)",
        known_attacks: "SHAttered identical-prefix collision (2017, ~2^63), Leurent-Peyrin chosen-prefix collision (2020, ~$45k), length extension",
        detection: "Hard error on SHA1 for signatures, certs, and collision-sensitive commitments",
        replacement: "SHA256, SHA3_256, or BLAKE3",
    },
    PrimitiveMeta {
        id: "CRC32",
        namespace: "std.legacy",
        status: SecurityStatus::Broken,
        assumptions: "Non-cryptographic linear polynomial checksum over GF(2)[X]",
        classical_bits: "0 (linear over GF(2), trivially forgeable)",
        quantum_bits: "0",
        standards: "IEEE 802.3 (error detection ONLY, never cryptographic integrity)",
        known_attacks: "Linearity allows trivial collision/preimage forging and bit-flipping compensation (e.g. WEP ICV forgery)",
        detection: "Flag any use of CRC32 in a cryptographic or adversarial integrity context",
        replacement: "HMAC_SHA256, SHA256, or BLAKE3",
    },
    PrimitiveMeta {
        id: "AES_ECB",
        namespace: "std.legacy",
        status: SecurityStatus::Broken,
        assumptions: "Deterministic block-by-block AES-128 without IV or authentication",
        classical_bits: "0 (fails IND-CPA; leaks plaintext equality)",
        quantum_bits: "0",
        standards: "NIST SP 800-38A (not IND-CPA secure for multi-block messages)",
        known_attacks: "Identical plaintext blocks produce identical ciphertext blocks (ECB penguin); cut-and-paste block replay/reordering",
        detection: "Hard error on AES_ECB for any multi-block or repeated-message encryption",
        replacement: "AES-GCM, AES-GCM-SIV, or ChaCha20-Poly1305",
    },
    PrimitiveMeta {
        id: "AES_CBC_NoMAC",
        namespace: "std.legacy",
        status: SecurityStatus::Broken,
        assumptions: "Unauthenticated AES-128-CBC with PKCS#7 padding",
        classical_bits: "0 (broken under chosen-ciphertext / padding oracle attacks)",
        quantum_bits: "0",
        standards: "NIST SP 800-38A (without MAC fails IND-CCA2)",
        known_attacks: "Vaudenay CBC padding oracle attack (recovers plaintext byte-by-byte), BEAST, POODLE, bit-flipping malleability on next block",
        detection: "Hard error on CBC encryption without Encrypt-then-MAC (HMAC_SHA256) or AEAD",
        replacement: "AES-GCM, ChaCha20-Poly1305, or Encrypt-then-MAC (AES-CBC + HMAC_SHA256)",
    },
    PrimitiveMeta {
        id: "TextbookRSA",
        namespace: "std.legacy",
        status: SecurityStatus::Broken,
        assumptions: "Unpadded modular exponentiation m^e mod n",
        classical_bits: "0 (fails IND-CPA & EUF-CMA regardless of modulus size)",
        quantum_bits: "0 (Shor's algorithm also factors n)",
        standards: "Educational only (never use without OAEP / PSS padding)",
        known_attacks: "Deterministic (fails IND-CPA), multiplicative malleability E(m1)*E(m2)=E(m1*m2), Hastad broadcast attack (small e), Bleichenbacher / Coppersmith small-root attacks, blinding existential forgery",
        detection: "Hard error on raw m^e mod n encryption or signing without OAEP/PSS",
        replacement: "RSA-OAEP / RSA-PSS (classical) or MLKEM + ML-DSA (post-quantum)",
    },
    PrimitiveMeta {
        id: "CBC_MAC",
        namespace: "std.legacy",
        status: SecurityStatus::Broken,
        assumptions: "Raw unkeyed-final-block CBC-MAC over AES-128 (secure ONLY for fixed-length messages)",
        classical_bits: "0 (for variable-length messages; trivial 1-query extension forgery)",
        quantum_bits: "0",
        standards: "Educational counterexample (Bellare-Kilian-Rogaway 1994)",
        known_attacks: "Variable-length forgery: given t1 = MAC(m1) and t2 = MAC(m2), MAC(m1 || (m2_0 ^ t1) || m2_rest) == t2",
        detection: "Hard error on raw CBC_MAC for variable-length messages; require CMAC or HMAC",
        replacement: "AES_CMAC (NIST SP 800-38B) or HMAC_SHA256",
    },
];

/// Returns the unified static registry of ProofOven primitive display metadata.
pub fn all_primitive_meta() -> &'static [PrimitiveMeta] {
    PRIMITIVE_META_REGISTRY
}

/// Look up primitive display metadata by short id (e.g. `"DES"`, `"AES128"`), registered
/// alias (e.g. `"ChaCha20Poly1305"` -> `"ChaCha20_Poly1305"`), or qualified name
/// (e.g. `"std.legacy.DES"`, `"std.classical.Caesar"`).
pub fn lookup_primitive_meta(name: &str) -> Option<&'static PrimitiveMeta> {
    let trimmed = name.trim();
    if trimmed.is_empty() {
        return None;
    }
    let canonical = resolve_primitive_alias(trimmed);
    // 1. Exact id or alias match
    if let Some(m) = PRIMITIVE_META_REGISTRY.iter().find(|m| m.id == canonical) {
        return Some(m);
    }
    // 2. Exact qualified `namespace.id` (including aliased short names)
    if let Some(m) = PRIMITIVE_META_REGISTRY.iter().find(|m| {
        trimmed
            .strip_prefix(m.namespace)
            .and_then(|rest| rest.strip_prefix('.'))
            .map(resolve_primitive_alias)
            == Some(m.id)
    }) {
        return Some(m);
    }
    // 3. Case-insensitive match on id, alias, or qualified name
    let lower = trimmed.to_ascii_lowercase();
    PRIMITIVE_META_REGISTRY.iter().find(|m| {
        m.id.eq_ignore_ascii_case(canonical)
            || m.id.eq_ignore_ascii_case(&lower)
            || format!("{}.{}", m.namespace, m.id).eq_ignore_ascii_case(&lower)
    })
}

/// Exact lookup for broken or legacy primitives targeted by compiler lints and `oven bake`.
/// Uses the single canonical alias resolver (`resolve_primitive_alias`) and accepts either
/// a short name or a dotted path ending in the primitive name.
pub fn lookup_weak_or_broken_primitive(name: &str) -> Option<&'static PrimitiveInfo> {
    let trimmed = name.trim();
    let short = trimmed.rsplit('.').next().unwrap_or(trimmed);
    let canonical = resolve_primitive_alias(short);
    STDLIB_PRIMITIVES
        .iter()
        .find(|p| p.name == canonical && p.status != PrimitiveStatus::Recommended)
}

/// Generic fallback metadata for wildcard `std.classical.*` or `std.legacy.*` imports.
static CLASSICAL_NAMESPACE_INFO: PrimitiveInfo = PrimitiveInfo {
    name: "std.classical",
    category: "Broken Classical Ciphers Namespace",
    status: PrimitiveStatus::Broken,
    classical_bits: "0–8 bits — BROKEN",
    quantum_bits: "0 bits — BROKEN",
    known_attacks: "Historical/educational ciphers broken by frequency analysis, Kasiski, or linear algebra",
    replacement: "AES_GCM or ChaCha20 (std.sym.AES_GCM / std.sym.ChaCha20)",
    broken_assumption: "Classical historical ciphers provide zero modern cryptographic security",
    kind: PrimitiveKind::ClassicalCipher,
    caps: &[],
    views: &[],
    signature: SignatureSpec {
        ops: &["encrypt", "decrypt"],
        key_bits: 0,
        nonce_bits: 0,
        tag_or_out_bits: 0,
    },
    classical_bits_num: 0,
    quantum_bits_num: 0,
    assumptions: &["Classical-BROKEN"],
    constant_time: false,
    runtime_backed: true,
    perf_tier: 1,
};

static LEGACY_NAMESPACE_INFO: PrimitiveInfo = PrimitiveInfo {
    name: "std.legacy",
    category: "Broken / Deprecated Legacy Primitives Namespace",
    status: PrimitiveStatus::Broken,
    classical_bits: "Broken / Deprecated",
    quantum_bits: "Broken",
    known_attacks: "Deprecated primitives (MD5, SHA1, DES, RC4, AES_ECB, TextbookRSA, TripleDES) with known practical breaks",
    replacement: "SHA256/BLAKE3, AES_GCM/ChaCha20Poly1305, RSA_OAEP/MLKEM",
    broken_assumption: "Legacy cryptographic primitives in std.legacy have known practical attacks",
    kind: PrimitiveKind::ClassicalCipher,
    caps: &[],
    views: &[],
    signature: SignatureSpec {
        ops: &[],
        key_bits: 0,
        nonce_bits: 0,
        tag_or_out_bits: 0,
    },
    classical_bits_num: 0,
    quantum_bits_num: 0,
    assumptions: &["Legacy-BROKEN"],
    constant_time: false,
    runtime_backed: true,
    perf_tier: 1,
};

/// Check if an attribute list contains `@allow(legacy_primitive)` or `[allow(legacy_primitive)]`.
pub fn has_allow_legacy_attr(attrs: &[Attr]) -> bool {
    attrs.iter().any(attr_allows_legacy)
}

fn attr_allows_legacy(attr: &Attr) -> bool {
    if attr.name == "allow" {
        return attr.args.iter().any(|a| is_legacy_allow_arg(&a.value.node));
    }
    if attr.name.is_empty() {
        for arg in &attr.args {
            if let Expr::Call { callee, args, .. } = &arg.value.node {
                if matches!(&callee.node, Expr::Ident(s) if s == "allow")
                    && args.iter().any(|a| is_legacy_allow_arg(&a.value.node))
                {
                    return true;
                }
            }
            if is_legacy_allow_arg(&arg.value.node) {
                return true;
            }
        }
    }
    false
}

fn is_legacy_allow_arg(expr: &Expr) -> bool {
    match expr {
        Expr::Ident(s) | Expr::Str(s) => matches!(
            s.as_str(),
            "legacy_primitive" | "legacy_primitives" | "broken_primitive" | "broken_primitives"
        ),
        _ => false,
    }
}

/// Detect file-level `@allow(legacy_primitive)` or `[allow(legacy_primitive)]`
/// appearing before `level` or `import` (or as `#![allow(legacy_primitive)]`).
pub fn file_allows_legacy_primitive(source: &str) -> bool {
    let lines: Vec<&str> = source.lines().collect();
    for (idx, raw) in lines.iter().enumerate() {
        let trimmed = raw.trim();
        if trimmed.is_empty() || trimmed.starts_with("//") {
            continue;
        }
        if trimmed.contains("#![allow(legacy_primitive")
            || trimmed.contains("#![allow(broken_primitive")
        {
            return true;
        }
        let is_allow_line = trimmed == "@allow(legacy_primitive)"
            || trimmed == "[allow(legacy_primitive)]"
            || trimmed == "@allow(broken_primitive)"
            || trimmed == "[allow(broken_primitive)]";
        if is_allow_line {
            for next_raw in &lines[idx + 1..] {
                let next = next_raw.trim();
                if next.is_empty() || next.starts_with("//") {
                    continue;
                }
                if next.starts_with("level ")
                    || next.starts_with("import ")
                    || next.starts_with("@allow(")
                    || next.starts_with("[allow(")
                {
                    return true;
                }
                break;
            }
        }
    }
    false
}

/// Scan an entire `SourceFile` AST for imports and usages of broken or legacy primitives.
pub fn scan_legacy_primitives(ast: &SourceFile) -> Vec<LegacyPrimitiveFinding> {
    let file_allowed = file_allows_legacy_primitive(&ast.source);
    let mut shadowed_schemes = BTreeSet::new();
    collect_user_scheme_names(&ast.items, &mut shadowed_schemes);
    let mut import_aliases = BTreeMap::new();
    collect_legacy_import_aliases(&ast.items, &mut import_aliases);
    let mut findings = Vec::new();
    let mut ctx = ScanCtx {
        file_allowed,
        any_decl_allowed: false,
        any_decl_unallowed_for_prim: BTreeSet::new(),
        shadowed_schemes,
        import_aliases,
        current_fn: None,
        findings: &mut findings,
    };
    ctx.scan_top_decls(&ast.items, file_allowed, None);

    if !file_allowed && ctx.any_decl_allowed {
        let allowed_prims: BTreeSet<&'static str> = ctx
            .findings
            .iter()
            .filter(|f| !f.is_import && f.allowed_by_attr)
            .map(|f| f.primitive.name)
            .collect();
        for f in ctx.findings.iter_mut() {
            if f.is_import
                && allowed_prims.contains(f.primitive.name)
                && !ctx.any_decl_unallowed_for_prim.contains(f.primitive.name)
            {
                f.allowed_by_attr = true;
            }
        }
    }

    findings
}

fn collect_user_scheme_names(decls: &[Spanned<TopDecl>], out: &mut BTreeSet<String>) {
    for item in decls {
        match &item.node {
            TopDecl::Scheme { name, body, .. } => {
                out.insert(name.clone());
                collect_user_scheme_names(body, out);
            }
            TopDecl::Module { body, .. } | TopDecl::Algebra { body, .. } => {
                collect_user_scheme_names(body, out);
            }
            TopDecl::Impl { .. } => {}
            _ => {}
        }
    }
}

fn collect_legacy_import_aliases(
    decls: &[Spanned<TopDecl>],
    out: &mut BTreeMap<String, Vec<String>>,
) {
    for item in decls {
        match &item.node {
            TopDecl::Import(items) => {
                for imp in items {
                    if let Some(alias) = &imp.alias {
                        out.insert(alias.clone(), imp.path.clone());
                    } else if imp.group.is_empty() {
                        if let Some(last) = imp.path.last() {
                            out.entry(last.clone()).or_insert_with(|| imp.path.clone());
                        }
                    }
                }
            }
            TopDecl::Module { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Algebra { body, .. } => collect_legacy_import_aliases(body, out),
            TopDecl::Assumption { games, .. } => collect_legacy_import_aliases(games, out),
            _ => {}
        }
    }
}

fn expr_dotted_segments(expr: &Expr) -> Option<Vec<String>> {
    match expr {
        Expr::Ident(s) => Some(vec![s.clone()]),
        Expr::Field { base, field } => {
            let mut parts = expr_dotted_segments(&base.node)?;
            parts.push(field.clone());
            Some(parts)
        }
        _ => None,
    }
}

fn static_string_index(expr: &Expr) -> Option<&str> {
    match expr {
        Expr::Str(s) => Some(s.as_str()),
        _ => None,
    }
}

struct ScanCtx<'a> {
    file_allowed: bool,
    any_decl_allowed: bool,
    any_decl_unallowed_for_prim: BTreeSet<&'static str>,
    shadowed_schemes: BTreeSet<String>,
    import_aliases: BTreeMap<String, Vec<String>>,
    current_fn: Option<String>,
    findings: &'a mut Vec<LegacyPrimitiveFinding>,
}

impl<'a> ScanCtx<'a> {
    fn record_usage(
        &mut self,
        info: &'static PrimitiveInfo,
        span: Span,
        context: String,
        in_protocol: Option<&str>,
        is_import: bool,
        allowed: bool,
    ) {
        if !is_import && !allowed {
            self.any_decl_unallowed_for_prim.insert(info.name);
        }
        self.findings.push(LegacyPrimitiveFinding {
            primitive: info,
            span,
            context,
            in_protocol: in_protocol.map(str::to_string),
            in_function: self.current_fn.clone(),
            is_import,
            allowed_by_attr: allowed,
        });
    }

    fn canonical_path(&self, segs: &[String]) -> Vec<String> {
        let mut out = segs.to_vec();
        if let Some(first) = out.first().cloned() {
            if let Some(mapped) = self.import_aliases.get(&first) {
                let mut replaced = mapped.clone();
                replaced.extend(out.into_iter().skip(1));
                out = replaced;
            }
        }
        out
    }

    fn std_namespace_path(&self, segs: &[String]) -> Vec<String> {
        let resolved = self.canonical_path(segs);
        // `import std` / `import std.legacy` binds the last segment locally at runtime.
        if resolved.first().map(String::as_str) == Some("std") {
            return resolved;
        }
        resolved
    }

    fn scan_top_decls(
        &mut self,
        decls: &[Spanned<TopDecl>],
        inherited_allow: bool,
        proto_name: Option<&str>,
    ) {
        for item in decls {
            match &item.node {
                TopDecl::Import(imports) => {
                    for imp in imports {
                        self.scan_import(imp, item.span, inherited_allow, proto_name);
                    }
                }
                TopDecl::Module { attrs, body, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    if allow && !self.file_allowed {
                        self.any_decl_allowed = true;
                    }
                    self.scan_top_decls(body, allow, proto_name);
                }
                TopDecl::Algebra { attrs, body, .. }
                | TopDecl::Scheme { attrs, body, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    if allow && !self.file_allowed {
                        self.any_decl_allowed = true;
                    }
                    self.scan_top_decls(body, allow, proto_name);
                }
                TopDecl::Impl { .. } => {
                    // D1: do not treat `impl` bodies as active lowered code.
                }
                TopDecl::Protocol {
                    attrs,
                    name,
                    requires,
                    assuming,
                    oracles,
                    body,
                    ..
                } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    if allow && !self.file_allowed {
                        self.any_decl_allowed = true;
                    }
                    let ctx_lbl = format!("protocol `{name}`");
                    for r in requires {
                        self.scan_expr(&r.node, r.span, &ctx_lbl, Some(name), allow);
                    }
                    for a in assuming {
                        self.scan_expr(&a.node, a.span, &ctx_lbl, Some(name), allow);
                    }
                    for (_, o) in oracles {
                        self.scan_expr(&o.node, o.span, &ctx_lbl, Some(name), allow);
                    }
                    self.scan_proto_stmts(body, &ctx_lbl, Some(name), allow);
                }
                TopDecl::Functionality { attrs, name, state, body, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    if allow && !self.file_allowed {
                        self.any_decl_allowed = true;
                    }
                    let ctx_lbl = format!("functionality `{name}`");
                    for (_, e) in state {
                        self.scan_expr(&e.node, e.span, &ctx_lbl, proto_name, allow);
                    }
                    self.scan_proto_stmts(body, &ctx_lbl, proto_name, allow);
                }
                TopDecl::Fn { attrs, name, body, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    if allow && !self.file_allowed {
                        self.any_decl_allowed = true;
                    }
                    let ctx_lbl = format!("fn `{name}`");
                    let prev_fn = self.current_fn.replace(name.clone());
                    self.scan_stmts(body, &ctx_lbl, proto_name, allow);
                    self.current_fn = prev_fn;
                }
                TopDecl::SBox { attrs, name, table, body, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    let ctx_lbl = format!("sbox `{name}`");
                    if let Some(tbl) = table {
                        for e in tbl {
                            self.scan_expr(&e.node, e.span, &ctx_lbl, proto_name, allow);
                        }
                    }
                    self.scan_stmts(body, &ctx_lbl, proto_name, allow);
                }
                TopDecl::Game { attrs, name, patches, body, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    let ctx_lbl = format!("game `{name}`");
                    for p in patches {
                        match &p.node {
                            GamePatch::Replace { target, replacement } => {
                                self.scan_expr(&target.node, target.span, &ctx_lbl, proto_name, allow);
                                self.scan_expr(&replacement.node, replacement.span, &ctx_lbl, proto_name, allow);
                            }
                            GamePatch::OnHandler { guard, body, .. } => {
                                if let Some(g) = guard {
                                    self.scan_expr(&g.node, g.span, &ctx_lbl, proto_name, allow);
                                }
                                self.scan_stmts(body, &ctx_lbl, proto_name, allow);
                            }
                            GamePatch::Stmt(s) => self.scan_stmt(s, p.span, &ctx_lbl, proto_name, allow),
                        }
                    }
                    self.scan_stmts(body, &ctx_lbl, proto_name, allow);
                }
                TopDecl::Stub { attrs, name, constraints, body, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    if allow && !self.file_allowed {
                        self.any_decl_allowed = true;
                    }
                    let ctx_lbl = format!("declaration `{name}`");
                    for law in &constraints.laws {
                        self.scan_expr(&law.expr.node, law.expr.span, &ctx_lbl, proto_name, allow);
                    }
                    self.scan_stmts(body, &ctx_lbl, proto_name, allow);
                }
                TopDecl::Assumption { attrs, name, body, games, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    if allow && !self.file_allowed {
                        self.any_decl_allowed = true;
                    }
                    let ctx_lbl = format!("assumption `{name}`");
                    self.scan_stmts(body, &ctx_lbl, proto_name, allow);
                    self.scan_top_decls(games, allow, proto_name);
                }
                TopDecl::Reduction { attrs, name, assumption, body, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    if allow && !self.file_allowed {
                        self.any_decl_allowed = true;
                    }
                    let ctx_lbl = format!("reduction `{name}`");
                    if let Some(a) = assumption {
                        self.scan_expr(&a.node, a.span, &ctx_lbl, proto_name, allow);
                    }
                    self.scan_stmts(body, &ctx_lbl, proto_name, allow);
                }
                TopDecl::Simulator { attrs, name, body, .. }
                | TopDecl::Oracle { attrs, name, body, .. }
                | TopDecl::Test { attrs, name, body, .. }
                | TopDecl::Property { attrs, name, body, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    if allow && !self.file_allowed {
                        self.any_decl_allowed = true;
                    }
                    let ctx_lbl = format!("declaration `{name}`");
                    self.scan_stmts(body, &ctx_lbl, proto_name, allow);
                }
                TopDecl::Bench { attrs, name, body } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    let ctx_lbl = format!("bench `{}`", name.as_deref().unwrap_or("anonymous"));
                    self.scan_stmts(body, &ctx_lbl, proto_name, allow);
                }
                TopDecl::Scenario { attrs, name, attacks, steps, expects, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    let ctx_lbl = format!("scenario `{name}`");
                    for atk in attacks {
                        self.scan_stmts(&atk.node.body, &ctx_lbl, proto_name, allow);
                    }
                    self.scan_stmts(steps, &ctx_lbl, proto_name, allow);
                    for e in expects {
                        self.scan_expr(&e.node, e.span, &ctx_lbl, proto_name, allow);
                    }
                }
                TopDecl::ZkTx { attrs, name, requires, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    let ctx_lbl = format!("zk_tx `{name}`");
                    self.scan_stmts(requires, &ctx_lbl, proto_name, allow);
                }
                TopDecl::Theorem { attrs, name, headers, proof, refine, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    let ctx_lbl = format!("theorem `{name}`");
                    self.scan_headers(headers, &ctx_lbl, proto_name, allow);
                    self.scan_proof(proof, &ctx_lbl, proto_name, allow);
                    self.scan_stmts(refine, &ctx_lbl, proto_name, allow);
                }
                TopDecl::Lemma { attrs, name, headers, proof, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    let ctx_lbl = format!("lemma `{name}`");
                    self.scan_headers(headers, &ctx_lbl, proto_name, allow);
                    self.scan_proof(proof, &ctx_lbl, proto_name, allow);
                }
                TopDecl::Const { name, value, .. } | TopDecl::SchemeAlias { name, value, .. } => {
                    let ctx_lbl = format!("const `{name}`");
                    self.scan_expr(&value.node, value.span, &ctx_lbl, proto_name, inherited_allow);
                }
                TopDecl::Stmt(s) => {
                    self.scan_stmt(s, item.span, "top-level script", proto_name, inherited_allow);
                }
                TopDecl::Detector { .. }
                | TopDecl::AttackModel { .. }
                | TopDecl::Level(_)
                | TopDecl::SecParam { .. }
                | TopDecl::TypeAlias { .. }
                | TopDecl::Struct { .. }
                | TopDecl::Enum { .. }
                | TopDecl::Sketch { .. }
                | TopDecl::Refine { .. } => {}
            }
        }
    }

    fn scan_import(
        &mut self,
        imp: &ImportItem,
        span: Span,
        allowed: bool,
        proto_name: Option<&str>,
    ) {
        let joined = imp.path.join(".");
        let is_classical = imp.path.len() >= 2 && imp.path[0] == "std" && imp.path[1] == "classical";
        let is_legacy = imp.path.len() >= 2 && imp.path[0] == "std" && imp.path[1] == "legacy";

        if !imp.group.is_empty() {
            let mut matched_any = false;
            for sym in &imp.group {
                if let Some(info) = lookup_weak_or_broken_primitive(sym) {
                    matched_any = true;
                    self.record_usage(
                        info,
                        span,
                        format!("import `{joined}.{sym}`"),
                        proto_name,
                        true,
                        allowed,
                    );
                }
            }
            if !matched_any && (is_classical || is_legacy) {
                let info = if is_classical {
                    &CLASSICAL_NAMESPACE_INFO
                } else {
                    &LEGACY_NAMESPACE_INFO
                };
                self.record_usage(info, span, format!("import `{joined}.{{...}}`"), proto_name, true, allowed);
            }
            return;
        }

        if let Some(last) = imp.path.last() {
            if let Some(info) = lookup_weak_or_broken_primitive(last) {
                self.record_usage(info, span, format!("import `{joined}`"), proto_name, true, allowed);
                return;
            }
        }

        if is_classical {
            self.record_usage(
                &CLASSICAL_NAMESPACE_INFO,
                span,
                format!("import `{joined}`"),
                proto_name,
                true,
                allowed,
            );
        } else if is_legacy {
            self.record_usage(
                &LEGACY_NAMESPACE_INFO,
                span,
                format!("import `{joined}`"),
                proto_name,
                true,
                allowed,
            );
        }
    }

    fn scan_headers(
        &mut self,
        headers: &TheoremHeaders,
        ctx: &str,
        proto_name: Option<&str>,
        allowed: bool,
    ) {
        for r in &headers.requires {
            self.scan_expr(&r.node, r.span, ctx, proto_name, allowed);
        }
        for a in &headers.assuming {
            self.scan_expr(&a.node, a.span, ctx, proto_name, allowed);
        }
        if let Some(c) = &headers.claim {
            self.scan_expr(&c.node, c.span, ctx, proto_name, allowed);
        }
        if let Some(b) = &headers.bound {
            self.scan_expr(&b.node, b.span, ctx, proto_name, allowed);
        }
    }

    fn scan_proof(
        &mut self,
        proof: &[Spanned<ProofItem>],
        ctx: &str,
        proto_name: Option<&str>,
        allowed: bool,
    ) {
        for item in proof {
            match &item.node {
                ProofItem::Case { body, .. } => self.scan_proof(body, ctx, proto_name, allowed),
                ProofItem::Game { patches, body, .. } => {
                    for p in patches {
                        match &p.node {
                            GamePatch::Replace { target, replacement } => {
                                self.scan_expr(&target.node, target.span, ctx, proto_name, allowed);
                                self.scan_expr(&replacement.node, replacement.span, ctx, proto_name, allowed);
                            }
                            GamePatch::OnHandler { body, .. } => {
                                self.scan_stmts(body, ctx, proto_name, allowed);
                            }
                            GamePatch::Stmt(s) => self.scan_stmt(s, p.span, ctx, proto_name, allowed),
                        }
                    }
                    self.scan_stmts(body, ctx, proto_name, allowed);
                }
                ProofItem::Stmt(s) => self.scan_stmt(s, item.span, ctx, proto_name, allowed),
                _ => {}
            }
        }
    }

    fn scan_proto_stmts(
        &mut self,
        stmts: &[Spanned<ProtoStmt>],
        ctx: &str,
        proto_name: Option<&str>,
        allowed: bool,
    ) {
        for item in stmts {
            match &item.node {
                ProtoStmt::State(fields) => {
                    for (_, e) in fields {
                        self.scan_expr(&e.node, e.span, ctx, proto_name, allowed);
                    }
                }
                ProtoStmt::ManualRound { body, .. }
                | ProtoStmt::LoopRound { body, .. }
                | ProtoStmt::Phase { body, .. } => {
                    self.scan_proto_stmts(body, ctx, proto_name, allowed);
                }
                ProtoStmt::PartyBlock { body, .. } | ProtoStmt::OnHandler { body, .. } => {
                    self.scan_stmts(body, ctx, proto_name, allowed);
                }
                ProtoStmt::SendArrow { msg, .. } => {
                    self.scan_expr(&msg.node, msg.span, ctx, proto_name, allowed);
                }
                ProtoStmt::Stmt(s) => self.scan_stmt(s, item.span, ctx, proto_name, allowed),
            }
        }
    }

    fn scan_stmts(
        &mut self,
        stmts: &[Spanned<Stmt>],
        ctx: &str,
        proto_name: Option<&str>,
        allowed: bool,
    ) {
        for s in stmts {
            self.scan_stmt(&s.node, s.span, ctx, proto_name, allowed);
        }
    }

    fn scan_stmt(
        &mut self,
        stmt: &Stmt,
        _span: Span,
        ctx: &str,
        proto_name: Option<&str>,
        allowed: bool,
    ) {
        match stmt {
            Stmt::Assign { value, .. } => self.scan_expr(&value.node, value.span, ctx, proto_name, allowed),
            Stmt::Sample { dist, .. } => self.scan_expr(&dist.node, dist.span, ctx, proto_name, allowed),
            Stmt::Recv { source, .. } => self.scan_expr(&source.node, source.span, ctx, proto_name, allowed),
            Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
                self.scan_expr(&cond.node, cond.span, ctx, proto_name, allowed);
            }
            Stmt::Print(xs) | Stmt::Log(xs) => {
                for x in xs {
                    self.scan_expr(&x.node, x.span, ctx, proto_name, allowed);
                }
            }
            Stmt::Output(e) | Stmt::Yield(e) | Stmt::Expr(e) => {
                self.scan_expr(&e.node, e.span, ctx, proto_name, allowed);
            }
            Stmt::Deliver { msg, .. } | Stmt::Send { msg, .. } => {
                self.scan_expr(&msg.node, msg.span, ctx, proto_name, allowed);
            }
            Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => {
                self.scan_expr(&e.node, e.span, ctx, proto_name, allowed);
            }
            Stmt::For { iter, body, .. } => {
                self.scan_expr(&iter.node, iter.span, ctx, proto_name, allowed);
                self.scan_stmts(body, ctx, proto_name, allowed);
            }
            Stmt::While { cond, body, .. } => {
                self.scan_expr(&cond.node, cond.span, ctx, proto_name, allowed);
                self.scan_stmts(body, ctx, proto_name, allowed);
            }
            Stmt::Loop { body } => self.scan_stmts(body, ctx, proto_name, allowed),
            Stmt::If { cond, then_branch, else_branch } => {
                self.scan_expr(&cond.node, cond.span, ctx, proto_name, allowed);
                self.scan_stmts(then_branch, ctx, proto_name, allowed);
                if let Some(eb) = else_branch {
                    self.scan_stmts(eb, ctx, proto_name, allowed);
                }
            }
            Stmt::Match { scrutinee, arms } => {
                self.scan_expr(&scrutinee.node, scrutinee.span, ctx, proto_name, allowed);
                for (_, body) in arms {
                    self.scan_stmts(body, ctx, proto_name, allowed);
                }
            }
            _ => {}
        }
    }

    fn scan_expr(
        &mut self,
        expr: &Expr,
        span: Span,
        ctx: &str,
        proto_name: Option<&str>,
        allowed: bool,
    ) {
        match expr {
            Expr::Ident(name) => {
                let resolved = self.canonical_path(&[name.clone()]);
                let candidate = resolved
                    .last()
                    .cloned()
                    .unwrap_or_else(|| name.clone());
                if !self.shadowed_schemes.contains(name)
                    && !self.shadowed_schemes.contains(&candidate)
                {
                    if let Some(info) = lookup_weak_or_broken_primitive(&candidate) {
                        self.record_usage(info, span, ctx.to_string(), proto_name, false, allowed);
                    }
                }
            }
            Expr::Field { base, field } => {
                let resolved = expr_dotted_segments(expr)
                    .map(|segs| self.canonical_path(&segs));
                let target_name = resolved
                    .as_ref()
                    .and_then(|p| p.last().cloned())
                    .unwrap_or_else(|| field.clone());
                if !self.shadowed_schemes.contains(field)
                    && !self.shadowed_schemes.contains(&target_name)
                {
                    if let Some(info) = lookup_weak_or_broken_primitive(&target_name) {
                        self.record_usage(info, span, ctx.to_string(), proto_name, false, allowed);
                    }
                }
                self.scan_expr(&base.node, base.span, ctx, proto_name, allowed);
            }
            Expr::Call { callee, using, args } => {
                self.scan_expr(&callee.node, callee.span, ctx, proto_name, allowed);
                for (_, e) in using {
                    self.scan_expr(&e.node, e.span, ctx, proto_name, allowed);
                }
                for a in args {
                    self.scan_expr(&a.value.node, a.value.span, ctx, proto_name, allowed);
                }
            }
            Expr::Unary { expr, .. }
            | Expr::InlineSample(expr)
            | Expr::Card(expr)
            | Expr::Prob(expr) => {
                self.scan_expr(&expr.node, expr.span, ctx, proto_name, allowed);
            }
            Expr::Binary { lhs, rhs, .. } => {
                self.scan_expr(&lhs.node, lhs.span, ctx, proto_name, allowed);
                self.scan_expr(&rhs.node, rhs.span, ctx, proto_name, allowed);
            }
            Expr::Index { base, index } => {
                if let Some(base_segs) = expr_dotted_segments(&base.node) {
                    let canonical_base = self.std_namespace_path(&base_segs);
                    if canonical_base.first().map(String::as_str) == Some("std") {
                        if let Some(key) = static_string_index(&index.node) {
                            let full = format!("{}.{}", canonical_base.join("."), key);
                            if let Some(info) = lookup_weak_or_broken_primitive(&full) {
                                self.record_usage(
                                    info,
                                    span,
                                    format!("{ctx} via indexed `{full}`"),
                                    proto_name,
                                    false,
                                    allowed,
                                );
                            }
                        } else if canonical_base.len() >= 2
                            && canonical_base[0] == "std"
                            && matches!(canonical_base[1].as_str(), "legacy" | "classical")
                        {
                            // Dynamic key into a broken stdlib namespace is rejected fail-closed.
                            let ns = canonical_base.join(".");
                            let info = if canonical_base[1] == "classical" {
                                &CLASSICAL_NAMESPACE_INFO
                            } else {
                                &LEGACY_NAMESPACE_INFO
                            };
                            self.record_usage(
                                info,
                                index.span,
                                format!("dynamic non-static key indexing `{ns}` in {ctx}"),
                                proto_name,
                                false,
                                allowed,
                            );
                        }
                    }
                }
                self.scan_expr(&base.node, base.span, ctx, proto_name, allowed);
                self.scan_expr(&index.node, index.span, ctx, proto_name, allowed);
            }
            Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
                for x in xs {
                    self.scan_expr(&x.node, x.span, ctx, proto_name, allowed);
                }
            }
            Expr::Map(pairs) => {
                for (k, v) in pairs {
                    self.scan_expr(&k.node, k.span, ctx, proto_name, allowed);
                    self.scan_expr(&v.node, v.span, ctx, proto_name, allowed);
                }
            }
            Expr::ListComp { elem, iter, filter, .. }
            | Expr::SetComp { elem, iter, filter, .. } => {
                self.scan_expr(&elem.node, elem.span, ctx, proto_name, allowed);
                self.scan_expr(&iter.node, iter.span, ctx, proto_name, allowed);
                if let Some(f) = filter {
                    self.scan_expr(&f.node, f.span, ctx, proto_name, allowed);
                }
            }
            Expr::Lambda { body: LambdaBody::Expr(e), .. } => {
                self.scan_expr(&e.node, e.span, ctx, proto_name, allowed);
            }
            Expr::Lambda { body: LambdaBody::Block(stmts), .. } => {
                self.scan_stmts(stmts, ctx, proto_name, allowed);
            }
            Expr::IfExpr { cond, then_expr, else_expr } => {
                self.scan_expr(&cond.node, cond.span, ctx, proto_name, allowed);
                self.scan_expr(&then_expr.node, then_expr.span, ctx, proto_name, allowed);
                self.scan_expr(&else_expr.node, else_expr.span, ctx, proto_name, allowed);
            }
            Expr::Realizes { proto, func } => {
                self.scan_expr(&proto.node, proto.span, ctx, proto_name, allowed);
                self.scan_expr(&func.node, func.span, ctx, proto_name, allowed);
            }
            Expr::Indiff {
                construction,
                ideal,
                simulator,
            } => {
                self.scan_expr(&construction.node, construction.span, ctx, proto_name, allowed);
                self.scan_expr(&ideal.node, ideal.span, ctx, proto_name, allowed);
                if let Some(sim) = simulator {
                    self.scan_expr(&sim.node, sim.span, ctx, proto_name, allowed);
                }
            }
            _ => {}
        }
    }
}

use proofoven_syntax::*;
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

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
        runtime_backed: false,
        perf_tier: 1,
    },
    PrimitiveInfo {
        name: "AES_GCM",
        category: "Authenticated Encryption (AEAD)",
        status: PrimitiveStatus::Recommended,
        classical_bits: "128–256 bits (96-bit nonce)",
        quantum_bits: "64–128 bits (Grover)",
        known_attacks: "Catastrophic GHASH forgery & keystream reuse if a nonce is ever reused",
        replacement: "None (NIST SP 800-38D; use AES_GCM_SIV or XChaCha20Poly1305 for nonce-misuse resistance)",
        broken_assumption: "",
        kind: PrimitiveKind::Aead,
        caps: &[
            CapTag::Aead,
            CapTag::PqSafe,
            CapTag::ConstantTime,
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
        constant_time: true,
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
        replacement: "None (IETF RFC 8439; prefer ChaCha20Poly1305 for AEAD)",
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
        name: "ChaCha20Poly1305",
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
        runtime_backed: false,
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
        runtime_backed: false,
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
        quantum_bits: "~56 bits (Grover)",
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
        quantum_bits_num: 56,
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

/// Look up security metadata for any known stdlib primitive (modern, legacy, or broken).
pub fn lookup_primitive(name: &str) -> Option<&'static PrimitiveInfo> {
    let canonical = match name {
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
    };
    STDLIB_PRIMITIVES.iter().find(|p| p.name == canonical)
}

/// Exact lookup for broken or legacy primitives targeted by compiler lints and `oven bake`.
pub fn lookup_weak_or_broken_primitive(name: &str) -> Option<&'static PrimitiveInfo> {
    let canonical = match name {
        "3DES" => "TripleDES",
        "2DES" | "Double_DES" | "DES2" => "DoubleDES",
        "Rail_Fence" => "RailFence",
        "CBC-MAC" => "CBC_MAC",
        other => other,
    };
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
    let mut findings = Vec::new();
    let mut ctx = ScanCtx {
        file_allowed,
        any_decl_allowed: false,
        any_decl_unallowed_for_prim: BTreeSet::new(),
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

struct ScanCtx<'a> {
    file_allowed: bool,
    any_decl_allowed: bool,
    any_decl_unallowed_for_prim: BTreeSet<&'static str>,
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
            is_import,
            allowed_by_attr: allowed,
        });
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
                | TopDecl::Scheme { attrs, body, .. }
                | TopDecl::Impl { attrs, body, .. } => {
                    let allow = inherited_allow || has_allow_legacy_attr(attrs);
                    if allow && !self.file_allowed {
                        self.any_decl_allowed = true;
                    }
                    self.scan_top_decls(body, allow, proto_name);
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
                    self.scan_stmts(body, &ctx_lbl, proto_name, allow);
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
                TopDecl::Const { name, value, .. } => {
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
                if let Some(info) = lookup_weak_or_broken_primitive(name) {
                    self.record_usage(info, span, ctx.to_string(), proto_name, false, allowed);
                }
            }
            Expr::Field { base, field } => {
                if let Some(info) = lookup_weak_or_broken_primitive(field) {
                    self.record_usage(info, span, ctx.to_string(), proto_name, false, allowed);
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

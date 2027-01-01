use std::collections::BTreeSet;

use serde::Serialize;

use crate::primitives::{CapTag, PrimitiveKind, ViewTrait};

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

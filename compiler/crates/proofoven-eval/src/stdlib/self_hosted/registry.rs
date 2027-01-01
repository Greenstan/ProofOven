// ===========================================================================
// Embedded `.oven` Standard Library Sources (100% Keyboard ASCII, wasm32-clean)
// ===========================================================================

pub const SRC_HMAC_SHA256: &str = include_str!("../../../stdlib/hmac_sha256.oven");
pub const SRC_AES_MODES: &str = include_str!("../../../stdlib/aes_modes.oven");
pub const SRC_SHAMIR: &str = include_str!("../../../stdlib/shamir.oven");
pub const SRC_ELGAMAL: &str = include_str!("../../../stdlib/elgamal.oven");
pub const SRC_RABIN_GM_PAILLIER: &str = include_str!("../../../stdlib/rabin_gm_paillier.oven");
pub const SRC_RSA_PADDING: &str = include_str!("../../../stdlib/rsa_padding.oven");
pub const SRC_FRONTIER_MODES: &str = include_str!("../../../stdlib/frontier_modes.oven");
pub const SRC_PROTOCOLS: &str = include_str!("../../../stdlib/protocols.oven");
pub const SRC_FRONTIER_ADV: &str = include_str!("../../../stdlib/frontier_advanced.oven");
pub const SRC_ZK_HELPERS: &str = include_str!("../../../stdlib/zk_and_helpers.oven");
pub const SRC_CLASSICAL: &str = include_str!("../../../stdlib/classical.oven");
pub const SRC_LEGACY_MODES: &str = include_str!("../../../stdlib/legacy_modes.oven");
pub const SRC_PQ_TLP: &str = include_str!("../../../stdlib/pq_tlp.oven");

pub(super) const MOD_HMAC: usize = 0;
pub(super) const MOD_AES_MODES: usize = 1;
pub(super) const MOD_SHAMIR: usize = 2;
pub(super) const MOD_ELGAMAL: usize = 3;
pub(super) const MOD_RABIN_GM_PAILLIER: usize = 4;
pub(super) const MOD_RSA_PADDING: usize = 5;
pub(super) const MOD_FRONTIER_MODES: usize = 6;
pub(super) const MOD_FRONTIER_ADV: usize = 8;
pub(super) const MOD_ZK_HELPERS: usize = 9;
pub(super) const MOD_CLASSICAL: usize = 10;
pub(super) const MOD_LEGACY_MODES: usize = 11;
pub(super) const MOD_PQ_TLP: usize = 12;
pub(super) const NUM_MODULES: usize = 13;

/// Metadata describing an embedded Layer-1 self-hosted `.oven` standard library module.
#[derive(Debug, Clone, Copy)]
pub struct SelfHostedModuleSpec {
    pub name: &'static str,
    pub file_name: &'static str,
    pub source: &'static str,
    pub exported_primitives: &'static [&'static str],
    pub paired_mutant: Option<&'static str>,
}

pub(super) static SELF_HOSTED_MODULES: &[SelfHostedModuleSpec] = &[
    SelfHostedModuleSpec {
        name: "hmac_sha256",
        file_name: "hmac_sha256.oven",
        source: SRC_HMAC_SHA256,
        exported_primitives: &["HMAC_SHA256"],
        paired_mutant: Some("tests/phase08/mutants/hmac_swapped_pads_mutant.oven"),
    },
    SelfHostedModuleSpec {
        name: "aes_modes",
        file_name: "aes_modes.oven",
        source: SRC_AES_MODES,
        exported_primitives: &[
            "AES_CTR.encrypt",
            "AES_CTR.decrypt",
            "AES_OFB.encrypt",
            "AES_OFB.decrypt",
            "AES_CFB.encrypt",
            "AES_CFB.decrypt",
            "AES_CMAC.mac",
            "AES_CMAC.verify",
        ],
        paired_mutant: Some("tests/phase08/mutants/aes_ctr_nonce_reuse_mutant.oven"),
    },
    SelfHostedModuleSpec {
        name: "shamir",
        file_name: "shamir.oven",
        source: SRC_SHAMIR,
        exported_primitives: &["Shamir.split", "Shamir.reconstruct"],
        paired_mutant: Some("tests/phase08/mutants/shamir_drop_degree_mutant.oven"),
    },
    SelfHostedModuleSpec {
        name: "elgamal",
        file_name: "elgamal.oven",
        source: SRC_ELGAMAL,
        exported_primitives: &["ElGamal.keygen", "ElGamal.encrypt", "ElGamal.decrypt"],
        paired_mutant: Some("tests/phase08/mutants/elgamal_drop_rerand_mutant.oven"),
    },
    SelfHostedModuleSpec {
        name: "rabin_gm_paillier",
        file_name: "rabin_gm_paillier.oven",
        source: SRC_RABIN_GM_PAILLIER,
        exported_primitives: &[
            "Rabin.keygen",
            "Rabin.eval",
            "Rabin.invert",
            "GoldwasserMicali.keygen",
            "GoldwasserMicali.encrypt",
            "GoldwasserMicali.decrypt",
            "Paillier.keygen",
            "Paillier.encrypt",
            "Paillier.decrypt",
        ],
        paired_mutant: None,
    },
    SelfHostedModuleSpec {
        name: "rsa_padding",
        file_name: "rsa_padding.oven",
        source: SRC_RSA_PADDING,
        exported_primitives: &[
            "RSA_OAEP.encrypt",
            "RSA_OAEP.decrypt",
            "RSA_PSS.sign",
            "RSA_PSS.verify",
        ],
        paired_mutant: Some("tests/phase08/mutants/rsa_unpadded_textbook_mutant.oven"),
    },
    SelfHostedModuleSpec {
        name: "frontier_modes",
        file_name: "frontier_modes.oven",
        source: SRC_FRONTIER_MODES,
        exported_primitives: &[
            "VDF.eval",
            "VDF.verify",
            "VDF.challenge_prime",
            "TLP.setup",
            "TLP.lock",
            "TLP.unlock",
            "TLP.trapdoor_unlock",
            "AdaptorSig.keygen",
            "AdaptorSig.gen_statement",
            "AdaptorSig.pre_sign",
            "AdaptorSig.pre_verify",
            "AdaptorSig.adapt",
            "AdaptorSig.verify",
            "AdaptorSig.extract",
            "BroadcastEnc.setup",
            "BroadcastEnc.keygen",
            "BroadcastEnc.encrypt",
            "BroadcastEnc.decrypt",
            "TraitorTracing.setup",
            "TraitorTracing.keygen",
            "TraitorTracing.encrypt",
            "TraitorTracing.encrypt_index",
            "TraitorTracing.decrypt",
            "TraitorTracing.trace_keys",
        ],
        paired_mutant: None,
    },
    SelfHostedModuleSpec {
        name: "protocols",
        file_name: "protocols.oven",
        source: SRC_PROTOCOLS,
        exported_primitives: &[
            "std.proto.PSI",
            "std.proto.PSI_CA",
            "std.proto.PSI_SUM",
            "std.proto.OT",
            "std.proto.NSL",
            "std.proto.TLS13",
        ],
        paired_mutant: Some("tests/phase08/mutants/psi_ca_missing_zkp_mutant.oven"),
    },
    SelfHostedModuleSpec {
        name: "frontier_advanced",
        file_name: "frontier_advanced.oven",
        source: SRC_FRONTIER_ADV,
        exported_primitives: &[
            "FROST.keygen",
            "FROST.nonce_commit",
            "FROST.sign_share",
            "FROST.aggregate",
            "FROST.verify",
            "IPFE.setup",
            "IPFE.keygen",
            "IPFE.encrypt",
            "IPFE.decrypt",
            "ABE.setup",
            "ABE.keygen",
            "ABE.encrypt",
            "ABE.decrypt",
            "PuncturedPRF.keygen",
            "PuncturedPRF.eval",
            "PuncturedPRF.puncture",
            "PuncturedPRF.eval_punctured",
            "iO.obfuscate",
            "iO.eval",
            "iO.check_equiv",
            "iO.sw_pke_keygen",
            "iO.sw_pke_encrypt",
            "iO.sw_pke_decrypt",
            "PathORAM.init",
            "PathORAM.access",
        ],
        paired_mutant: None,
    },
    SelfHostedModuleSpec {
        name: "zk_and_helpers",
        file_name: "zk_and_helpers.oven",
        source: SRC_ZK_HELPERS,
        exported_primitives: &[
            "ZKP.prove",
            "ZKP.sim_prove",
            "ZKP.verify",
            "SigmaBullets.prove",
            "SigmaBullets.verify",
            "SigmaBullets.pedersen_commit",
            "SigmaBullets.prove_ipa",
            "SigmaBullets.verify_ipa",
            "merkle_root",
            "goldreich_levin_bit",
        ],
        paired_mutant: None,
    },
    SelfHostedModuleSpec {
        name: "classical",
        file_name: "classical.oven",
        source: SRC_CLASSICAL,
        exported_primitives: &[
            "std.classical.Caesar.encrypt",
            "std.classical.Caesar.decrypt",
            "std.classical.Vigenere.encrypt",
            "std.classical.Vigenere.decrypt",
            "std.classical.Affine.encrypt",
            "std.classical.Affine.decrypt",
            "std.classical.Substitution.encrypt",
            "std.classical.Substitution.decrypt",
            "std.classical.Hill.encrypt",
            "std.classical.Hill.decrypt",
            "std.classical.OTP.encrypt",
            "std.classical.OTP.decrypt",
            "std.classical.RailFence.encrypt",
            "std.classical.RailFence.decrypt",
        ],
        paired_mutant: None,
    },
    SelfHostedModuleSpec {
        name: "legacy_modes",
        file_name: "legacy_modes.oven",
        source: SRC_LEGACY_MODES,
        exported_primitives: &[
            "std.legacy.DoubleDES.encrypt",
            "std.legacy.DoubleDES.decrypt",
            "std.legacy.TripleDES.encrypt",
            "std.legacy.TripleDES.decrypt",
            "std.legacy.AES_ECB.encrypt",
            "std.legacy.AES_ECB.decrypt",
            "std.legacy.AES_CBC_NoMAC.encrypt",
            "std.legacy.AES_CBC_NoMAC.decrypt",
            "std.legacy.CBC_MAC.mac",
            "std.legacy.TextbookRSA.encrypt",
            "std.legacy.TextbookRSA.decrypt",
        ],
        paired_mutant: None,
    },
    SelfHostedModuleSpec {
        name: "pq_tlp",
        file_name: "pq_tlp.oven",
        source: SRC_PQ_TLP,
        exported_primitives: &[
            "LatticeTLP.setup",
            "LatticeTLP.lock",
            "LatticeTLP.unlock",
            "LatticeTLP.trapdoor_unlock",
        ],
        paired_mutant: None,
    },
];

/// Returns metadata and embedded sources for all Phase 8 self-hosted `.oven` stdlib modules.
pub fn list_self_hosted_modules() -> &'static [SelfHostedModuleSpec] {
    SELF_HOSTED_MODULES
}


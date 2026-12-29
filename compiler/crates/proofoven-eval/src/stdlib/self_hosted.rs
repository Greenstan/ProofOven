#![forbid(unsafe_code)]

//! Phase 8: Embedded Self-Hosted `.oven` Standard Library (Layer 1)
//!
//! 2-Layer Hybrid Architecture:
//! - **Layer 0 (Rust kernels):** `P256`, `Ristretto255`, `BLS12_381`, `MLKEM`, `AES128` block,
//!   `ChaCha20` core, `SHA256`/`SHA3_256`/`BLAKE3`/`Poseidon2`/`Ascon`, `SPECK`,
//!   `mod_pow`/`egcd`/`crt`/`is_prime`/`poly_eval`/`lagrange_interp`/`xor_bytes`/`to_bytes_be`/`from_bytes_be`.
//! - **Layer 1 (Embedded `.oven` stdlib modules in `compiler/crates/proofoven-eval/stdlib/*.oven`):**
//!   1. `hmac_sha256.oven`: `HMAC_SHA256`
//!   2. `aes_modes.oven`: `AES_CTR`, `AES_OFB`, `AES_CFB`, `AES_CMAC`
//!   3. `shamir.oven`: `Shamir.{split, reconstruct}`
//!   4. `elgamal.oven`: `ElGamal.{keygen, encrypt, decrypt}`
//!   5. `rabin_gm_paillier.oven`: `Rabin.{keygen, eval, invert}`, `GoldwasserMicali.{keygen, encrypt, decrypt}`, `Paillier.{keygen, encrypt, decrypt}`
//!   6. `rsa_padding.oven`: `RSA_OAEP.{encrypt, decrypt}`, `RSA_PSS.{sign, verify}`
//!   7. `frontier_modes.oven`: `VDF.{eval, verify, challenge_prime}`, `TLP.{setup, lock, unlock, trapdoor_unlock}`,
//!      `AdaptorSig.{keygen, gen_statement, pre_sign, pre_verify, adapt, verify, extract}`,
//!      `BroadcastEnc.{setup, keygen, encrypt, decrypt}`,
//!      `TraitorTracing.{setup, keygen, encrypt, encrypt_index, decrypt, trace_keys}`
//!   8. `protocols.oven`: `std.proto.{PSI, PSI_CA, PSI_SUM, OT, NSL, TLS13}`
//!   9. `frontier_advanced.oven`: `FROST`, `IPFE`, `ABE`, `PuncturedPRF`, `iO`, `PathORAM`
//!  10. `zk_and_helpers.oven`: `SigmaBullets`, `ZKP`, `merkle_root`, `goldreich_levin_bit`
//!  11. `classical.oven`: `std.classical.{Caesar, Vigenere, Affine, Substitution, Hill, OTP, RailFence}`
//!  12. `legacy_modes.oven`: `std.legacy.{DoubleDES, TripleDES, AES_ECB, AES_CBC_NoMAC, CBC_MAC, TextbookRSA}`
//!  13. `pq_tlp.oven`: `LatticeTLP.{setup, lock, unlock, trapdoor_unlock}` (Post-Quantum Ring-LWE TLP)
//!
//! Each `.oven` module is embedded via `include_str!` (zero filesystem dependency, 100% `wasm32`-clean)
//! and lazily parsed + compiled ONCE into cached VM bytecode (`OnceLock<CompiledStdModule>`).

/// Static member tables generated from the `scheme` declarations embedded in the
/// stdlib `.oven` modules (Spec 13 Step 8 / Spec 14 STD-27, STD-28).
/// Each entry maps a namespace member to its canonical Layer-1 dispatch name.
fn scheme_member_targets(
    scheme_name: &str,
    canonical_prefix: &str,
) -> &'static [(&'static str, &'static str)] {
    match (scheme_name, canonical_prefix) {
        ("ABE", "ABE") => &[
            ("setup", "ABE.setup"),
            ("keygen", "ABE.keygen"),
            ("encrypt", "ABE.encrypt"),
            ("decrypt", "ABE.decrypt"),
        ],
        ("AES_CBC_NoMAC", "std.legacy.AES_CBC_NoMAC") => &[
            ("encrypt", "std.legacy.AES_CBC_NoMAC.encrypt"),
            ("decrypt", "std.legacy.AES_CBC_NoMAC.decrypt"),
        ],
        ("AES_CFB", "AES_CFB") => &[
            ("encrypt", "AES_CFB.encrypt"),
            ("decrypt", "AES_CFB.decrypt"),
        ],
        ("AES_CMAC", "AES_CMAC") => &[("mac", "AES_CMAC.mac"), ("verify", "AES_CMAC.verify")],
        ("AES_CTR", "AES_CTR") => &[
            ("encrypt", "AES_CTR.encrypt"),
            ("decrypt", "AES_CTR.decrypt"),
        ],
        ("AES_ECB", "std.legacy.AES_ECB") => &[
            ("encrypt", "std.legacy.AES_ECB.encrypt"),
            ("decrypt", "std.legacy.AES_ECB.decrypt"),
        ],
        ("AES_OFB", "AES_OFB") => &[
            ("encrypt", "AES_OFB.encrypt"),
            ("decrypt", "AES_OFB.decrypt"),
        ],
        ("AdaptorSig", "AdaptorSig") => &[
            ("keygen", "AdaptorSig.keygen"),
            ("gen_statement", "AdaptorSig.keygen"),
            ("pre_sign", "AdaptorSig.pre_sign"),
            ("pre_verify", "AdaptorSig.pre_verify"),
            ("adapt", "AdaptorSig.adapt"),
            ("verify", "AdaptorSig.verify"),
            ("extract", "AdaptorSig.extract"),
        ],
        ("Affine", "std.classical.Affine") => &[
            ("encrypt", "std.classical.Affine.encrypt"),
            ("decrypt", "std.classical.Affine.decrypt"),
        ],
        ("BroadcastEnc", "BroadcastEnc") => &[
            ("setup", "BroadcastEnc.setup"),
            ("keygen", "BroadcastEnc.keygen"),
            ("encrypt", "BroadcastEnc.encrypt"),
            ("decrypt", "BroadcastEnc.decrypt"),
        ],
        ("CBC_MAC", "std.legacy.CBC_MAC") => &[("mac", "std.legacy.CBC_MAC.mac")],
        ("Caesar", "std.classical.Caesar") => &[
            ("encrypt", "std.classical.Caesar.encrypt"),
            ("decrypt", "std.classical.Caesar.decrypt"),
        ],
        ("DoubleDES", "std.legacy.DoubleDES") => &[
            ("encrypt", "std.legacy.DoubleDES.encrypt"),
            ("decrypt", "std.legacy.DoubleDES.decrypt"),
        ],
        ("ElGamal", "ElGamal") => &[
            ("keygen", "ElGamal.keygen"),
            ("encrypt", "ElGamal.encrypt"),
            ("decrypt", "ElGamal.decrypt"),
        ],
        ("FROST", "FROST") => &[
            ("keygen", "FROST.keygen"),
            ("nonce_commit", "FROST.nonce_commit"),
            ("sign_share", "FROST.sign_share"),
            ("aggregate", "FROST.aggregate"),
            ("verify", "FROST.verify"),
        ],
        ("GoldwasserMicali", "GoldwasserMicali") => &[
            ("keygen", "GoldwasserMicali.keygen"),
            ("encrypt", "GoldwasserMicali.encrypt"),
            ("decrypt", "GoldwasserMicali.decrypt"),
        ],
        ("HMAC_SHA256", "HMAC_SHA256") => &[("mac", "HMAC_SHA256.mac")],
        ("Hill", "std.classical.Hill") => &[
            ("encrypt", "std.classical.Hill.encrypt"),
            ("decrypt", "std.classical.Hill.decrypt"),
        ],
        ("IPFE", "IPFE") => &[
            ("setup", "IPFE.setup"),
            ("keygen", "IPFE.keygen"),
            ("encrypt", "IPFE.encrypt"),
            ("decrypt", "IPFE.decrypt"),
        ],
        ("LatticeTLP", "LatticeTLP") => &[
            ("setup", "LatticeTLP.setup"),
            ("lock", "LatticeTLP.lock"),
            ("unlock", "LatticeTLP.unlock"),
            ("trapdoor_unlock", "LatticeTLP.trapdoor_unlock"),
        ],
        ("OTP", "std.classical.OTP") => &[
            ("keygen", "std.classical.OTP.keygen"),
            ("encrypt", "std.classical.OTP.encrypt"),
            ("decrypt", "std.classical.OTP.decrypt"),
        ],
        ("Paillier", "Paillier") => &[
            ("keygen", "Paillier.keygen"),
            ("encrypt", "Paillier.encrypt"),
            ("decrypt", "Paillier.decrypt"),
        ],
        ("PathORAM", "PathORAM") => &[("init", "PathORAM.init"), ("access", "PathORAM.access")],
        ("PuncturedPRF", "PuncturedPRF") => &[
            ("keygen", "PuncturedPRF.keygen"),
            ("eval", "PuncturedPRF.eval"),
            ("puncture", "PuncturedPRF.puncture"),
            ("eval_punctured", "PuncturedPRF.eval_punctured"),
        ],
        ("RSA_OAEP", "RSA_OAEP") => &[
            ("keygen", "RSA_OAEP.keygen"),
            ("encrypt", "RSA_OAEP.encrypt"),
            ("decrypt", "RSA_OAEP.decrypt"),
        ],
        ("RSA_PSS", "RSA_PSS") => &[
            ("keygen", "RSA_PSS.keygen"),
            ("sign", "RSA_PSS.sign"),
            ("verify", "RSA_PSS.verify"),
        ],
        ("Rabin", "Rabin") => &[
            ("keygen", "Rabin.keygen"),
            ("eval", "Rabin.eval"),
            ("invert", "Rabin.invert"),
        ],
        ("RailFence", "std.classical.RailFence") => &[
            ("encrypt", "std.classical.RailFence.encrypt"),
            ("decrypt", "std.classical.RailFence.decrypt"),
        ],
        ("Shamir", "Shamir") => &[
            ("split", "Shamir.split"),
            ("reconstruct", "Shamir.reconstruct"),
        ],
        ("SigmaBullets", "SigmaBullets") => &[
            ("prove", "SigmaBullets.prove"),
            ("verify", "SigmaBullets.verify"),
            ("pedersen_commit", "SigmaBullets.pedersen_commit"),
            ("prove_ipa", "SigmaBullets.prove_ipa"),
            ("verify_ipa", "SigmaBullets.verify_ipa"),
        ],
        ("Substitution", "std.classical.Substitution") => &[
            ("encrypt", "std.classical.Substitution.encrypt"),
            ("decrypt", "std.classical.Substitution.decrypt"),
        ],
        ("TLP", "TLP") => &[
            ("setup", "TLP.setup"),
            ("lock", "TLP.lock"),
            ("unlock", "TLP.unlock"),
            ("trapdoor_unlock", "TLP.trapdoor_unlock"),
        ],
        ("TextbookRSA", "std.legacy.TextbookRSA") => &[
            ("encrypt", "std.legacy.TextbookRSA.encrypt"),
            ("decrypt", "std.legacy.TextbookRSA.decrypt"),
        ],
        ("TraitorTracing", "TraitorTracing") => &[
            ("setup", "TraitorTracing.setup"),
            ("keygen", "TraitorTracing.keygen"),
            ("encrypt", "TraitorTracing.encrypt"),
            ("encrypt_index", "TraitorTracing.encrypt_index"),
            ("decrypt", "TraitorTracing.decrypt"),
            ("trace_keys", "TraitorTracing.trace_keys"),
        ],
        ("TripleDES", "std.legacy.TripleDES") => &[
            ("encrypt", "std.legacy.TripleDES.encrypt"),
            ("decrypt", "std.legacy.TripleDES.decrypt"),
        ],
        ("VDF", "VDF") => &[
            ("eval", "VDF.eval"),
            ("verify", "VDF.verify"),
            ("challenge_prime", "VDF.challenge_prime"),
        ],
        ("Vigenere", "std.classical.Vigenere") => &[
            ("encrypt", "std.classical.Vigenere.encrypt"),
            ("decrypt", "std.classical.Vigenere.decrypt"),
        ],
        ("ZKP", "ZKP") => &[
            ("prove", "SigmaBullets.prove"),
            ("verify", "ZKP.verify"),
            ("pedersen_commit", "SigmaBullets.pedersen_commit"),
            ("prove_ipa", "SigmaBullets.prove_ipa"),
            ("verify_ipa", "SigmaBullets.verify_ipa"),
        ],
        ("iO", "iO") => &[
            ("obfuscate", "iO.obfuscate"),
            ("eval", "iO.eval"),
            ("check_equiv", "iO.check_equiv"),
            ("sw_pke_keygen", "iO.sw_pke_keygen"),
            ("sw_pke_encrypt", "iO.sw_pke_encrypt"),
            ("sw_pke_decrypt", "iO.sw_pke_decrypt"),
        ],
        _ => &[],
    }
}

fn generated_scheme_namespace(
    tag: &str,
    scheme_name: &str,
    canonical_prefix: &str,
    extras: Vec<(&str, Value)>,
) -> Value {
    let mut members: BTreeMap<String, Value> = BTreeMap::new();
    for (name, target) in scheme_member_targets(scheme_name, canonical_prefix) {
        members.insert((*name).to_string(), make_layer1_fn(target));
    }
    for (k, v) in extras {
        members.insert(k.to_string(), v);
    }
    members.insert("__type".to_string(), Value::Str("Namespace".to_string()));
    members.insert("__name".to_string(), Value::Str(tag.to_string()));
    Value::Map(members)
}

use crate::eval::{EvalSession, FnDef};
use crate::stdlib::crypto::{self, EdPoint};
use crate::stdlib::math::{mod_inv_big, mod_norm};
use crate::stdlib::{
    bigint_to_value, default_field_prime, make_builtin_fn, make_namespace, value_key_string,
    value_to_bigint, value_to_bytes_compact, values_equal,
};
use crate::value::{EvalOptions, Value};
use crate::vm::BytecodeChunk;
use ark_bls12_381::Bls12_381;
use ark_ec::pairing::Pairing;
use num_bigint::{BigInt, Sign};
use num_traits::{One, ToPrimitive, Zero};
use rand::RngCore;
use sha2::{Digest, Sha256};
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::{Arc, OnceLock};

// ===========================================================================
// Embedded `.oven` Standard Library Sources (100% Keyboard ASCII, wasm32-clean)
// ===========================================================================

pub const SRC_HMAC_SHA256: &str = include_str!("../../stdlib/hmac_sha256.oven");
pub const SRC_AES_MODES: &str = include_str!("../../stdlib/aes_modes.oven");
pub const SRC_SHAMIR: &str = include_str!("../../stdlib/shamir.oven");
pub const SRC_ELGAMAL: &str = include_str!("../../stdlib/elgamal.oven");
pub const SRC_RABIN_GM_PAILLIER: &str = include_str!("../../stdlib/rabin_gm_paillier.oven");
pub const SRC_RSA_PADDING: &str = include_str!("../../stdlib/rsa_padding.oven");
pub const SRC_FRONTIER_MODES: &str = include_str!("../../stdlib/frontier_modes.oven");
pub const SRC_PROTOCOLS: &str = include_str!("../../stdlib/protocols.oven");
pub const SRC_FRONTIER_ADV: &str = include_str!("../../stdlib/frontier_advanced.oven");
pub const SRC_ZK_HELPERS: &str = include_str!("../../stdlib/zk_and_helpers.oven");
pub const SRC_CLASSICAL: &str = include_str!("../../stdlib/classical.oven");
pub const SRC_LEGACY_MODES: &str = include_str!("../../stdlib/legacy_modes.oven");
pub const SRC_PQ_TLP: &str = include_str!("../../stdlib/pq_tlp.oven");

const MOD_HMAC: usize = 0;
const MOD_AES_MODES: usize = 1;
const MOD_SHAMIR: usize = 2;
const MOD_ELGAMAL: usize = 3;
const MOD_RABIN_GM_PAILLIER: usize = 4;
const MOD_RSA_PADDING: usize = 5;
const MOD_FRONTIER_MODES: usize = 6;
const MOD_FRONTIER_ADV: usize = 8;
const MOD_ZK_HELPERS: usize = 9;
const MOD_CLASSICAL: usize = 10;
const MOD_LEGACY_MODES: usize = 11;
const MOD_PQ_TLP: usize = 12;
const NUM_MODULES: usize = 13;

/// Metadata describing an embedded Layer-1 self-hosted `.oven` standard library module.
#[derive(Debug, Clone, Copy)]
pub struct SelfHostedModuleSpec {
    pub name: &'static str,
    pub file_name: &'static str,
    pub source: &'static str,
    pub exported_primitives: &'static [&'static str],
    pub paired_mutant: Option<&'static str>,
}

static SELF_HOSTED_MODULES: &[SelfHostedModuleSpec] = &[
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

// ===========================================================================
// Dual-Path Verification Toggle (`SelfHosted` vs. `RustReference`)
// ===========================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SelfHostedMode {
    /// Execute migrated Layer-1 primitives via embedded `.oven` stdlib modules (default).
    SelfHosted,
    /// Execute the exact prior Layer-0 Rust implementations for 1-to-1 differential parity testing.
    RustReference,
}

thread_local! {
    static ACTIVE_MODE: Cell<SelfHostedMode> = const { Cell::new(SelfHostedMode::SelfHosted) };
}

#[inline]
pub fn current_mode() -> SelfHostedMode {
    ACTIVE_MODE.with(Cell::get)
}

pub fn set_mode(mode: SelfHostedMode) {
    ACTIVE_MODE.with(|c| c.set(mode));
}

/// Run closure `f` under the specified `SelfHostedMode`, restoring the previous mode on exit/unwind.
pub fn with_mode<T>(mode: SelfHostedMode, f: impl FnOnce() -> T) -> T {
    struct ModeGuard(SelfHostedMode);
    impl Drop for ModeGuard {
        fn drop(&mut self) {
            ACTIVE_MODE.with(|c| c.set(self.0));
        }
    }
    let prev = current_mode();
    set_mode(mode);
    let _guard = ModeGuard(prev);
    f()
}

// ===========================================================================
// Lazy Per-Module `OnceLock<CompiledStdModule>` + Thread-Local Session Pool
// ===========================================================================

struct CompiledStdModule {
    fns: BTreeMap<String, FnDef>,
    vm_fn_ids: BTreeMap<String, usize>,
    vm_chunks: Arc<Vec<Option<Arc<BytecodeChunk>>>>,
    root_scope: BTreeMap<String, Value>,
}

const L0_HELPER_NAMES: &[&str] = &[
    "__l0_rand_bytes",
    "__l0_fail",
    "__l0_zero_bytes",
    "__l0_to_bytes",
    "__l0_to_bytes_compact",
    "__l0_bit_len",
    "__l0_bigint_be",
    "__l0_set_byte",
    "__l0_ct_eq_bytes",
    "__l0_ec_is_point",
    "__l0_ec_curve",
    "__l0_ec_bytes",
    "__l0_ec_batch_mul_base",
    "__l0_seq_square",
    "__l0_wesolowski_pi",
    "__l0_encode_typed_msg",
    "__l0_decode_typed_msg",
    "__l0_is_unit",
    "__l0_is_bool",
    "__l0_is_map",
    "__l0_is_list",
    "__l0_has_key",
    "__l0_empty_map",
    "__l0_map_get",
    "__l0_map_set",
    "__l0_sort_unique_ints",
    "__l0_try_sort_unique_ints",
    "__l0_unpack_adaptor_presig",
    "__l0_unpack_schnorr_sig",
    "__l0_is_str",
    "__l0_is_bytes",
    "__l0_is_tuple",
    "__l0_str_to_bytes",
    "__l0_bytes_to_str",
    "__l0_str_chars",
    "__l0_join_str",
    "__l0_value_key_string",
    "__l0_values_equal",
    "__l0_list_set",
    "__l0_map_entries",
    "__l0_try_parse_int",
    "__l0_to_bigint_le_bytes",
    "__l0_popcount_byte",
    "__l0_matrix_2x2_flat",
    "__l0_ec_ristretto_bsgs",
    "__l0_ec_batch_ipfe_enc",
    "__l0_ec_ristretto_msm",
    "__l0_ec_ed_encode",
    "__l0_ec_ed_decode_subgroup",
    "__l0_ec_hash_to_ristretto",
    "__l0_cache_get",
    "__l0_cache_set",
    "__l0_bls_multi_pairing",
    "__l0_bls_gt_bytes",
    "__l0_bls_is_g1",
    "__l0_bls_is_g2",
    "__l0_merkle_blake3_parallel",
    "__l0_des_block",
    "__l0_repeat_byte",
    "__l0_concat_bytes",
    "__l0_sha256_2",
    "__l0_ggm_chain",
    "__l0_lwe_seq_chain",
    "__l0_sw_pke_register_obf",
    "__l0_sw_pke_eval_obf",
];

/// Inject the Layer-0 internal helper builtins (`__l0_*`) into a session's root scope.
/// This is the same helper context that embedded stdlib modules use at compile time.
pub fn inject_l0_helpers(session: &mut EvalSession) {
    if let Some(root) = session.scopes.first_mut() {
        for &h in L0_HELPER_NAMES {
            root.insert(h.to_string(), make_builtin_fn(h));
        }
    }
}

impl CompiledStdModule {
    fn compile(spec: &SelfHostedModuleSpec) -> Self {
        let ast = proofoven_syntax::parse(spec.source).unwrap_or_else(|errs| {
            panic!(
                "self-hosted stdlib module '{}' failed to parse: {errs:?}",
                spec.file_name
            )
        });
        let mut s = EvalSession::new(EvalOptions::default()).with_vm(true);
        inject_l0_helpers(&mut s);
        s.load_file(&ast).unwrap_or_else(|e| {
            panic!(
                "self-hosted stdlib module '{}' failed to load: {e}",
                spec.file_name
            )
        });
        s.ensure_vm_compiled();
        let root_scope = s.scopes.first().cloned().unwrap_or_default();
        Self {
            fns: s.fns,
            vm_fn_ids: s.vm_fn_ids,
            vm_chunks: s.vm_chunks,
            root_scope,
        }
    }

    fn instantiate_session(&self) -> EvalSession {
        let mut s = EvalSession::new(EvalOptions::default()).with_vm(true);
        s.fns = self.fns.clone();
        s.vm_fn_ids = self.vm_fn_ids.clone();
        s.vm_chunks = Arc::clone(&self.vm_chunks);
        if let Some(root) = s.scopes.first_mut() {
            *root = self.root_scope.clone();
        }
        s
    }
}

static COMPILED_MODS: [OnceLock<CompiledStdModule>; NUM_MODULES] = [
    OnceLock::new(),
    OnceLock::new(),
    OnceLock::new(),
    OnceLock::new(),
    OnceLock::new(),
    OnceLock::new(),
    OnceLock::new(),
    OnceLock::new(),
    OnceLock::new(),
    OnceLock::new(),
    OnceLock::new(),
    OnceLock::new(),
    OnceLock::new(),
];

fn compiled_module(mod_idx: usize) -> &'static CompiledStdModule {
    COMPILED_MODS[mod_idx].get_or_init(|| CompiledStdModule::compile(&SELF_HOSTED_MODULES[mod_idx]))
}

thread_local! {
    static MODULE_SESSION_POOL: RefCell<[Option<EvalSession>; NUM_MODULES]> = RefCell::new([
        None, None, None, None, None, None, None, None, None, None, None, None, None
    ]);
    static PURE_MEMO_CACHE: RefCell<HashMap<Vec<u8>, Value>> = RefCell::new(HashMap::with_capacity(64));
}

/// Verify that all embedded `.oven` modules parse cleanly and every executable function compiles
/// to VM bytecode (`BytecodeChunk`). Returns total number of compiled VM functions.
pub fn verify_all_modules_vm_compiled() -> Result<usize, String> {
    let mut total_compiled = 0usize;
    for (idx, spec) in SELF_HOSTED_MODULES.iter().enumerate() {
        let m = compiled_module(idx);
        for (fname, &fn_id) in &m.vm_fn_ids {
            let chunk = m.vm_chunks.get(fn_id).and_then(|c| c.as_ref());
            if chunk.is_none() {
                return Err(format!(
                    "self-hosted stdlib module '{}' function '{}' did not compile to VM bytecode",
                    spec.file_name, fname
                ));
            }
            total_compiled += 1;
        }
    }
    Ok(total_compiled)
}

fn invoke_self_hosted_fn(
    mod_idx: usize,
    fn_name: &str,
    args: Vec<Value>,
    caller: &mut EvalSession,
) -> Result<Value, String> {
    let compiled = compiled_module(mod_idx);

    // Borrow a cached per-thread EvalSession for this module (or create one if re-entrant)
    let mut mod_session = MODULE_SESSION_POOL
        .with(|pool| pool.borrow_mut()[mod_idx].take())
        .unwrap_or_else(|| compiled.instantiate_session());

    // Share the caller's deterministic ChaCha20Rng so `--seed` runs are 100% bit-for-bit reproducible
    std::mem::swap(&mut caller.rng, &mut mod_session.rng);
    mod_session.opts.trace_into_primitives = caller.opts.trace_into_primitives;
    mod_session.vm_enabled = caller.vm_enabled;
    mod_session.step_budget_used = 0;
    mod_session.opts.max_steps = 0;
    mod_session.trace.clear();

    let result = if caller.vm_enabled {
        if let Some(&entry_id) = compiled.vm_fn_ids.get(fn_name) {
            if compiled
                .vm_chunks
                .get(entry_id)
                .and_then(|c| c.as_ref())
                .is_some()
            {
                crate::vm::exec_vm(&mut mod_session, entry_id, &args)
            } else {
                mod_session.call_fn(fn_name, args)
            }
        } else {
            mod_session.call_fn(fn_name, args)
        }
    } else {
        mod_session.call_fn(fn_name, args)
    };

    // Always restore RNG state even on error
    std::mem::swap(&mut caller.rng, &mut mod_session.rng);
    if caller.opts.trace_into_primitives && !mod_session.trace.is_empty() {
        let base_step = caller.trace.len();
        for (i, mut ev) in mod_session.trace.drain(..).enumerate() {
            ev.step = base_step + i;
            ev.round = caller.current_round;
            ev.party = caller.current_party.clone();
            caller.trace.push(ev);
        }
    }
    caller.op_count += mod_session.op_count;
    mod_session.op_count = 0;

    // Return session to pool (discard if pool already got refilled during recursion)
    MODULE_SESSION_POOL.with(|pool| {
        let slot = &mut pool.borrow_mut()[mod_idx];
        if slot.is_none() {
            *slot = Some(mod_session);
        }
    });

    result
}

// ===========================================================================
// Namespace Constructors (`self_hosted:<canonical>` prevents VM bypass!)
// ===========================================================================

#[inline]
pub fn make_layer1_fn(canonical: &str) -> Value {
    Value::BuiltinFn(format!("self_hosted:{canonical}"))
}

pub fn aes_ctr_namespace() -> Value {
    generated_scheme_namespace("AES_CTR", "AES_CTR", "AES_CTR", Vec::new())
}

pub fn aes_ofb_namespace() -> Value {
    generated_scheme_namespace("AES_OFB", "AES_OFB", "AES_OFB", Vec::new())
}

pub fn aes_cfb_namespace() -> Value {
    generated_scheme_namespace("AES_CFB", "AES_CFB", "AES_CFB", Vec::new())
}

pub fn aes_cmac_namespace() -> Value {
    generated_scheme_namespace("AES_CMAC", "AES_CMAC", "AES_CMAC", Vec::new())
}

pub fn shamir_namespace() -> Value {
    generated_scheme_namespace("Shamir", "Shamir", "Shamir", Vec::new())
}

pub fn elgamal_namespace() -> Value {
    generated_scheme_namespace(
        "ElGamal",
        "ElGamal",
        "ElGamal",
        // ThresholdExp remains in Layer 0.
        vec![("ThresholdExp", make_builtin_fn("ElGamal.ThresholdExp"))],
    )
}

pub fn rabin_namespace() -> Value {
    generated_scheme_namespace("Rabin", "Rabin", "Rabin", Vec::new())
}

pub fn goldwasser_micali_namespace() -> Value {
    generated_scheme_namespace(
        "GoldwasserMicali",
        "GoldwasserMicali",
        "GoldwasserMicali",
        Vec::new(),
    )
}

pub fn paillier_namespace() -> Value {
    generated_scheme_namespace("Paillier", "Paillier", "Paillier", Vec::new())
}

pub fn rsa_oaep_namespace() -> Value {
    generated_scheme_namespace(
        "RSA_OAEP",
        "RSA_OAEP",
        "RSA_OAEP",
        vec![("keygen", make_builtin_fn("RSA_OAEP.keygen"))],
    )
}

pub fn rsa_pss_namespace() -> Value {
    generated_scheme_namespace(
        "RSA_PSS",
        "RSA_PSS",
        "RSA_PSS",
        vec![("keygen", make_builtin_fn("RSA_PSS.keygen"))],
    )
}

pub fn vdf_namespace() -> Value {
    generated_scheme_namespace("VDF", "VDF", "VDF", Vec::new())
}

pub fn tlp_namespace() -> Value {
    generated_scheme_namespace("TLP", "TLP", "TLP", Vec::new())
}

pub fn lattice_tlp_namespace() -> Value {
    generated_scheme_namespace("LatticeTLP", "LatticeTLP", "LatticeTLP", Vec::new())
}

pub fn adaptor_sig_namespace() -> Value {
    generated_scheme_namespace("AdaptorSig", "AdaptorSig", "AdaptorSig", Vec::new())
}

pub fn broadcast_enc_namespace() -> Value {
    generated_scheme_namespace("BroadcastEnc", "BroadcastEnc", "BroadcastEnc", Vec::new())
}

pub fn traitor_tracing_namespace() -> Value {
    generated_scheme_namespace(
        "TraitorTracing",
        "TraitorTracing",
        "TraitorTracing",
        Vec::new(),
    )
}

pub fn frost_namespace() -> Value {
    generated_scheme_namespace("FROST", "FROST", "FROST", Vec::new())
}

pub fn ipfe_namespace() -> Value {
    generated_scheme_namespace("IPFE", "IPFE", "IPFE", Vec::new())
}

pub fn abe_namespace() -> Value {
    generated_scheme_namespace("ABE", "ABE", "ABE", Vec::new())
}

pub fn punctured_prf_namespace() -> Value {
    generated_scheme_namespace("PuncturedPRF", "PuncturedPRF", "PuncturedPRF", Vec::new())
}

pub fn io_namespace() -> Value {
    generated_scheme_namespace("iO", "iO", "iO", Vec::new())
}

pub fn path_oram_namespace() -> Value {
    generated_scheme_namespace("PathORAM", "PathORAM", "PathORAM", Vec::new())
}

pub fn zkp_namespace() -> Value {
    generated_scheme_namespace(
        "ZKP",
        "ZKP",
        "ZKP",
        vec![
            ("extract", make_builtin_fn("ZKP.extract")),
            ("sim_prove", make_layer1_fn("ZKP.sim_prove")),
        ],
    )
}

pub fn sigma_bullets_namespace() -> Value {
    generated_scheme_namespace(
        "SigmaBullets",
        "SigmaBullets",
        "SigmaBullets",
        vec![("Default", zkp_namespace())],
    )
}

pub fn otp_namespace() -> Value {
    generated_scheme_namespace(
        "std.sym.OTP",
        "OTP",
        "std.classical.OTP",
        Vec::new(),
    )
}

pub fn classical_namespace() -> Value {
    make_namespace(
        "std.classical",
        vec![
            (
                "Caesar",
                generated_scheme_namespace(
                    "std.classical.Caesar",
                    "Caesar",
                    "std.classical.Caesar",
                    Vec::new(),
                ),
            ),
            (
                "Vigenere",
                generated_scheme_namespace(
                    "std.classical.Vigenere",
                    "Vigenere",
                    "std.classical.Vigenere",
                    Vec::new(),
                ),
            ),
            (
                "Affine",
                generated_scheme_namespace(
                    "std.classical.Affine",
                    "Affine",
                    "std.classical.Affine",
                    Vec::new(),
                ),
            ),
            (
                "Substitution",
                generated_scheme_namespace(
                    "std.classical.Substitution",
                    "Substitution",
                    "std.classical.Substitution",
                    Vec::new(),
                ),
            ),
            (
                "Hill",
                generated_scheme_namespace(
                    "std.classical.Hill",
                    "Hill",
                    "std.classical.Hill",
                    Vec::new(),
                ),
            ),
            ("OTP", otp_namespace()),
            (
                "RailFence",
                generated_scheme_namespace(
                    "std.classical.RailFence",
                    "RailFence",
                    "std.classical.RailFence",
                    Vec::new(),
                ),
            ),
        ],
    )
}

pub fn legacy_namespace() -> Value {
    make_namespace(
        "std.legacy",
        vec![
            // Layer-0 legacy primitives (DES block, RC4, MD5, SHA1, CRC32)
            (
                "DES",
                make_namespace(
                    "std.legacy.DES",
                    vec![
                        ("encrypt", make_builtin_fn("std.legacy.DES.encrypt")),
                        ("decrypt", make_builtin_fn("std.legacy.DES.decrypt")),
                    ],
                ),
            ),
            // Layer-1 self-hosted legacy wrappers (generated from scheme declarations)
            (
                "TripleDES",
                generated_scheme_namespace(
                    "std.legacy.TripleDES",
                    "TripleDES",
                    "std.legacy.TripleDES",
                    Vec::new(),
                ),
            ),
            (
                "DoubleDES",
                generated_scheme_namespace(
                    "std.legacy.DoubleDES",
                    "DoubleDES",
                    "std.legacy.DoubleDES",
                    Vec::new(),
                ),
            ),
            (
                "RC4",
                make_namespace(
                    "std.legacy.RC4",
                    vec![
                        ("encrypt", make_builtin_fn("std.legacy.RC4.encrypt")),
                        ("decrypt", make_builtin_fn("std.legacy.RC4.decrypt")),
                    ],
                ),
            ),
            ("MD5", make_builtin_fn("std.legacy.MD5")),
            ("SHA1", make_builtin_fn("std.legacy.SHA1")),
            ("CRC32", make_builtin_fn("std.legacy.CRC32")),
            (
                "AES_ECB",
                generated_scheme_namespace(
                    "std.legacy.AES_ECB",
                    "AES_ECB",
                    "std.legacy.AES_ECB",
                    Vec::new(),
                ),
            ),
            (
                "AES_CBC_NoMAC",
                generated_scheme_namespace(
                    "std.legacy.AES_CBC_NoMAC",
                    "AES_CBC_NoMAC",
                    "std.legacy.AES_CBC_NoMAC",
                    Vec::new(),
                ),
            ),
            (
                "TextbookRSA",
                generated_scheme_namespace(
                    "std.legacy.TextbookRSA",
                    "TextbookRSA",
                    "std.legacy.TextbookRSA",
                    Vec::new(),
                ),
            ),
            (
                "CBC_MAC",
                generated_scheme_namespace(
                    "std.legacy.CBC_MAC",
                    "CBC_MAC",
                    "std.legacy.CBC_MAC",
                    Vec::new(),
                ),
            ),
        ],
    )
}

/// Self-hosted protocol templates namespace `std.proto.{PSI, PSI_CA, PSI_SUM, OT, NSL, TLS13}`.
pub fn std_proto_namespace() -> Value {
    let make_proto_entry = |name: &str, theorem: &str, assumptions: &str| {
        let mut m = BTreeMap::new();
        m.insert(
            "__type".to_string(),
            Value::Str("StdProtoTemplate".to_string()),
        );
        m.insert("name".to_string(), Value::Str(name.to_string()));
        m.insert(
            "module".to_string(),
            Value::Str("protocols.oven".to_string()),
        );
        m.insert("theorem".to_string(), Value::Str(theorem.to_string()));
        m.insert(
            "assumptions".to_string(),
            Value::Str(assumptions.to_string()),
        );
        m.insert("source".to_string(), Value::Str(SRC_PROTOCOLS.to_string()));
        Value::Map(m)
    };
    make_namespace(
        "std.proto",
        vec![
            (
                "PSI",
                make_proto_entry("PSI", "std_proto_psi_security", "DDH(G)"),
            ),
            (
                "PSI_CA",
                make_proto_entry("PSI_CA", "std_proto_psi_ca_security", "DDH(G)"),
            ),
            (
                "PSI_SUM",
                make_proto_entry("PSI_SUM", "std_proto_psi_sum_security", "DDH(G), DCR(N)"),
            ),
            (
                "OT",
                make_proto_entry("OT", "std_proto_ot_security", "CDH(G)"),
            ),
            (
                "NSL",
                make_proto_entry("NSL", "std_proto_nsl_security", "IND_CCA2(PKE)"),
            ),
            (
                "TLS13",
                make_proto_entry("TLS13", "std_proto_tls13_security", "DDH(G), PRF(SHA256)"),
            ),
        ],
    )
}

/// Returns `true` iff `canonical_name` is a migrated Layer-1 self-hosted primitive.
pub fn is_self_hosted_builtin(canonical_name: &str) -> bool {
    matches!(
        canonical_name,
        "HMAC_SHA256"
            | "AES_CTR.encrypt"
            | "AES_CTR.decrypt"
            | "AES_OFB.encrypt"
            | "AES_OFB.decrypt"
            | "AES_CFB.encrypt"
            | "AES_CFB.decrypt"
            | "AES_CMAC.mac"
            | "AES_CMAC.verify"
            | "Shamir.split"
            | "Shamir.reconstruct"
            | "ElGamal.keygen"
            | "ElGamal.encrypt"
            | "ElGamal.decrypt"
            | "Rabin.keygen"
            | "Rabin.eval"
            | "Rabin.invert"
            | "GoldwasserMicali.keygen"
            | "GoldwasserMicali.encrypt"
            | "GoldwasserMicali.decrypt"
            | "Paillier.keygen"
            | "Paillier.encrypt"
            | "Paillier.decrypt"
            | "RSA_OAEP.encrypt"
            | "RSA_OAEP.decrypt"
            | "RSA_PSS.sign"
            | "RSA_PSS.verify"
            | "VDF.eval"
            | "VDF.verify"
            | "VDF.challenge_prime"
            | "TLP.setup"
            | "TLP.lock"
            | "TLP.unlock"
            | "TLP.trapdoor_unlock"
            | "LatticeTLP.setup"
            | "LatticeTLP.lock"
            | "LatticeTLP.unlock"
            | "LatticeTLP.trapdoor_unlock"
            | "AdaptorSig.keygen"
            | "AdaptorSig.gen_statement"
            | "AdaptorSig.pre_sign"
            | "AdaptorSig.pre_verify"
            | "AdaptorSig.adapt"
            | "AdaptorSig.verify"
            | "AdaptorSig.extract"
            | "BroadcastEnc.setup"
            | "BroadcastEnc.keygen"
            | "BroadcastEnc.encrypt"
            | "BroadcastEnc.decrypt"
            | "TraitorTracing.setup"
            | "TraitorTracing.keygen"
            | "TraitorTracing.encrypt"
            | "TraitorTracing.encrypt_index"
            | "TraitorTracing.decrypt"
            | "TraitorTracing.trace_keys"
            | "FROST.keygen"
            | "FROST.nonce_commit"
            | "FROST.sign_share"
            | "FROST.aggregate"
            | "FROST.verify"
            | "IPFE.setup"
            | "IPFE.keygen"
            | "IPFE.encrypt"
            | "IPFE.decrypt"
            | "ABE.setup"
            | "ABE.keygen"
            | "ABE.encrypt"
            | "ABE.decrypt"
            | "PuncturedPRF.keygen"
            | "PuncturedPRF.eval"
            | "PuncturedPRF.puncture"
            | "PuncturedPRF.eval_punctured"
            | "iO.obfuscate"
            | "iO.eval"
            | "iO.check_equiv"
            | "iO.sw_pke_keygen"
            | "iO.sw_pke_encrypt"
            | "iO.sw_pke_decrypt"
            | "PathORAM.init"
            | "PathORAM.access"
            | "ZKP.prove"
            | "ZKP.sim_prove"
            | "ZKP.verify"
            | "SigmaBullets.prove"
            | "SigmaBullets.verify"
            | "SigmaBullets.pedersen_commit"
            | "SigmaBullets.prove_ipa"
            | "SigmaBullets.verify_ipa"
            | "merkle_root"
            | "goldreich_levin_bit"
            | "std.classical.Caesar.encrypt"
            | "std.classical.Caesar.decrypt"
            | "std.classical.Vigenere.encrypt"
            | "std.classical.Vigenere.decrypt"
            | "std.classical.Affine.encrypt"
            | "std.classical.Affine.decrypt"
            | "std.classical.Substitution.encrypt"
            | "std.classical.Substitution.decrypt"
            | "std.classical.Hill.encrypt"
            | "std.classical.Hill.decrypt"
            | "std.classical.OTP.keygen"
            | "std.classical.OTP.encrypt"
            | "std.classical.OTP.decrypt"
            | "std.classical.RailFence.encrypt"
            | "std.classical.RailFence.decrypt"
            | "std.legacy.DoubleDES.encrypt"
            | "std.legacy.DoubleDES.decrypt"
            | "std.legacy.TripleDES.encrypt"
            | "std.legacy.TripleDES.decrypt"
            | "std.legacy.AES_ECB.encrypt"
            | "std.legacy.AES_ECB.decrypt"
            | "std.legacy.AES_CBC_NoMAC.encrypt"
            | "std.legacy.AES_CBC_NoMAC.decrypt"
            | "std.legacy.CBC_MAC.mac"
            | "std.legacy.TextbookRSA.encrypt"
            | "std.legacy.TextbookRSA.decrypt"
    )
}

/// Direct dispatch to the exact prior Rust implementation (used under `SelfHostedMode::RustReference`).
pub fn call_rust_reference(
    canonical_name: &str,
    pos_args: &[Value],
    named_args: &[(String, Value)],
    session: &mut EvalSession,
) -> Option<Result<Value, String>> {
    // LatticeTLP is natively Layer-1 `.oven` from day 1 (no legacy Layer-0 Rust implementation);
    // delegate RustReference mode to the canonical Layer-1 module for parity callers.
    if canonical_name.starts_with("LatticeTLP.") {
        return call(canonical_name, pos_args, named_args, session);
    }
    if let Some(r) = crate::stdlib::crypto::call(canonical_name, pos_args, named_args, session) {
        return Some(r);
    }
    if let Some(r) =
        crate::stdlib::pk_sym_extra::call(canonical_name, pos_args, named_args, session)
    {
        return Some(r);
    }
    if let Some(r) = crate::stdlib::frontier::call(canonical_name, pos_args, named_args, session) {
        return Some(r);
    }
    if let Some(r) = crate::stdlib::math::call(canonical_name, pos_args, named_args, session) {
        return Some(r);
    }
    if let Some(r) = crate::stdlib::legacy::call(canonical_name, pos_args, named_args, session) {
        return Some(r);
    }
    None
}

// ===========================================================================
// Layer-1 Runtime Dispatch (Routes to Embedded Compiled `.oven` Modules)
// ===========================================================================

fn find_named<'a>(named_args: &'a [(String, Value)], key: &str) -> Option<&'a Value> {
    named_args.iter().find(|(k, _)| k == key).map(|(_, v)| v)
}

fn extract_rsa_pk_fields(val: &Value, fn_name: &str) -> Result<(Value, Value, Value), String> {
    let Value::Map(m) = val else {
        return Err(format!("{fn_name} expects pk Map {{ n, e, bits? }}"));
    };
    let n = value_to_bigint(
        m.get("n")
            .ok_or_else(|| format!("{fn_name}: pk missing field 'n'"))?,
    )?;
    let e = value_to_bigint(
        m.get("e")
            .ok_or_else(|| format!("{fn_name}: pk missing field 'e'"))?,
    )?;
    if n <= BigInt::one() || e <= BigInt::one() || e >= n {
        return Err(format!("{fn_name}: invalid RSA public key (n, e)"));
    }
    let n_bits = n.bits() as usize;
    let bits = match m.get("bits") {
        Some(v) => {
            let b = v.as_i128()?;
            if b <= 0 {
                return Err(format!("{fn_name}: invalid pk.bits"));
            }
            (b as usize).max(n_bits)
        }
        None => n_bits,
    };
    Ok((
        bigint_to_value(n),
        bigint_to_value(e),
        Value::Int(bits as i128),
    ))
}

fn extract_rsa_sk_fields(
    val: &Value,
    fn_name: &str,
) -> Result<(Value, Value, Value, Value, Value, Value), String> {
    let Value::Map(m) = val else {
        return Err(format!("{fn_name} expects sk Map {{ n, d, ... }}"));
    };
    let n = value_to_bigint(
        m.get("n")
            .ok_or_else(|| format!("{fn_name}: sk missing field 'n'"))?,
    )?;
    let d = value_to_bigint(
        m.get("d")
            .ok_or_else(|| format!("{fn_name}: sk missing field 'd'"))?,
    )?;
    if n <= BigInt::one() || d <= BigInt::zero() {
        return Err(format!("{fn_name}: invalid RSA secret key (n, d)"));
    }
    let n_bits = n.bits() as usize;
    let bits = match m.get("bits") {
        Some(v) => {
            let b = v.as_i128()?;
            if b <= 0 {
                return Err(format!("{fn_name}: invalid sk.bits"));
            }
            (b as usize).max(n_bits)
        }
        None => n_bits,
    };
    let (has_crt, p_val, q_val) = match (m.get("p"), m.get("q")) {
        (Some(pv), Some(qv)) => {
            let p = value_to_bigint(pv)?;
            let q = value_to_bigint(qv)?;
            if p > BigInt::one()
                && q > BigInt::one()
                && (&p * &q) == n
                && mod_inv_big(&q, &p).is_ok()
            {
                (true, bigint_to_value(p), bigint_to_value(q))
            } else {
                (false, Value::Int(0), Value::Int(0))
            }
        }
        _ => (false, Value::Int(0), Value::Int(0)),
    };
    Ok((
        bigint_to_value(n),
        bigint_to_value(d),
        Value::Int(bits as i128),
        Value::Bool(has_crt),
        p_val,
        q_val,
    ))
}

fn curve_name_from_arg(v: Option<&Value>) -> Result<&'static str, String> {
    let unsupported = |name: &str| {
        format!("ElGamal.keygen: unsupported curve '{name}' (supported: Ristretto255, P256)")
    };
    match v {
        None => Ok("Ristretto255"),
        Some(Value::Map(m)) => match m.get("__name") {
            Some(Value::Str(name)) if name == "P256" => Ok("P256"),
            Some(Value::Str(name)) if name == "Ristretto255" => Ok("Ristretto255"),
            Some(Value::Str(name)) => Err(unsupported(name)),
            _ => Err(
                "ElGamal.keygen: expected a curve namespace (Ristretto255 or P256)".to_string(),
            ),
        },
        Some(Value::Str(name)) => match name.as_str() {
            "P256" => Ok("P256"),
            "Ristretto255" => Ok("Ristretto255"),
            other => Err(unsupported(other)),
        },
        Some(other) => Err(format!(
            "ElGamal.keygen: expected a curve namespace (Ristretto255 or P256), got {}",
            other.type_name()
        )),
    }
}

pub fn call(
    canonical_name: &str,
    pos_args: &[Value],
    named_args: &[(String, Value)],
    session: &mut EvalSession,
) -> Option<Result<Value, String>> {
    let res = match canonical_name {
        // --- 1. HMAC-SHA256 (`hmac_sha256.oven`) ---
        "HMAC_SHA256" => (|| {
            if pos_args.len() != 2 {
                return Err("HMAC_SHA256(key, msg) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_HMAC,
                "hmac_sha256",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),

        // --- 2. AES Modes & CMAC (`aes_modes.oven`) ---
        "AES_CTR.encrypt" | "AES_CTR.decrypt" => (|| {
            if pos_args.len() != 3 {
                return Err(format!(
                    "{canonical_name}(key_16, iv_16, data) expects 3 arguments"
                ));
            }
            invoke_self_hosted_fn(
                MOD_AES_MODES,
                "aes_ctr_crypt",
                vec![
                    pos_args[0].clone(),
                    pos_args[1].clone(),
                    pos_args[2].clone(),
                ],
                session,
            )
        })(),
        "AES_OFB.encrypt" | "AES_OFB.decrypt" => (|| {
            if pos_args.len() != 3 {
                return Err(format!(
                    "{canonical_name}(key_16, iv_16, data) expects 3 arguments"
                ));
            }
            invoke_self_hosted_fn(
                MOD_AES_MODES,
                "aes_ofb_crypt",
                vec![
                    pos_args[0].clone(),
                    pos_args[1].clone(),
                    pos_args[2].clone(),
                ],
                session,
            )
        })(),
        "AES_CFB.encrypt" | "AES_CFB.decrypt" => (|| {
            if pos_args.len() != 3 {
                return Err(format!(
                    "{canonical_name}(key_16, iv_16, data) expects 3 arguments"
                ));
            }
            let is_dec = canonical_name.ends_with(".decrypt");
            invoke_self_hosted_fn(
                MOD_AES_MODES,
                "aes_cfb_crypt",
                vec![
                    pos_args[0].clone(),
                    pos_args[1].clone(),
                    pos_args[2].clone(),
                    Value::Bool(is_dec),
                ],
                session,
            )
        })(),
        "AES_CMAC.mac" => (|| {
            if pos_args.len() != 2 {
                return Err("AES_CMAC.mac(key_16, msg) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_AES_MODES,
                "aes_cmac_mac",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),
        "AES_CMAC.verify" => (|| {
            if pos_args.len() != 3 {
                return Err("AES_CMAC.verify(key_16, msg, tag_16) expects 3 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_AES_MODES,
                "aes_cmac_verify",
                vec![
                    pos_args[0].clone(),
                    pos_args[1].clone(),
                    pos_args[2].clone(),
                ],
                session,
            )
        })(),

        // --- 3. Shamir Secret Sharing (`shamir.oven`) ---
        "Shamir.split" => (|| {
            if pos_args.len() < 3 {
                return Err("Shamir.split(secret, t, n, p?) expects 3 or 4 args".to_string());
            }
            let secret = bigint_to_value(value_to_bigint(&pos_args[0])?);
            let t = pos_args[1].as_i128()?;
            let n = pos_args[2].as_i128()?;
            if t <= 0 || t > n {
                return Err("Shamir.split requires 1 <= t <= n".to_string());
            }
            let p = match pos_args.get(3) {
                Some(v) => bigint_to_value(value_to_bigint(v)?),
                None => bigint_to_value(default_field_prime()),
            };
            invoke_self_hosted_fn(
                MOD_SHAMIR,
                "shamir_split",
                vec![secret, Value::Int(t), Value::Int(n), p],
                session,
            )
        })(),
        "Shamir.reconstruct" => (|| {
            if pos_args.is_empty() {
                return Err("Shamir.reconstruct(shares, p?) expects 1 or 2 args".to_string());
            }
            if !matches!(&pos_args[0], Value::List(_)) {
                return Err("Shamir.reconstruct shares must be a list".to_string());
            }
            let p = match pos_args.get(1) {
                Some(v) => bigint_to_value(value_to_bigint(v)?),
                None => bigint_to_value(default_field_prime()),
            };
            invoke_self_hosted_fn(
                MOD_SHAMIR,
                "shamir_reconstruct",
                vec![pos_args[0].clone(), p],
                session,
            )
        })(),

        // --- 4. Exponential ElGamal (`elgamal.oven`) ---
        "ElGamal.keygen" => (|| {
            let curve = curve_name_from_arg(pos_args.first())?;
            invoke_self_hosted_fn(
                MOD_ELGAMAL,
                "elgamal_keygen",
                vec![Value::Str(curve.to_string())],
                session,
            )
        })(),
        "ElGamal.encrypt" => (|| {
            if pos_args.len() < 2 {
                return Err("ElGamal.encrypt(pk, m) expects 2 args".to_string());
            }
            let m = bigint_to_value(value_to_bigint(&pos_args[1])?);
            invoke_self_hosted_fn(
                MOD_ELGAMAL,
                "elgamal_encrypt",
                vec![pos_args[0].clone(), m],
                session,
            )
        })(),
        "ElGamal.decrypt" => (|| {
            if pos_args.len() < 2 {
                return Err("ElGamal.decrypt(sk, ct) expects 2 args".to_string());
            }
            let sk = bigint_to_value(value_to_bigint(&pos_args[0])?);
            let (c1, c2) = match &pos_args[1] {
                Value::Tuple(t) | Value::List(t) if t.len() == 2 => (t[0].clone(), t[1].clone()),
                _ => return Err("ElGamal.decrypt ct must be (c1, c2)".to_string()),
            };
            let max_m = pos_args
                .get(2)
                .and_then(|v| v.as_i128().ok())
                .unwrap_or(256);
            invoke_self_hosted_fn(
                MOD_ELGAMAL,
                "elgamal_decrypt",
                vec![sk, c1, c2, Value::Int(max_m)],
                session,
            )
        })(),

        // --- 5. Rabin, Goldwasser-Micali, Paillier (`rabin_gm_paillier.oven`) ---
        "Rabin.keygen" => (|| {
            let bits = match pos_args.first() {
                Some(v) => usize::try_from(v.as_i128()?)
                    .map_err(|_| "Rabin.keygen(bits?) expects positive bit length".to_string())?,
                None => 64,
            };
            invoke_self_hosted_fn(
                MOD_RABIN_GM_PAILLIER,
                "rabin_keygen",
                vec![Value::Int(bits as i128)],
                session,
            )
        })(),
        "Rabin.eval" => (|| {
            if pos_args.len() != 2 {
                return Err("Rabin.eval(n, x) expects 2 arguments".to_string());
            }
            let n = bigint_to_value(value_to_bigint(&pos_args[0])?);
            let x = bigint_to_value(value_to_bigint(&pos_args[1])?);
            invoke_self_hosted_fn(MOD_RABIN_GM_PAILLIER, "rabin_eval", vec![n, x], session)
        })(),
        "Rabin.invert" => (|| {
            let (p, q, y) = if pos_args.len() == 3 {
                (
                    bigint_to_value(value_to_bigint(&pos_args[0])?),
                    bigint_to_value(value_to_bigint(&pos_args[1])?),
                    bigint_to_value(value_to_bigint(&pos_args[2])?),
                )
            } else if pos_args.len() == 2 {
                match &pos_args[0] {
                    Value::Tuple(t) | Value::List(t) if t.len() == 2 => (
                        bigint_to_value(value_to_bigint(&t[0])?),
                        bigint_to_value(value_to_bigint(&t[1])?),
                        bigint_to_value(value_to_bigint(&pos_args[1])?),
                    ),
                    _ => {
                        return Err(
                            "Rabin.invert(p, q, y) or Rabin.invert((p, q), y) expects primes p, q and y"
                                .to_string(),
                        );
                    }
                }
            } else {
                return Err(
                    "Rabin.invert(p, q, y) expects 3 arguments (or ((p, q), y))".to_string()
                );
            };
            invoke_self_hosted_fn(
                MOD_RABIN_GM_PAILLIER,
                "rabin_invert",
                vec![p, q, y],
                session,
            )
        })(),
        "GoldwasserMicali.keygen" => (|| {
            let bits = match pos_args.first() {
                Some(v) => usize::try_from(v.as_i128()?).map_err(|_| {
                    "GoldwasserMicali.keygen(bits?) expects positive bit length".to_string()
                })?,
                None => 64,
            };
            invoke_self_hosted_fn(
                MOD_RABIN_GM_PAILLIER,
                "gm_keygen",
                vec![Value::Int(bits as i128)],
                session,
            )
        })(),
        "GoldwasserMicali.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("GoldwasserMicali.encrypt(pk, bit) expects 2 arguments".to_string());
            }
            let (n, x) = match &pos_args[0] {
                Value::Tuple(t) | Value::List(t) if t.len() == 2 => (
                    bigint_to_value(value_to_bigint(&t[0])?),
                    bigint_to_value(value_to_bigint(&t[1])?),
                ),
                _ => return Err("GoldwasserMicali.encrypt pk must be (n, x)".to_string()),
            };
            let bit = match &pos_args[1] {
                Value::Bool(b) => Value::Int(if *b { 1 } else { 0 }),
                other => {
                    let v = other.as_i128()?;
                    if v != 0 && v != 1 {
                        return Err(
                            "GoldwasserMicali.encrypt bit must be 0, 1, or Bool".to_string()
                        );
                    }
                    Value::Int(v)
                }
            };
            invoke_self_hosted_fn(
                MOD_RABIN_GM_PAILLIER,
                "gm_encrypt",
                vec![n, x, bit],
                session,
            )
        })(),
        "GoldwasserMicali.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("GoldwasserMicali.decrypt(sk, ct) expects 2 arguments".to_string());
            }
            let p = match &pos_args[0] {
                Value::Tuple(t) | Value::List(t) if t.len() == 2 => {
                    bigint_to_value(value_to_bigint(&t[0])?)
                }
                _ => return Err("GoldwasserMicali.decrypt sk must be (p, q)".to_string()),
            };
            let ct = bigint_to_value(value_to_bigint(&pos_args[1])?);
            invoke_self_hosted_fn(MOD_RABIN_GM_PAILLIER, "gm_decrypt", vec![p, ct], session)
        })(),
        "Paillier.keygen" => (|| {
            let bits = match pos_args.first() {
                Some(v) => usize::try_from(v.as_i128()?).map_err(|_| {
                    "Paillier.keygen(bits?) expects positive bit length".to_string()
                })?,
                None => 64,
            };
            invoke_self_hosted_fn(
                MOD_RABIN_GM_PAILLIER,
                "paillier_keygen",
                vec![Value::Int(bits as i128)],
                session,
            )
        })(),
        "Paillier.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("Paillier.encrypt(pk, m) expects 2 arguments".to_string());
            }
            let (n, g) = match &pos_args[0] {
                Value::Tuple(t) | Value::List(t) if t.len() == 2 => (
                    bigint_to_value(value_to_bigint(&t[0])?),
                    bigint_to_value(value_to_bigint(&t[1])?),
                ),
                _ => return Err("Paillier.encrypt pk must be (n, g)".to_string()),
            };
            let m = bigint_to_value(value_to_bigint(&pos_args[1])?);
            invoke_self_hosted_fn(
                MOD_RABIN_GM_PAILLIER,
                "paillier_encrypt",
                vec![n, g, m],
                session,
            )
        })(),
        "Paillier.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("Paillier.decrypt(sk, ct) expects 2 arguments".to_string());
            }
            let (n, lam, mu) = match &pos_args[0] {
                Value::Tuple(t) | Value::List(t) if t.len() == 3 => (
                    bigint_to_value(value_to_bigint(&t[0])?),
                    bigint_to_value(value_to_bigint(&t[1])?),
                    bigint_to_value(value_to_bigint(&t[2])?),
                ),
                _ => return Err("Paillier.decrypt sk must be (n, lambda, mu)".to_string()),
            };
            let ct = bigint_to_value(value_to_bigint(&pos_args[1])?);
            invoke_self_hosted_fn(
                MOD_RABIN_GM_PAILLIER,
                "paillier_decrypt",
                vec![n, lam, mu, ct],
                session,
            )
        })(),

        // --- 6. RSA-OAEP & RSA-PSS (`rsa_padding.oven`) ---
        "RSA_OAEP.encrypt" => (|| {
            if pos_args.len() < 2 || pos_args.len() > 3 {
                return Err(
                    "RSA_OAEP.encrypt(pk, msg, label?) expects 2 or 3 arguments".to_string()
                );
            }
            let (n, e, bits) = extract_rsa_pk_fields(&pos_args[0], "RSA_OAEP.encrypt")?;
            let msg = Value::Bytes(pos_args[1].as_bytes()?);
            let label = match pos_args.get(2).or_else(|| find_named(named_args, "label")) {
                Some(Value::Unit) | None => Value::Bytes(Vec::new()),
                Some(v) => Value::Bytes(v.as_bytes()?),
            };
            invoke_self_hosted_fn(
                MOD_RSA_PADDING,
                "rsa_oaep_encrypt",
                vec![n, e, bits, msg, label],
                session,
            )
        })(),
        "RSA_OAEP.decrypt" => (|| {
            if pos_args.len() < 2 || pos_args.len() > 3 {
                return Err("RSA_OAEP.decrypt(sk, ct, label?) expects 2 or 3 arguments".to_string());
            }
            let (n, d, bits, has_crt, p, q) =
                extract_rsa_sk_fields(&pos_args[0], "RSA_OAEP.decrypt")?;
            let ct = Value::Bytes(pos_args[1].as_bytes()?);
            let label = match pos_args.get(2).or_else(|| find_named(named_args, "label")) {
                Some(Value::Unit) | None => Value::Bytes(Vec::new()),
                Some(v) => Value::Bytes(v.as_bytes()?),
            };
            invoke_self_hosted_fn(
                MOD_RSA_PADDING,
                "rsa_oaep_decrypt",
                vec![n, d, bits, has_crt, p, q, ct, label],
                session,
            )
        })(),
        "RSA_PSS.sign" => (|| {
            if pos_args.len() < 2 || pos_args.len() > 3 {
                return Err("RSA_PSS.sign(sk, msg, salt_len?) expects 2 or 3 arguments".to_string());
            }
            let (n, d, bits, has_crt, p, q) = extract_rsa_sk_fields(&pos_args[0], "RSA_PSS.sign")?;
            let msg = Value::Bytes(pos_args[1].as_bytes()?);
            let salt_len = match pos_args
                .get(2)
                .or_else(|| find_named(named_args, "salt_len"))
            {
                Some(Value::Unit) | None => 32i128,
                Some(v) => {
                    let s = v.as_i128()?;
                    if s < 0 {
                        return Err(format!("RSA_PSS.sign: salt_len must be >= 0, got {s}"));
                    }
                    s
                }
            };
            invoke_self_hosted_fn(
                MOD_RSA_PADDING,
                "rsa_pss_sign",
                vec![n, d, bits, has_crt, p, q, msg, Value::Int(salt_len)],
                session,
            )
        })(),
        "RSA_PSS.verify" => (|| {
            if pos_args.len() < 3 || pos_args.len() > 4 {
                return Err(
                    "RSA_PSS.verify(pk, msg, sig, salt_len?) expects 3 or 4 arguments".to_string(),
                );
            }
            let (n, e, bits) = extract_rsa_pk_fields(&pos_args[0], "RSA_PSS.verify")?;
            let msg = Value::Bytes(pos_args[1].as_bytes()?);
            let sig = Value::Bytes(pos_args[2].as_bytes()?);
            let salt_len = match pos_args
                .get(3)
                .or_else(|| find_named(named_args, "salt_len"))
            {
                Some(Value::Unit) | None => 32i128,
                Some(v) => v.as_i128()?,
            };
            invoke_self_hosted_fn(
                MOD_RSA_PADDING,
                "rsa_pss_verify",
                vec![n, e, bits, msg, sig, Value::Int(salt_len)],
                session,
            )
        })(),

        // --- 7. Frontier Modes (`frontier_modes.oven`) ---
        "VDF.eval" => (|| {
            if pos_args.len() != 3 {
                return Err("VDF.eval(g, T, N) expects 3 arguments".to_string());
            }
            let g = bigint_to_value(value_to_bigint(&pos_args[0])?);
            let t = value_to_bigint(&pos_args[1])?
                .to_u64()
                .ok_or("VDF.eval T must be a non-negative u64")?;
            let n = bigint_to_value(value_to_bigint(&pos_args[2])?);
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "vdf_eval",
                vec![g, Value::Int(t as i128), n],
                session,
            )
        })(),
        "VDF.verify" => (|| {
            if pos_args.len() != 5 {
                return Err("VDF.verify(g, y, pi, T, N) expects 5 arguments".to_string());
            }
            let g = bigint_to_value(value_to_bigint(&pos_args[0])?);
            let y = bigint_to_value(value_to_bigint(&pos_args[1])?);
            let pi = bigint_to_value(value_to_bigint(&pos_args[2])?);
            let t = value_to_bigint(&pos_args[3])?
                .to_u64()
                .ok_or("VDF.verify T must be a non-negative u64")?;
            let n = bigint_to_value(value_to_bigint(&pos_args[4])?);
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "vdf_verify",
                vec![g, y, pi, Value::Int(t as i128), n],
                session,
            )
        })(),
        "VDF.challenge_prime" => (|| {
            if pos_args.len() != 3 {
                return Err("VDF.challenge_prime(g, y, T) expects 3 arguments".to_string());
            }
            let g = bigint_to_value(value_to_bigint(&pos_args[0])?);
            let y = bigint_to_value(value_to_bigint(&pos_args[1])?);
            let t = value_to_bigint(&pos_args[2])?
                .to_u64()
                .ok_or("VDF.challenge_prime T must be a non-negative u64")?;
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "vdf_challenge_prime",
                vec![g, y, Value::Int(t as i128)],
                session,
            )
        })(),
        "TLP.setup" => (|| {
            if pos_args.len() != 2 {
                return Err("TLP.setup(p, q) expects 2 arguments".to_string());
            }
            let p = bigint_to_value(value_to_bigint(&pos_args[0])?);
            let q = bigint_to_value(value_to_bigint(&pos_args[1])?);
            invoke_self_hosted_fn(MOD_FRONTIER_MODES, "tlp_setup", vec![p, q], session)
        })(),
        "TLP.lock" => (|| {
            if pos_args.len() != 3 && pos_args.len() != 4 {
                return Err("TLP.lock(msg, T, N, phi_N?) expects 3 or 4 arguments".to_string());
            }
            let t = value_to_bigint(&pos_args[1])?
                .to_u64()
                .ok_or("TLP.lock T must be a non-negative u64")?;
            let n = bigint_to_value(value_to_bigint(&pos_args[2])?);
            let (has_phi, phi_v) = match pos_args.get(3) {
                Some(v) => (true, bigint_to_value(value_to_bigint(v)?)),
                None => (false, Value::Int(0)),
            };
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "tlp_lock",
                vec![
                    pos_args[0].clone(),
                    Value::Int(t as i128),
                    n,
                    Value::Bool(has_phi),
                    phi_v,
                ],
                session,
            )
        })(),
        "TLP.unlock" => (|| {
            if pos_args.len() != 4 {
                return Err("TLP.unlock(a, c_enc, T, N) expects 4 arguments".to_string());
            }
            let a = bigint_to_value(value_to_bigint(&pos_args[0])?);
            let c_enc = Value::Bytes(pos_args[1].as_bytes()?);
            let t = value_to_bigint(&pos_args[2])?
                .to_u64()
                .ok_or("TLP.unlock T must be a non-negative u64")?;
            let n = bigint_to_value(value_to_bigint(&pos_args[3])?);
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "tlp_unlock",
                vec![a, c_enc, Value::Int(t as i128), n],
                session,
            )
        })(),
        "TLP.trapdoor_unlock" => (|| {
            if pos_args.len() != 5 {
                return Err(
                    "TLP.trapdoor_unlock(a, c_enc, T, N, phi_N) expects 5 arguments".to_string(),
                );
            }
            let a = bigint_to_value(value_to_bigint(&pos_args[0])?);
            let c_enc = Value::Bytes(pos_args[1].as_bytes()?);
            let t = value_to_bigint(&pos_args[2])?
                .to_u64()
                .ok_or("TLP.trapdoor_unlock T must be a non-negative u64")?;
            let n = bigint_to_value(value_to_bigint(&pos_args[3])?);
            let phi_n = bigint_to_value(value_to_bigint(&pos_args[4])?);
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "tlp_trapdoor_unlock",
                vec![a, c_enc, Value::Int(t as i128), n, phi_n],
                session,
            )
        })(),
        "AdaptorSig.keygen" | "AdaptorSig.gen_statement" => (|| {
            if !pos_args.is_empty() {
                return Err(format!("{canonical_name}() expects 0 arguments"));
            }
            invoke_self_hosted_fn(MOD_FRONTIER_MODES, "adaptor_keygen", vec![], session)
        })(),
        "AdaptorSig.pre_sign" => (|| {
            if pos_args.len() != 3 {
                return Err("AdaptorSig.pre_sign(sk, stmt_T, msg) expects 3 arguments".to_string());
            }
            let sk = bigint_to_value(value_to_bigint(&pos_args[0])?);
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "adaptor_pre_sign",
                vec![sk, pos_args[1].clone(), pos_args[2].clone()],
                session,
            )
        })(),
        "AdaptorSig.pre_verify" => (|| {
            if pos_args.len() != 4 {
                return Err(
                    "AdaptorSig.pre_verify(pk, stmt_T, msg, pre_sig) expects 4 arguments"
                        .to_string(),
                );
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "adaptor_pre_verify",
                vec![
                    pos_args[0].clone(),
                    pos_args[1].clone(),
                    pos_args[2].clone(),
                    pos_args[3].clone(),
                ],
                session,
            )
        })(),
        "AdaptorSig.adapt" => (|| {
            if pos_args.len() != 2 {
                return Err("AdaptorSig.adapt(pre_sig, witness_t) expects 2 arguments".to_string());
            }
            let wit = bigint_to_value(value_to_bigint(&pos_args[1])?);
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "adaptor_adapt",
                vec![pos_args[0].clone(), wit],
                session,
            )
        })(),
        "AdaptorSig.verify" => (|| {
            if pos_args.len() != 3 {
                return Err("AdaptorSig.verify(pk, msg, sig) expects 3 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "adaptor_verify",
                vec![
                    pos_args[0].clone(),
                    pos_args[1].clone(),
                    pos_args[2].clone(),
                ],
                session,
            )
        })(),
        "AdaptorSig.extract" => (|| {
            if pos_args.len() != 2 {
                return Err("AdaptorSig.extract(pre_sig, sig) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "adaptor_extract",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),
        "BroadcastEnc.setup" => (|| {
            if pos_args.len() != 1 {
                return Err("BroadcastEnc.setup(n) expects 1 argument".to_string());
            }
            let n = pos_args[0].as_i128()?;
            if n <= 0 {
                return Err("BroadcastEnc.setup(n) requires n >= 1".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "broadcast_setup",
                vec![Value::Int(n)],
                session,
            )
        })(),
        "BroadcastEnc.keygen" => (|| {
            if pos_args.len() != 2 {
                return Err("BroadcastEnc.keygen(msk, user_id) expects 2 arguments".to_string());
            }
            let uid = pos_args[1].as_i128()?;
            if uid <= 0 {
                return Err("BroadcastEnc.keygen user_id must be >= 1".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "broadcast_keygen",
                vec![pos_args[0].clone(), Value::Int(uid)],
                session,
            )
        })(),
        "BroadcastEnc.encrypt" => (|| {
            if pos_args.len() != 3 {
                return Err(
                    "BroadcastEnc.encrypt(pk, recipient_set, msg) expects 3 arguments".to_string(),
                );
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "broadcast_encrypt",
                vec![
                    pos_args[0].clone(),
                    pos_args[1].clone(),
                    pos_args[2].clone(),
                ],
                session,
            )
        })(),
        "BroadcastEnc.decrypt" => (|| {
            if pos_args.len() != 3 {
                return Err(
                    "BroadcastEnc.decrypt(sk_i, recipient_set, ct) expects 3 arguments".to_string(),
                );
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "broadcast_decrypt",
                vec![
                    pos_args[0].clone(),
                    pos_args[1].clone(),
                    pos_args[2].clone(),
                ],
                session,
            )
        })(),
        "TraitorTracing.setup" => (|| {
            if pos_args.len() != 1 {
                return Err("TraitorTracing.setup(n) expects 1 argument".to_string());
            }
            let n = pos_args[0].as_i128()?;
            if n <= 0 {
                return Err("TraitorTracing.setup(n) requires n >= 1".to_string());
            }
            invoke_self_hosted_fn(MOD_FRONTIER_MODES, "tt_setup", vec![Value::Int(n)], session)
        })(),
        "TraitorTracing.keygen" => (|| {
            if pos_args.len() != 2 {
                return Err("TraitorTracing.keygen(msk, idx) expects 2 arguments".to_string());
            }
            let idx = pos_args[1].as_i128()?;
            if idx <= 0 {
                return Err("TraitorTracing.keygen idx must be >= 1".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "tt_keygen",
                vec![pos_args[0].clone(), Value::Int(idx)],
                session,
            )
        })(),
        "TraitorTracing.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("TraitorTracing.encrypt(pk, msg) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "tt_encrypt_index",
                vec![pos_args[0].clone(), pos_args[1].clone(), Value::Int(1)],
                session,
            )
        })(),
        "TraitorTracing.encrypt_index" => (|| {
            if pos_args.len() != 3 {
                return Err(
                    "TraitorTracing.encrypt_index(pk, msg, cutoff_i) expects 3 arguments"
                        .to_string(),
                );
            }
            let cutoff = pos_args[2].as_i128()?;
            if cutoff <= 0 {
                return Err("TraitorTracing.encrypt_index cutoff_i must be >= 1".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "tt_encrypt_index",
                vec![pos_args[0].clone(), pos_args[1].clone(), Value::Int(cutoff)],
                session,
            )
        })(),
        "TraitorTracing.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("TraitorTracing.decrypt(sk, ct) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "tt_decrypt",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),
        "TraitorTracing.trace_keys" => (|| {
            if pos_args.len() != 3 {
                return Err(
                    "TraitorTracing.trace_keys(pk, msk, traitor_sks) expects 3 arguments"
                        .to_string(),
                );
            }
            let keys: Vec<Value> = match &pos_args[2] {
                Value::List(xs) | Value::Set(xs) | Value::Tuple(xs) => xs.clone(),
                Value::Map(_) => vec![pos_args[2].clone()],
                _ => {
                    return Err(
                        "TraitorTracing.trace_keys expects a list of traitor secret keys"
                            .to_string(),
                    );
                }
            };
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "tt_trace_keys",
                vec![pos_args[0].clone(), pos_args[1].clone(), Value::List(keys)],
                session,
            )
        })(),

        // --- 9. Advanced Frontier Schemes (`frontier_advanced.oven`) ---
        "FROST.keygen" => (|| {
            if pos_args.len() != 2 {
                return Err("FROST.keygen(t, n) expects 2 arguments".to_string());
            }
            let t = pos_args[0].as_i128()?;
            let n = pos_args[1].as_i128()?;
            if t <= 0 || n <= 0 {
                return Err("FROST.keygen requires positive t and n".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "frost_keygen",
                vec![Value::Int(t), Value::Int(n)],
                session,
            )
        })(),
        "FROST.nonce_commit" => (|| {
            if pos_args.len() != 1 {
                return Err("FROST.nonce_commit(share) expects 1 argument".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "frost_nonce_commit",
                vec![pos_args[0].clone()],
                session,
            )
        })(),
        "FROST.sign_share" => (|| {
            if pos_args.len() != 4 {
                return Err(
                    "FROST.sign_share(share, nonces, all_comms, msg) expects 4 arguments"
                        .to_string(),
                );
            }
            let Value::Map(sm) = &pos_args[0] else {
                return Err("FROST.sign_share expects share map".to_string());
            };
            let Value::Map(nm) = &pos_args[1] else {
                return Err("FROST.sign_share expects nonces map".to_string());
            };
            let id = sm.get("id").ok_or("share missing id")?.as_i128()?;
            let n_id = nm.get("id").ok_or("nonces missing id")?.as_i128()?;
            if id != n_id {
                return Err("FROST.sign_share: share id and nonces id mismatch".to_string());
            }
            let s_i = bigint_to_value(value_to_bigint(
                sm.get("secret").ok_or("share missing secret")?,
            )?);
            let group_pk = sm.get("group_pk").ok_or("share missing group_pk")?.clone();
            let d_i = bigint_to_value(value_to_bigint(nm.get("d").ok_or("nonces missing d")?)?);
            let e_i = bigint_to_value(value_to_bigint(nm.get("e").ok_or("nonces missing e")?)?);
            let raw_comms = match &pos_args[2] {
                Value::List(xs) | Value::Tuple(xs) => {
                    if xs.is_empty() {
                        return Err("FROST all_comms must be non-empty".to_string());
                    }
                    xs
                }
                _ => return Err("FROST all_comms must be a list of commitments".to_string()),
            };
            let mut unpacked_comms = Vec::with_capacity(raw_comms.len());
            for item in raw_comms {
                let Value::Map(cm) = item else {
                    return Err("each FROST commitment must be a map".to_string());
                };
                let cid = cm.get("id").ok_or("comm missing id")?.as_i128()?;
                let big_d = cm.get("D").ok_or("comm missing D")?;
                let big_e = cm.get("E").ok_or("comm missing E")?;
                if !crypto::is_ec_point(big_d)
                    || !crypto::is_ec_point(big_e)
                    || !crypto::ec_is_on_curve(big_d).unwrap_or(false)
                    || !crypto::ec_is_on_curve(big_e).unwrap_or(false)
                {
                    return Err("FROST commitment point is not on Ristretto255".to_string());
                }
                let d_bytes = crypto::ec_point_to_bytes(big_d)?;
                let e_bytes = crypto::ec_point_to_bytes(big_e)?;
                unpacked_comms.push(Value::Tuple(vec![
                    Value::Int(cid),
                    big_d.clone(),
                    big_e.clone(),
                    Value::Bytes(d_bytes),
                    Value::Bytes(e_bytes),
                ]));
            }
            let msg = Value::Bytes(value_to_bytes_compact(&pos_args[3])?);
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "frost_sign_share_unpacked",
                vec![
                    Value::Int(id),
                    s_i,
                    group_pk,
                    d_i,
                    e_i,
                    Value::List(unpacked_comms),
                    msg,
                ],
                session,
            )
        })(),
        "FROST.aggregate" => (|| {
            if pos_args.len() != 3 {
                return Err(
                    "FROST.aggregate(all_comms, shares_z, msg) expects 3 arguments".to_string(),
                );
            }
            let raw_comms = match &pos_args[0] {
                Value::List(xs) | Value::Tuple(xs) => {
                    if xs.is_empty() {
                        return Err("FROST all_comms must be non-empty".to_string());
                    }
                    xs
                }
                _ => return Err("FROST all_comms must be a list of commitments".to_string()),
            };
            let mut unpacked_comms = Vec::with_capacity(raw_comms.len());
            for item in raw_comms {
                let Value::Map(cm) = item else {
                    return Err("each FROST commitment must be a map".to_string());
                };
                let cid = cm.get("id").ok_or("comm missing id")?.as_i128()?;
                let big_d = cm.get("D").ok_or("comm missing D")?;
                let big_e = cm.get("E").ok_or("comm missing E")?;
                if !crypto::is_ec_point(big_d)
                    || !crypto::is_ec_point(big_e)
                    || !crypto::ec_is_on_curve(big_d).unwrap_or(false)
                    || !crypto::ec_is_on_curve(big_e).unwrap_or(false)
                {
                    return Err("FROST commitment point is not on Ristretto255".to_string());
                }
                let d_bytes = crypto::ec_point_to_bytes(big_d)?;
                let e_bytes = crypto::ec_point_to_bytes(big_e)?;
                unpacked_comms.push(Value::Tuple(vec![
                    Value::Int(cid),
                    big_d.clone(),
                    big_e.clone(),
                    Value::Bytes(d_bytes),
                    Value::Bytes(e_bytes),
                ]));
            }
            let zs_list = match &pos_args[1] {
                Value::List(xs) | Value::Tuple(xs) => Value::List(xs.clone()),
                _ => {
                    return Err("FROST.aggregate expects a list of partial signatures".to_string());
                }
            };
            let msg = Value::Bytes(value_to_bytes_compact(&pos_args[2])?);
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "frost_aggregate_unpacked",
                vec![Value::List(unpacked_comms), zs_list, msg],
                session,
            )
        })(),
        "FROST.verify" => (|| {
            if pos_args.len() != 3 {
                return Err("FROST.verify(group_pk, msg, sig) expects 3 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "frost_verify",
                vec![
                    pos_args[0].clone(),
                    pos_args[1].clone(),
                    pos_args[2].clone(),
                ],
                session,
            )
        })(),
        "IPFE.setup" => (|| {
            if pos_args.len() != 1 {
                return Err("IPFE.setup(dim) expects 1 argument".to_string());
            }
            let dim = pos_args[0].as_i128()?;
            if dim <= 0 {
                return Err("IPFE.setup(dim) requires dim >= 1".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "ipfe_setup",
                vec![Value::Int(dim)],
                session,
            )
        })(),
        "IPFE.keygen" => (|| {
            if pos_args.len() != 2 {
                return Err("IPFE.keygen(msk, y_vec) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "ipfe_keygen",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),
        "IPFE.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("IPFE.encrypt(pk, x_vec) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "ipfe_encrypt",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),
        "IPFE.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("IPFE.decrypt(sk_y, ct) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "ipfe_decrypt",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),
        "ABE.setup" => (|| {
            if !pos_args.is_empty() {
                return Err("ABE.setup() expects 0 arguments".to_string());
            }
            invoke_self_hosted_fn(MOD_FRONTIER_ADV, "abe_setup", vec![], session)
        })(),
        "ABE.keygen" => (|| {
            if pos_args.len() != 2 {
                return Err("ABE.keygen(msk, attrs) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "abe_keygen",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),
        "ABE.encrypt" => (|| {
            if pos_args.len() != 4 {
                return Err(
                    "ABE.encrypt(pk, required_attrs, threshold, msg) expects 4 arguments"
                        .to_string(),
                );
            }
            let thr = pos_args[2].as_i128()?;
            if thr <= 0 {
                return Err("ABE.encrypt threshold must be >= 1".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "abe_encrypt",
                vec![
                    pos_args[0].clone(),
                    pos_args[1].clone(),
                    Value::Int(thr),
                    pos_args[3].clone(),
                ],
                session,
            )
        })(),
        "ABE.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("ABE.decrypt(sk, ct) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "abe_decrypt",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),
        "PuncturedPRF.keygen" => (|| {
            if !pos_args.is_empty() {
                return Err("PuncturedPRF.keygen() expects 0 arguments".to_string());
            }
            invoke_self_hosted_fn(MOD_FRONTIER_ADV, "pprf_keygen", vec![], session)
        })(),
        "PuncturedPRF.eval" => (|| {
            if pos_args.len() != 2 {
                return Err("PuncturedPRF.eval(k, x) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "pprf_eval",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),
        "PuncturedPRF.puncture" => (|| {
            if pos_args.len() != 2 {
                return Err("PuncturedPRF.puncture(k, x_star) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "pprf_puncture",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),
        "PuncturedPRF.eval_punctured" => (|| {
            if pos_args.len() != 2 {
                return Err(
                    "PuncturedPRF.eval_punctured(k_punct, x) expects 2 arguments".to_string(),
                );
            }
            let Value::Map(km) = &pos_args[0] else {
                return Err("PuncturedPRF.eval_punctured expects punctured key map".to_string());
            };
            let p_star = km
                .get("punctured_path")
                .ok_or("punctured key missing punctured_path")?
                .as_bytes()?;
            if p_star.len() != 16 {
                return Err("invalid punctured_path length".to_string());
            }
            let Value::List(copath) = km.get("copath").ok_or("punctured key missing copath")?
            else {
                return Err("punctured key missing copath list".to_string());
            };
            if copath.len() != 128 {
                return Err("invalid copath depth".to_string());
            }
            // Compute path & divergence check in `.oven` by passing only the needed copath node
            // Wait: pass p_star and copath via lightweight slice? No, find diverge index in `.oven`!
            // Actually, we can avoid cloning all 128 copath elements if we pass them OR wait:
            // let's check p_star vs path! No, keep GGM algorithm in `.oven` - just pass (p_star, copath, x)!
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "pprf_eval_punctured_unpacked",
                vec![
                    Value::Bytes(p_star),
                    Value::List(copath.clone()),
                    pos_args[1].clone(),
                ],
                session,
            )
        })(),
        "iO.obfuscate" => (|| {
            if pos_args.len() != 2 {
                return Err("iO.obfuscate(tag, table_or_spec) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "io_obfuscate",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),
        "iO.eval" => (|| {
            if pos_args.len() != 2 {
                return Err("iO.eval(obf, x) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "io_eval",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),
        "iO.check_equiv" => (|| {
            if pos_args.len() != 3 {
                return Err("iO.check_equiv(c0, c1, domain) expects 3 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "io_check_equiv",
                vec![
                    pos_args[0].clone(),
                    pos_args[1].clone(),
                    pos_args[2].clone(),
                ],
                session,
            )
        })(),
        "iO.sw_pke_keygen" => (|| {
            if !pos_args.is_empty() {
                return Err("iO.sw_pke_keygen() expects 0 arguments".to_string());
            }
            invoke_self_hosted_fn(MOD_FRONTIER_ADV, "io_sw_pke_keygen", vec![], session)
        })(),
        "iO.sw_pke_encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("iO.sw_pke_encrypt(pk, msg) expects 2 arguments".to_string());
            }
            let Value::Map(pkm) = &pos_args[0] else {
                return Err("iO.sw_pke_encrypt expects pk from iO.sw_pke_keygen".to_string());
            };
            let handle_vec = pkm
                .get("obf_handle")
                .ok_or("invalid SW_PKE_PK key")?
                .as_bytes()?;
            let handle = crate::stdlib::frontier::sw_pke_has_obf_program(&handle_vec)?;
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "io_sw_pke_encrypt_unpacked",
                vec![Value::Bytes(handle.to_vec()), pos_args[1].clone()],
                session,
            )
        })(),
        "iO.sw_pke_decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("iO.sw_pke_decrypt(sk, ct) expects 2 arguments".to_string());
            }
            let Value::Map(skm) = &pos_args[0] else {
                return Err("iO.sw_pke_decrypt expects sk from iO.sw_pke_keygen".to_string());
            };
            let Value::Map(ctm) = &pos_args[1] else {
                return Err("iO.sw_pke_decrypt expects ct map".to_string());
            };
            let k = skm.get("prf_key").ok_or("sk missing prf_key")?.as_bytes()?;
            if k.len() != 32 {
                return Ok(Value::Unit);
            }
            let (Some(t_val), Some(body_val), Some(tag_val)) =
                (ctm.get("t"), ctm.get("body"), ctm.get("tag"))
            else {
                return Ok(Value::Unit);
            };
            if !matches!(t_val, Value::Bytes(_) | Value::Str(_))
                || !matches!(body_val, Value::Bytes(_) | Value::Str(_))
                || !matches!(tag_val, Value::Bytes(_) | Value::Str(_))
            {
                return Ok(Value::Unit);
            }
            let t_bytes = t_val.as_bytes()?;
            let body = body_val.as_bytes()?;
            let mac_tag = tag_val.as_bytes()?;
            if t_bytes.len() != 32 || mac_tag.len() != 32 {
                return Ok(Value::Unit);
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "io_sw_pke_decrypt_unpacked",
                vec![
                    Value::Bytes(k),
                    t_val.clone(),
                    Value::Bytes(t_bytes),
                    Value::Bytes(body),
                    Value::Bytes(mac_tag),
                ],
                session,
            )
        })(),
        "PathORAM.init" => (|| {
            if pos_args.len() != 2 {
                return Err(
                    "PathORAM.init(num_blocks, bucket_size) expects 2 arguments".to_string()
                );
            }
            let nb = pos_args[0].as_i128()?;
            let bz = pos_args[1].as_i128()?;
            if nb <= 0 || bz <= 0 {
                return Err(
                    "PathORAM.init requires positive num_blocks and bucket_size".to_string()
                );
            }
            invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "oram_init",
                vec![Value::Int(nb), Value::Int(bz)],
                session,
            )
        })(),
        "PathORAM.access" => (|| {
            if pos_args.len() < 3 || pos_args.len() > 4 {
                return Err(
                    "PathORAM.access(state, op, addr, data?) expects 3 or 4 arguments".to_string(),
                );
            }
            let Value::Map(sm) = &pos_args[0] else {
                return Err("PathORAM.access expects state map from PathORAM.init".to_string());
            };
            let op_str = pos_args[1].as_str()?;
            let op_lower = if op_str == "read" || op_str == "write" {
                op_str.to_string()
            } else {
                op_str.to_ascii_lowercase()
            };
            if op_lower != "read" && op_lower != "write" {
                return Err(format!(
                    "PathORAM.access op must be \"read\" or \"write\", got \"{op_lower}\""
                ));
            }
            let num_blocks = sm
                .get("num_blocks")
                .ok_or("missing num_blocks")?
                .as_i128()?;
            let bucket_size = sm
                .get("bucket_size")
                .ok_or("missing bucket_size")?
                .as_i128()?;
            let height_i = sm.get("height").ok_or("missing height")?.as_i128()?;
            let num_leaves = sm
                .get("num_leaves")
                .ok_or("missing num_leaves")?
                .as_i128()?;
            let addr = pos_args[2].as_i128()?;
            if addr < 0 || addr >= num_blocks {
                return Err("PathORAM.access addr out of bounds".to_string());
            }
            let Value::List(pm_vec) = sm.get("pos_map").ok_or("missing pos_map")? else {
                return Err("invalid pos_map".to_string());
            };
            let old_leaf = pm_vec
                .get(addr as usize)
                .ok_or("invalid pos_map")?
                .as_i128()?;
            let Value::List(tree_vec) = sm.get("tree").ok_or("missing tree")? else {
                return Err("invalid tree".to_string());
            };
            let Value::List(stash_vec) = sm.get("stash").ok_or("missing stash")? else {
                return Err("invalid stash".to_string());
            };
            let height = usize::try_from(height_i).map_err(|_| "invalid height".to_string())?;
            let base_leaf = 1usize << height;
            let old_leaf_node = base_leaf + (old_leaf as usize);
            // Validate & collect only the (height + 1) buckets along P(old_leaf)
            let mut path_buckets = Vec::with_capacity(height + 1);
            for level in 0..=height {
                let node = old_leaf_node >> (height - level);
                let bkt = tree_vec
                    .get(node.saturating_sub(1))
                    .ok_or("invalid tree bucket")?;
                let Value::List(entries) = bkt else {
                    return Err("invalid tree bucket".to_string());
                };
                let mut norm_entries = Vec::with_capacity(entries.len());
                for e in entries {
                    match e {
                        Value::Tuple(t) if t.len() == 2 && matches!(t[0], Value::Int(_)) => {
                            norm_entries.push(e.clone());
                        }
                        Value::Tuple(t) | Value::List(t) if t.len() == 2 => {
                            let b_addr = t[0].as_i128()?;
                            norm_entries.push(Value::Tuple(vec![Value::Int(b_addr), t[1].clone()]));
                        }
                        _ => return Err("invalid bucket block entry".to_string()),
                    }
                }
                path_buckets.push(Value::List(norm_entries));
            }
            let mut norm_stash = Vec::with_capacity(stash_vec.len());
            for e in stash_vec {
                match e {
                    Value::Tuple(t) if t.len() == 2 && matches!(t[0], Value::Int(_)) => {
                        norm_stash.push(e.clone());
                    }
                    Value::Tuple(t) | Value::List(t) if t.len() == 2 => {
                        let b_addr = t[0].as_i128()?;
                        norm_stash.push(Value::Tuple(vec![Value::Int(b_addr), t[1].clone()]));
                    }
                    _ => return Err("invalid stash entry".to_string()),
                }
            }
            let data = pos_args.get(3).cloned().unwrap_or(Value::Unit);
            let res = invoke_self_hosted_fn(
                MOD_FRONTIER_ADV,
                "oram_access_path",
                vec![
                    Value::Int(bucket_size),
                    Value::Int(height_i),
                    Value::Int(num_leaves),
                    Value::Int(old_leaf),
                    Value::List(pm_vec.clone()),
                    Value::List(path_buckets),
                    Value::List(norm_stash),
                    Value::Bool(op_lower == "write"),
                    Value::Int(addr),
                    data,
                ],
                session,
            )?;
            let Value::Tuple(mut parts) = res else {
                return Err("oram_access_path internal error".to_string());
            };
            let stash_len = parts.pop().unwrap();
            let leaf_path = parts.pop().unwrap();
            let read_val = parts.pop().unwrap();
            let new_stash = parts.pop().unwrap();
            let Value::List(tree_updates) = parts.pop().unwrap() else {
                return Err("oram_access_path invalid tree_updates".to_string());
            };
            let new_pos_map = parts.pop().unwrap();
            let mut new_tree = tree_vec.clone();
            for u in tree_updates {
                if let Value::Tuple(mut pair) = u {
                    let placed = pair.pop().unwrap();
                    let idx = pair.pop().unwrap().as_i128()? as usize;
                    new_tree[idx] = placed;
                }
            }
            let mut new_state = BTreeMap::new();
            new_state.insert(
                "__type".to_string(),
                Value::Str("PathORAMState".to_string()),
            );
            new_state.insert("num_blocks".to_string(), Value::Int(num_blocks));
            new_state.insert("bucket_size".to_string(), Value::Int(bucket_size));
            new_state.insert("height".to_string(), Value::Int(height_i));
            new_state.insert("num_leaves".to_string(), Value::Int(num_leaves));
            new_state.insert("pos_map".to_string(), new_pos_map);
            new_state.insert("tree".to_string(), Value::List(new_tree));
            new_state.insert("stash".to_string(), new_stash);
            Ok(Value::Tuple(vec![
                Value::Map(new_state),
                read_val,
                leaf_path,
                stash_len,
            ]))
        })(),

        // --- 10. SigmaBullets, ZKP, Merkle & Goldreich-Levin (`zk_and_helpers.oven`) ---
        "ZKP.sim_prove" => crypto::sim_prove_zkp_call(pos_args, &mut session.rng),
        "ZKP.prove" | "SigmaBullets.prove" => (|| {
            let (tag, stmt, wit) = if pos_args.len() == 2 {
                (
                    Value::Str("sigma".to_string()),
                    pos_args[0].clone(),
                    pos_args[1].clone(),
                )
            } else {
                let tag = pos_args
                    .first()
                    .map(|v| match v {
                        Value::Str(s) => s.clone(),
                        other => other.to_display_string(),
                    })
                    .unwrap_or_default();
                let stmt = pos_args.get(1).cloned().unwrap_or(Value::Unit);
                let wit = pos_args.get(2).cloned().unwrap_or(Value::Unit);
                (Value::Str(tag), stmt, wit)
            };
            invoke_self_hosted_fn(MOD_ZK_HELPERS, "sigma_prove", vec![tag, stmt, wit], session)
        })(),
        "ZKP.verify" | "SigmaBullets.verify" => (|| {
            let (tag, stmt, proof) = if pos_args.len() == 2 {
                (
                    Value::Str("sigma".to_string()),
                    pos_args[0].clone(),
                    pos_args[1].clone(),
                )
            } else {
                let tag = pos_args
                    .first()
                    .map(|v| match v {
                        Value::Str(s) => s.clone(),
                        other => other.to_display_string(),
                    })
                    .unwrap_or_default();
                let stmt = pos_args.get(1).cloned().unwrap_or(Value::Unit);
                let proof = pos_args.get(2).cloned().unwrap_or(Value::Unit);
                (Value::Str(tag), stmt, proof)
            };
            // STD-06: Chaum-Pedersen DLEQ proofs emitted by `ThresholdExp.partial_dec_with_proof`
            // are verified directly by Layer-0 `crypto::call("ZKP.verify", ...)`.
            if matches!(
                &proof,
                Value::Map(m) if matches!(m.get("__type"), Some(Value::Str(t)) if t == "DLEQProof")
            ) {
                return super::crypto::call("ZKP.verify", pos_args, named_args, session)
                    .unwrap_or(Ok(Value::Bool(false)));
            }
            invoke_self_hosted_fn(
                MOD_ZK_HELPERS,
                "sigma_verify",
                vec![tag, stmt, proof],
                session,
            )
        })(),
        "SigmaBullets.pedersen_commit" => (|| {
            if pos_args.len() != 2 {
                return Err("SigmaBullets.pedersen_commit(v, r) expects 2 scalars".to_string());
            }
            let v = bigint_to_value(value_to_bigint(&pos_args[0])?);
            let r = bigint_to_value(value_to_bigint(&pos_args[1])?);
            invoke_self_hosted_fn(MOD_ZK_HELPERS, "sigma_pedersen_commit", vec![v, r], session)
        })(),
        "SigmaBullets.prove_ipa" => (|| {
            if pos_args.len() != 2 {
                return Err("SigmaBullets.prove_ipa(a_vec, b_vec) expects 2 lists".to_string());
            }
            let (Value::List(a_vals), Value::List(b_vals)) = (&pos_args[0], &pos_args[1]) else {
                return Err("SigmaBullets.prove_ipa expects list arguments".to_string());
            };
            let mut a_norm = Vec::with_capacity(a_vals.len());
            for v in a_vals {
                a_norm.push(bigint_to_value(value_to_bigint(v)?));
            }
            let mut b_norm = Vec::with_capacity(b_vals.len());
            for v in b_vals {
                b_norm.push(bigint_to_value(value_to_bigint(v)?));
            }
            invoke_self_hosted_fn(
                MOD_ZK_HELPERS,
                "sigma_prove_ipa",
                vec![Value::List(a_norm), Value::List(b_norm)],
                session,
            )
        })(),
        "SigmaBullets.verify_ipa" => (|| {
            if pos_args.len() == 1 {
                invoke_self_hosted_fn(
                    MOD_ZK_HELPERS,
                    "sigma_verify_ipa",
                    vec![
                        pos_args[0].clone(),
                        Value::Bool(false),
                        Value::Bytes(Vec::new()),
                    ],
                    session,
                )
            } else if pos_args.len() == 2 {
                let commit_bytes = pos_args[0].as_bytes()?;
                invoke_self_hosted_fn(
                    MOD_ZK_HELPERS,
                    "sigma_verify_ipa",
                    vec![
                        pos_args[1].clone(),
                        Value::Bool(true),
                        Value::Bytes(commit_bytes),
                    ],
                    session,
                )
            } else {
                Err("SigmaBullets.verify_ipa(proof) expects 1 or 2 args".to_string())
            }
        })(),
        "merkle_root" => (|| {
            let leaves_val = pos_args
                .first()
                .ok_or("merkle_root(leaves) expects a list of leaves")?;
            if !matches!(leaves_val, Value::List(_) | Value::Tuple(_)) {
                return Err(format!(
                    "merkle_root expects a list of leaves, got {}",
                    leaves_val.type_name()
                ));
            }
            let device = find_named(named_args, "device")
                .and_then(|v| v.as_str().ok())
                .unwrap_or(session.opts.device.as_str())
                .to_string();
            if let Some(w) = crate::gpu_kernels::device_fallback_warning(&device) {
                if !session.warnings.contains(&w) {
                    session.warnings.push(w.clone());
                }
                session.logs.push(w);
            }
            invoke_self_hosted_fn(
                MOD_ZK_HELPERS,
                "merkle_root_eval",
                vec![leaves_val.clone()],
                session,
            )
        })(),
        "goldreich_levin_bit" => (|| {
            if pos_args.len() != 2 {
                return Err("goldreich_levin_bit(x, r) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_ZK_HELPERS,
                "goldreich_levin_bit_eval",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),

        // --- 11. Classical Ciphers (`classical.oven`) ---
        "std.classical.Caesar.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("Caesar.encrypt(text_or_nums, shift) expects 2 arguments".to_string());
            }
            let shift = pos_args[1].as_i128()?;
            invoke_self_hosted_fn(
                MOD_CLASSICAL,
                "shift_cipher_encrypt",
                vec![pos_args[0].clone(), Value::Int(shift)],
                session,
            )
        })(),
        "std.classical.Caesar.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("Caesar.decrypt(ct, shift) expects 2 arguments".to_string());
            }
            let shift = pos_args[1].as_i128()?;
            invoke_self_hosted_fn(
                MOD_CLASSICAL,
                "shift_cipher_decrypt",
                vec![pos_args[0].clone(), Value::Int(shift)],
                session,
            )
        })(),
        "std.classical.Vigenere.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("Vigenere.encrypt(text, key) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_CLASSICAL,
                "poly_shift_encrypt",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),
        "std.classical.Vigenere.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("Vigenere.decrypt(ct, key) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_CLASSICAL,
                "poly_shift_decrypt",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),
        "std.classical.Affine.encrypt" => (|| {
            if pos_args.len() != 3 {
                return Err("Affine.encrypt(text, a, b) expects 3 arguments".to_string());
            }
            let a = pos_args[1].as_i128()?;
            let b = pos_args[2].as_i128()?;
            invoke_self_hosted_fn(
                MOD_CLASSICAL,
                "affine_encrypt",
                vec![pos_args[0].clone(), Value::Int(a), Value::Int(b)],
                session,
            )
        })(),
        "std.classical.Affine.decrypt" => (|| {
            if pos_args.len() != 3 {
                return Err("Affine.decrypt(ct, a, b) expects 3 arguments".to_string());
            }
            let a = pos_args[1].as_i128()?;
            let b = pos_args[2].as_i128()?;
            invoke_self_hosted_fn(
                MOD_CLASSICAL,
                "affine_decrypt",
                vec![pos_args[0].clone(), Value::Int(a), Value::Int(b)],
                session,
            )
        })(),
        "std.classical.Substitution.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("Substitution.encrypt(text, perm26) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_CLASSICAL,
                "substitution_encrypt",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),
        "std.classical.Substitution.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("Substitution.decrypt(ct, perm26) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_CLASSICAL,
                "substitution_decrypt",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),
        "std.classical.Hill.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("Hill.encrypt(text, key_2x2) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_CLASSICAL,
                "hill_encrypt",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),
        "std.classical.Hill.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("Hill.decrypt(ct, key_2x2) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_CLASSICAL,
                "hill_decrypt",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),
        "std.classical.OTP.keygen" => (|| {
            if !pos_args.is_empty() || !named_args.is_empty() {
                return Err("OTP.keygen() expects no arguments".to_string());
            }
            invoke_self_hosted_fn(MOD_CLASSICAL, "otp_keygen", vec![], session)
        })(),
        "std.classical.OTP.encrypt" | "std.classical.OTP.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err(format!(
                    "{canonical_name}(data_bytes, key_bytes) expects 2 arguments"
                ));
            }
            let data = Value::Bytes(pos_args[0].as_bytes()?);
            let key = Value::Bytes(pos_args[1].as_bytes()?);
            invoke_self_hosted_fn(MOD_CLASSICAL, "otp_crypt", vec![data, key], session)
        })(),
        "std.classical.RailFence.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("RailFence.encrypt(pt, rails) expects 2 arguments".to_string());
            }
            let rails = usize::try_from(pos_args[1].as_i128()?)
                .map_err(|_| "RailFence rails must be a positive integer".to_string())?;
            invoke_self_hosted_fn(
                MOD_CLASSICAL,
                "rail_fence_encrypt",
                vec![pos_args[0].clone(), Value::Int(rails as i128)],
                session,
            )
        })(),
        "std.classical.RailFence.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err("RailFence.decrypt(ct, rails) expects 2 arguments".to_string());
            }
            let rails = usize::try_from(pos_args[1].as_i128()?)
                .map_err(|_| "RailFence rails must be a positive integer".to_string())?;
            invoke_self_hosted_fn(
                MOD_CLASSICAL,
                "rail_fence_decrypt",
                vec![pos_args[0].clone(), Value::Int(rails as i128)],
                session,
            )
        })(),

        // --- 12. Legacy Cipher & Mode Wrappers (`legacy_modes.oven`) ---
        "std.legacy.DoubleDES.encrypt" => (|| {
            if pos_args.len() != 3 {
                return Err(
                    "std.legacy.DoubleDES.encrypt(block_8, k1_8, k2_8) expects 3 arguments"
                        .to_string(),
                );
            }
            let b = Value::Bytes(pos_args[0].as_bytes()?);
            let k1 = Value::Bytes(pos_args[1].as_bytes()?);
            let k2 = Value::Bytes(pos_args[2].as_bytes()?);
            invoke_self_hosted_fn(
                MOD_LEGACY_MODES,
                "double_des_encrypt",
                vec![b, k1, k2],
                session,
            )
        })(),
        "std.legacy.DoubleDES.decrypt" => (|| {
            if pos_args.len() != 3 {
                return Err(
                    "std.legacy.DoubleDES.decrypt(block_8, k1_8, k2_8) expects 3 arguments"
                        .to_string(),
                );
            }
            let b = Value::Bytes(pos_args[0].as_bytes()?);
            let k1 = Value::Bytes(pos_args[1].as_bytes()?);
            let k2 = Value::Bytes(pos_args[2].as_bytes()?);
            invoke_self_hosted_fn(
                MOD_LEGACY_MODES,
                "double_des_decrypt",
                vec![b, k1, k2],
                session,
            )
        })(),
        "std.legacy.TripleDES.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err(
                    "std.legacy.TripleDES.encrypt(block_8, key_24_or_16) expects 2 arguments"
                        .to_string(),
                );
            }
            let b = Value::Bytes(pos_args[0].as_bytes()?);
            let k = Value::Bytes(pos_args[1].as_bytes()?);
            invoke_self_hosted_fn(MOD_LEGACY_MODES, "triple_des_encrypt", vec![b, k], session)
        })(),
        "std.legacy.TripleDES.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err(
                    "std.legacy.TripleDES.decrypt(block_8, key_24_or_16) expects 2 arguments"
                        .to_string(),
                );
            }
            let b = Value::Bytes(pos_args[0].as_bytes()?);
            let k = Value::Bytes(pos_args[1].as_bytes()?);
            invoke_self_hosted_fn(MOD_LEGACY_MODES, "triple_des_decrypt", vec![b, k], session)
        })(),
        "std.legacy.AES_ECB.encrypt" => (|| {
            if pos_args.len() != 2 {
                return Err(
                    "std.legacy.AES_ECB.encrypt(data, key_16) expects 2 arguments".to_string(),
                );
            }
            let d = Value::Bytes(pos_args[0].as_bytes()?);
            let k = Value::Bytes(pos_args[1].as_bytes()?);
            invoke_self_hosted_fn(MOD_LEGACY_MODES, "aes_block_encrypt", vec![d, k], session)
        })(),
        "std.legacy.AES_ECB.decrypt" => (|| {
            if pos_args.len() != 2 {
                return Err(
                    "std.legacy.AES_ECB.decrypt(data, key_16) expects 2 arguments".to_string(),
                );
            }
            let d = Value::Bytes(pos_args[0].as_bytes()?);
            let k = Value::Bytes(pos_args[1].as_bytes()?);
            invoke_self_hosted_fn(MOD_LEGACY_MODES, "aes_block_decrypt", vec![d, k], session)
        })(),
        "std.legacy.AES_CBC_NoMAC.encrypt" => (|| {
            if pos_args.len() != 3 {
                return Err(
                    "AES_CBC_NoMAC.encrypt(pt, key_16, iv_16) expects 3 arguments".to_string(),
                );
            }
            let pt = Value::Bytes(pos_args[0].as_bytes()?);
            let k = Value::Bytes(pos_args[1].as_bytes()?);
            let iv = Value::Bytes(pos_args[2].as_bytes()?);
            invoke_self_hosted_fn(
                MOD_LEGACY_MODES,
                "aes_cbc_nomac_encrypt",
                vec![pt, k, iv],
                session,
            )
        })(),
        "std.legacy.AES_CBC_NoMAC.decrypt" => (|| {
            if pos_args.len() != 3 {
                return Err(
                    "AES_CBC_NoMAC.decrypt(ct, key_16, iv_16) expects 3 arguments".to_string(),
                );
            }
            let ct = Value::Bytes(pos_args[0].as_bytes()?);
            let k = Value::Bytes(pos_args[1].as_bytes()?);
            let iv = Value::Bytes(pos_args[2].as_bytes()?);
            invoke_self_hosted_fn(
                MOD_LEGACY_MODES,
                "aes_cbc_nomac_decrypt",
                vec![ct, k, iv],
                session,
            )
        })(),
        "std.legacy.CBC_MAC.mac" => (|| {
            if pos_args.len() != 2 {
                return Err("CBC_MAC.mac(key_16, msg) expects 2 arguments".to_string());
            }
            let k = Value::Bytes(pos_args[0].as_bytes()?);
            let m = Value::Bytes(pos_args[1].as_bytes()?);
            invoke_self_hosted_fn(MOD_LEGACY_MODES, "cbc_mac_mac", vec![k, m], session)
        })(),
        "std.legacy.TextbookRSA.encrypt" | "std.legacy.TextbookRSA.decrypt" => (|| {
            if pos_args.len() != 3 {
                return Err(format!("{canonical_name}(x, exp, n) expects 3 arguments"));
            }
            let x = bigint_to_value(value_to_bigint(&pos_args[0])?);
            let exp = bigint_to_value(value_to_bigint(&pos_args[1])?);
            let n = bigint_to_value(value_to_bigint(&pos_args[2])?);
            invoke_self_hosted_fn(
                MOD_LEGACY_MODES,
                "textbook_rsa_crypt",
                vec![x, exp, n],
                session,
            )
        })(),

        // --- 13. Post-Quantum Lattice Time-Lock Puzzle (`pq_tlp.oven`) ---
        "LatticeTLP.setup" => (|| {
            if pos_args.len() > 2 {
                return Err("LatticeTLP.setup(n?, q?) expects 0, 1, or 2 arguments".to_string());
            }
            let n = match pos_args.first().or_else(|| find_named(named_args, "n")) {
                Some(Value::Unit) | None => 32i128,
                Some(v) => v.as_i128()?,
            };
            let q = match pos_args.get(1).or_else(|| find_named(named_args, "q")) {
                Some(Value::Unit) | None => 3329i128,
                Some(v) => v.as_i128()?,
            };
            invoke_self_hosted_fn(
                MOD_PQ_TLP,
                "ltlp_setup",
                vec![Value::Int(n), Value::Int(q)],
                session,
            )
        })(),
        "LatticeTLP.lock" => (|| {
            if pos_args.len() != 3 && pos_args.len() != 4 {
                return Err("LatticeTLP.lock(pp, msg, T, td?) expects 3 or 4 arguments".to_string());
            }
            let t = value_to_bigint(&pos_args[2])?
                .to_i128()
                .ok_or("LatticeTLP.lock T must be an integer")?;
            let (has_td, td_val) = match pos_args.get(3).or_else(|| find_named(named_args, "td")) {
                Some(Value::Unit) | None => (false, Value::Unit),
                Some(v) => (true, v.clone()),
            };
            invoke_self_hosted_fn(
                MOD_PQ_TLP,
                "ltlp_lock",
                vec![
                    pos_args[0].clone(),
                    pos_args[1].clone(),
                    Value::Int(t),
                    Value::Bool(has_td),
                    td_val,
                ],
                session,
            )
        })(),
        "LatticeTLP.unlock" => (|| {
            if pos_args.len() != 2 {
                return Err("LatticeTLP.unlock(pp, puzzle) expects 2 arguments".to_string());
            }
            invoke_self_hosted_fn(
                MOD_PQ_TLP,
                "ltlp_unlock",
                vec![pos_args[0].clone(), pos_args[1].clone()],
                session,
            )
        })(),
        "LatticeTLP.trapdoor_unlock" => (|| {
            if pos_args.len() != 3 {
                return Err(
                    "LatticeTLP.trapdoor_unlock(pp, td, puzzle) expects 3 arguments".to_string(),
                );
            }
            invoke_self_hosted_fn(
                MOD_PQ_TLP,
                "ltlp_trapdoor_unlock",
                vec![
                    pos_args[0].clone(),
                    pos_args[1].clone(),
                    pos_args[2].clone(),
                ],
                session,
            )
        })(),

        _ => return None,
    };
    Some(res)
}

// ===========================================================================
// Layer-0 Internal Helper Builtins (`__l0_*`) Called by Embedded `.oven` Modules
// ===========================================================================

/// Fast stack Montgomery 128-bit arithmetic for Layer-0 repeated squaring kernel (`VDF` & `TLP`).
#[derive(Clone, Copy)]
struct Mont128 {
    n: u128,
    n0: u64,
    n1: u64,
    n_prime: u64,
    r2: [u64; 2],
}

impl Mont128 {
    fn from_bigint(n_big: &BigInt) -> Option<Self> {
        let n = n_big.to_u128()?;
        if n < 3 || (n & 1) == 0 {
            return None;
        }
        let n0 = n as u64;
        let n1 = (n >> 64) as u64;
        let mut inv = 1u64;
        for _ in 0..6 {
            inv = inv.wrapping_mul(2u64.wrapping_sub(n0.wrapping_mul(inv)));
        }
        let n_prime = inv.wrapping_neg();
        let mut r2 = 0u128.wrapping_sub(n) % n;
        for _ in 0..128 {
            if r2 >= n - r2 {
                r2 -= n - r2;
            } else {
                r2 <<= 1;
            }
        }
        Some(Self {
            n,
            n0,
            n1,
            n_prime,
            r2: [r2 as u64, (r2 >> 64) as u64],
        })
    }

    #[inline(always)]
    fn mac_u64(a: u64, b: u64, c: u64, carry: u64) -> (u64, u64) {
        let r = (a as u128) + (b as u128) * (c as u128) + (carry as u128);
        (r as u64, (r >> 64) as u64)
    }

    #[inline(always)]
    fn adc_u64(a: u64, b: u64, carry: u64) -> (u64, u64) {
        let r = (a as u128) + (b as u128) + (carry as u128);
        (r as u64, (r >> 64) as u64)
    }

    #[inline(always)]
    fn mul(&self, a: [u64; 2], b: [u64; 2]) -> [u64; 2] {
        let (t0, c) = Self::mac_u64(0, a[0], b[0], 0);
        let (t1, t2) = Self::mac_u64(0, a[0], b[1], c);
        let m = t0.wrapping_mul(self.n_prime);
        let (_, c) = Self::mac_u64(t0, m, self.n0, 0);
        let (t0, c) = Self::mac_u64(t1, m, self.n1, c);
        let (t1, t2) = Self::adc_u64(t2, c, 0);

        let (t0, c) = Self::mac_u64(t0, a[1], b[0], 0);
        let (t1, c) = Self::mac_u64(t1, a[1], b[1], c);
        let (t2, t3) = Self::adc_u64(t2, c, 0);
        let m = t0.wrapping_mul(self.n_prime);
        let (_, c) = Self::mac_u64(t0, m, self.n0, 0);
        let (t0, c) = Self::mac_u64(t1, m, self.n1, c);
        let (t1, c) = Self::adc_u64(t2, c, 0);
        let t2 = t3 + c;

        let val = (t0 as u128) | ((t1 as u128) << 64);
        let res = if t2 != 0 || val >= self.n {
            val.wrapping_sub(self.n)
        } else {
            val
        };
        [res as u64, (res >> 64) as u64]
    }

    #[inline(always)]
    fn sqr(&self, a: [u64; 2]) -> [u64; 2] {
        self.mul(a, a)
    }

    #[inline]
    fn to_mont(&self, x: u128) -> [u64; 2] {
        let x = x % self.n;
        self.mul([x as u64, (x >> 64) as u64], self.r2)
    }

    #[inline]
    fn from_mont(&self, a: [u64; 2]) -> u128 {
        let r = self.mul(a, [1, 0]);
        (r[0] as u128) | ((r[1] as u128) << 64)
    }
}

fn seq_square_mod(g: &BigInt, t: u64, n: &BigInt) -> BigInt {
    let g_norm = mod_norm(g, n);
    if let Some(mont) = Mont128::from_bigint(n) {
        let mut cur = mont.to_mont(g_norm.to_u128().unwrap_or(0));
        for _ in 0..t {
            cur = mont.sqr(cur);
        }
        return BigInt::from(mont.from_mont(cur));
    }
    let mut cur = g_norm;
    for _ in 0..t {
        cur = (&cur * &cur) % n;
    }
    cur
}

fn wesolowski_pi_mod(g: &BigInt, l: &BigInt, t: u64, n: &BigInt) -> BigInt {
    let g_norm = mod_norm(g, n);
    if let Some(mont) = Mont128::from_bigint(n) {
        let g_m = mont.to_mont(g_norm.to_u128().unwrap_or(0));
        let mut pi_m = mont.to_mont(1);
        if let Some(l_u128) = l.to_u128() {
            let mut r = 1u128;
            for _ in 0..t {
                let hi = r >> 127;
                let r2 = r << 1;
                pi_m = mont.sqr(pi_m);
                if hi != 0 || r2 >= l_u128 {
                    r = r2.wrapping_sub(l_u128);
                    pi_m = mont.mul(pi_m, g_m);
                } else {
                    r = r2;
                }
            }
        } else {
            let mut r = BigInt::one();
            for _ in 0..t {
                r <<= 1;
                pi_m = mont.sqr(pi_m);
                if r >= *l {
                    r -= l;
                    pi_m = mont.mul(pi_m, g_m);
                }
            }
        }
        return BigInt::from(mont.from_mont(pi_m));
    }
    let mut pi = BigInt::one();
    if let Some(l_u128) = l.to_u128() {
        let mut r = 1u128;
        for _ in 0..t {
            let hi = r >> 127;
            let r2 = r << 1;
            pi = (&pi * &pi) % n;
            if hi != 0 || r2 >= l_u128 {
                r = r2.wrapping_sub(l_u128);
                pi = (&pi * &g_norm) % n;
            } else {
                r = r2;
            }
        }
    } else {
        let mut r = BigInt::one();
        for _ in 0..t {
            r <<= 1;
            pi = (&pi * &pi) % n;
            if r >= *l {
                r -= l;
                pi = (&pi * &g_norm) % n;
            }
        }
    }
    pi
}

fn encode_typed_msg_l0(v: &Value) -> Result<Vec<u8>, String> {
    match v {
        Value::Bytes(bs) => {
            let mut out = Vec::with_capacity(1 + bs.len());
            out.push(0x01);
            out.extend_from_slice(bs);
            Ok(out)
        }
        Value::Str(s) => {
            let mut out = Vec::with_capacity(1 + s.len());
            out.push(0x02);
            out.extend_from_slice(s.as_bytes());
            Ok(out)
        }
        Value::Int(n) => {
            let bi = BigInt::from(*n);
            let (sign, mag) = bi.to_bytes_be();
            let mut out = Vec::with_capacity(2 + mag.len());
            out.push(0x03);
            out.push(if sign == Sign::Minus { 1 } else { 0 });
            out.extend_from_slice(&mag);
            Ok(out)
        }
        Value::BigInt(bi) => {
            let (sign, mag) = bi.to_bytes_be();
            let mut out = Vec::with_capacity(2 + mag.len());
            out.push(0x03);
            out.push(if sign == Sign::Minus { 1 } else { 0 });
            out.extend_from_slice(&mag);
            Ok(out)
        }
        Value::Bool(b) => Ok(vec![0x04, if *b { 1 } else { 0 }]),
        other => {
            let bs = value_to_bytes_compact(other)?;
            let mut out = Vec::with_capacity(1 + bs.len());
            out.push(0x01);
            out.extend_from_slice(&bs);
            Ok(out)
        }
    }
}

fn decode_typed_msg_l0(raw: &[u8]) -> Value {
    let Some((&tag, payload)) = raw.split_first() else {
        return Value::Unit;
    };
    match tag {
        0x01 => Value::Bytes(payload.to_vec()),
        0x02 => std::str::from_utf8(payload)
            .map(|s| Value::Str(s.to_string()))
            .unwrap_or(Value::Unit),
        0x03 => {
            let Some((&neg, mag)) = payload.split_first() else {
                return Value::Unit;
            };
            let sign = if neg == 1 { Sign::Minus } else { Sign::Plus };
            let bi = if mag.is_empty() {
                BigInt::zero()
            } else {
                BigInt::from_bytes_be(sign, mag)
            };
            bigint_to_value(bi)
        }
        0x04 => payload
            .first()
            .map(|&b| Value::Bool(b != 0))
            .unwrap_or(Value::Unit),
        _ => Value::Unit,
    }
}

fn parse_recipient_ids_l0(v: &Value, n: usize) -> Result<Vec<Value>, String> {
    let items = match v {
        Value::List(xs) | Value::Set(xs) | Value::Tuple(xs) => xs,
        _ => {
            return Err("BroadcastEnc recipient_set must be a list or set of user IDs".to_string());
        }
    };
    let mut ids = BTreeSet::new();
    for item in items {
        let id = item.as_i128()?;
        if id < 1 || (id as usize) > n {
            return Err(format!("recipient user_id {id} out of range 1..={n}"));
        }
        ids.insert(id as usize);
    }
    Ok(ids.into_iter().map(|i| Value::Int(i as i128)).collect())
}

pub fn call_l0_helper(
    name: &str,
    pos_args: &[Value],
    session: &mut EvalSession,
) -> Option<Result<Value, String>> {
    let res = match name {
        "__l0_fail" => (|| {
            let msg = pos_args
                .first()
                .map(|v| match v {
                    Value::Str(s) => s.clone(),
                    other => other.to_display_string(),
                })
                .unwrap_or_else(|| "stdlib error".to_string());
            Err(msg)
        })(),
        "__l0_rand_bytes" => (|| {
            let n = pos_args
                .first()
                .ok_or("__l0_rand_bytes(n) expects 1 arg")?
                .as_i128()?;
            if n < 0 {
                return Err("__l0_rand_bytes length must be >= 0".to_string());
            }
            let mut buf = vec![0u8; n as usize];
            if !buf.is_empty() {
                session.rng.fill_bytes(&mut buf);
            }
            Ok(Value::Bytes(buf))
        })(),
        "__l0_zero_bytes" => (|| {
            let n = pos_args
                .first()
                .ok_or("__l0_zero_bytes(n) expects 1 arg")?
                .as_i128()?;
            if n < 0 {
                return Err("__l0_zero_bytes length must be >= 0".to_string());
            }
            Ok(Value::Bytes(vec![0u8; n as usize]))
        })(),
        "__l0_to_bytes" => (|| {
            let v = pos_args.first().ok_or("__l0_to_bytes(v) expects 1 arg")?;
            Ok(Value::Bytes(v.as_bytes()?))
        })(),
        "__l0_to_bytes_compact" => (|| {
            let v = pos_args
                .first()
                .ok_or("__l0_to_bytes_compact(v) expects 1 arg")?;
            Ok(Value::Bytes(value_to_bytes_compact(v)?))
        })(),
        "__l0_bit_len" => (|| {
            let bi = value_to_bigint(pos_args.first().ok_or("__l0_bit_len(x) expects 1 arg")?)?;
            Ok(Value::Int(bi.bits() as i128))
        })(),
        "__l0_bigint_be" => (|| {
            let bi = value_to_bigint(pos_args.first().ok_or("__l0_bigint_be(x) expects 1 arg")?)?;
            let (_, be) = bi.to_bytes_be();
            Ok(Value::Bytes(be))
        })(),
        "__l0_set_byte" => (|| {
            if pos_args.len() != 3 {
                return Err("__l0_set_byte(bs, idx, val) expects 3 args".to_string());
            }
            let mut bs = pos_args[0].as_bytes()?;
            let idx = pos_args[1].as_i128()? as usize;
            let val = pos_args[2].as_u8()?;
            if idx >= bs.len() {
                return Err(format!(
                    "__l0_set_byte index {idx} out of range {}",
                    bs.len()
                ));
            }
            bs[idx] = val;
            Ok(Value::Bytes(bs))
        })(),
        "__l0_ct_eq_bytes" => (|| {
            if pos_args.len() != 2 {
                return Err("__l0_ct_eq_bytes(a, b) expects 2 args".to_string());
            }
            let a = pos_args[0].as_bytes()?;
            let b = pos_args[1].as_bytes()?;
            if a.len() != b.len() {
                return Ok(Value::Bool(false));
            }
            let mut diff = 0u8;
            for (&x, &y) in a.iter().zip(b.iter()) {
                diff |= x ^ y;
            }
            let eq = ((diff as u16).wrapping_sub(1) >> 8) as u8 == 0xFF;
            Ok(Value::Bool(eq))
        })(),
        "__l0_ec_is_point" => (|| {
            let v = pos_args
                .first()
                .ok_or("__l0_ec_is_point(v) expects 1 arg")?;
            Ok(Value::Bool(crypto::is_ec_point(v)))
        })(),
        "__l0_ec_curve" => (|| {
            let v = pos_args.first().ok_or("__l0_ec_curve(v) expects 1 arg")?;
            if let Value::Map(m) = v {
                if let Some(Value::Str(c)) = m.get("curve") {
                    return Ok(Value::Str(c.clone()));
                }
            }
            Ok(Value::Str("Ristretto255".to_string()))
        })(),
        "__l0_ec_bytes" => (|| {
            let v = pos_args.first().ok_or("__l0_ec_bytes(pt) expects 1 arg")?;
            Ok(Value::Bytes(crypto::ec_point_to_bytes(v)?))
        })(),
        "__l0_ec_batch_mul_base" => (|| {
            let Value::List(xs) = pos_args
                .first()
                .ok_or("__l0_ec_batch_mul_base(scalars) expects 1 list arg")?
            else {
                return Err("__l0_ec_batch_mul_base expects a list of scalars".to_string());
            };
            let mut pts = Vec::with_capacity(xs.len());
            for item in xs {
                let s = value_to_bigint(item)?;
                pts.push(EdPoint::mul_base(&s));
            }
            Ok(Value::List(EdPoint::batch_to_values(&pts)))
        })(),
        "__l0_seq_square" => (|| {
            if pos_args.len() != 3 {
                return Err("__l0_seq_square(g, t, n) expects 3 args".to_string());
            }
            let g = value_to_bigint(&pos_args[0])?;
            let t = value_to_bigint(&pos_args[1])?
                .to_u64()
                .ok_or("__l0_seq_square t must be u64")?;
            let n = value_to_bigint(&pos_args[2])?;
            Ok(bigint_to_value(seq_square_mod(&g, t, &n)))
        })(),
        "__l0_wesolowski_pi" => (|| {
            if pos_args.len() != 4 {
                return Err("__l0_wesolowski_pi(g, l, t, n) expects 4 args".to_string());
            }
            let g = value_to_bigint(&pos_args[0])?;
            let l = value_to_bigint(&pos_args[1])?;
            let t = value_to_bigint(&pos_args[2])?
                .to_u64()
                .ok_or("__l0_wesolowski_pi t must be u64")?;
            let n = value_to_bigint(&pos_args[3])?;
            Ok(bigint_to_value(wesolowski_pi_mod(&g, &l, t, &n)))
        })(),
        "__l0_encode_typed_msg" => (|| {
            let v = pos_args
                .first()
                .ok_or("__l0_encode_typed_msg(v) expects 1 arg")?;
            Ok(Value::Bytes(encode_typed_msg_l0(v)?))
        })(),
        "__l0_decode_typed_msg" => (|| {
            let bs = pos_args
                .first()
                .ok_or("__l0_decode_typed_msg(bs) expects 1 arg")?
                .as_bytes()?;
            Ok(decode_typed_msg_l0(&bs))
        })(),
        "__l0_is_unit" => (|| {
            let v = pos_args.first().ok_or("__l0_is_unit(v) expects 1 arg")?;
            Ok(Value::Bool(matches!(v, Value::Unit)))
        })(),
        "__l0_is_bool" => (|| {
            let v = pos_args.first().ok_or("__l0_is_bool(v) expects 1 arg")?;
            Ok(Value::Bool(matches!(v, Value::Bool(_))))
        })(),
        "__l0_is_map" => (|| {
            let v = pos_args.first().ok_or("__l0_is_map(v) expects 1 arg")?;
            Ok(Value::Bool(matches!(v, Value::Map(_))))
        })(),
        "__l0_is_list" => (|| {
            let v = pos_args.first().ok_or("__l0_is_list(v) expects 1 arg")?;
            Ok(Value::Bool(matches!(v, Value::List(_))))
        })(),
        "__l0_has_key" => (|| {
            if pos_args.len() != 2 {
                return Err("__l0_has_key(map, key) expects 2 args".to_string());
            }
            let Value::Map(m) = &pos_args[0] else {
                return Ok(Value::Bool(false));
            };
            let k = pos_args[1].as_str()?;
            Ok(Value::Bool(m.contains_key(k)))
        })(),
        "__l0_empty_map" => Ok(Value::Map(BTreeMap::new())),
        "__l0_map_get" => (|| {
            if pos_args.len() != 2 {
                return Err("__l0_map_get(map, key) expects 2 args".to_string());
            }
            let Value::Map(m) = &pos_args[0] else {
                return Err("__l0_map_get expects map".to_string());
            };
            let k = pos_args[1].as_str()?;
            m.get(k)
                .cloned()
                .ok_or_else(|| format!("map missing key '{k}'"))
        })(),
        "__l0_map_set" => (|| {
            if pos_args.len() != 3 {
                return Err("__l0_map_set(map, key, val) expects 3 args".to_string());
            }
            let Value::Map(mut m) = pos_args[0].clone() else {
                return Err("__l0_map_set expects map".to_string());
            };
            let k = pos_args[1].as_str()?.to_string();
            m.insert(k, pos_args[2].clone());
            Ok(Value::Map(m))
        })(),
        "__l0_sort_unique_ints" => (|| {
            if pos_args.len() != 2 {
                return Err("__l0_sort_unique_ints(set, n) expects 2 args".to_string());
            }
            let n = pos_args[1].as_i128()? as usize;
            Ok(Value::List(parse_recipient_ids_l0(&pos_args[0], n)?))
        })(),
        "__l0_try_sort_unique_ints" => (|| {
            if pos_args.len() != 2 {
                return Err("__l0_try_sort_unique_ints(set, n) expects 2 args".to_string());
            }
            let n = pos_args[1].as_i128()? as usize;
            match parse_recipient_ids_l0(&pos_args[0], n) {
                Ok(ids) => Ok(Value::Tuple(vec![Value::Bool(true), Value::List(ids)])),
                Err(_) => Ok(Value::Tuple(vec![
                    Value::Bool(false),
                    Value::List(Vec::new()),
                ])),
            }
        })(),
        "__l0_unpack_adaptor_presig" => (|| {
            let v = pos_args
                .first()
                .ok_or("__l0_unpack_adaptor_presig(v) expects 1 arg")?;
            let parsed = match v {
                Value::Map(m) => (|| -> Result<(Value, Value, Value), String> {
                    let r = m.get("R").ok_or("missing R")?.clone();
                    let t = m.get("T").ok_or("missing T")?.clone();
                    let s_hat =
                        bigint_to_value(value_to_bigint(m.get("s_hat").ok_or("missing s_hat")?)?);
                    Ok((r, t, s_hat))
                })(),
                Value::Tuple(xs) | Value::List(xs) if xs.len() == 3 => (|| {
                    Ok((
                        xs[0].clone(),
                        xs[1].clone(),
                        bigint_to_value(value_to_bigint(&xs[2])?),
                    ))
                })(),
                _ => Err("bad".to_string()),
            };
            match parsed {
                Ok((r, t, s)) => Ok(Value::Tuple(vec![Value::Bool(true), r, t, s])),
                Err(_) => Ok(Value::Tuple(vec![
                    Value::Bool(false),
                    Value::Unit,
                    Value::Unit,
                    Value::Int(0),
                ])),
            }
        })(),
        "__l0_unpack_schnorr_sig" => (|| {
            let v = pos_args
                .first()
                .ok_or("__l0_unpack_schnorr_sig(v) expects 1 arg")?;
            let parsed = match v {
                Value::Tuple(t) | Value::List(t) if t.len() == 2 => {
                    (|| -> Result<(Value, Value), String> {
                        Ok((t[0].clone(), bigint_to_value(value_to_bigint(&t[1])?)))
                    })()
                }
                Value::Map(m) => (|| -> Result<(Value, Value), String> {
                    let r = m.get("R").ok_or("missing R")?.clone();
                    let z = bigint_to_value(value_to_bigint(
                        m.get("z").or_else(|| m.get("s")).ok_or("missing z/s")?,
                    )?);
                    Ok((r, z))
                })(),
                _ => Err("bad".to_string()),
            };
            match parsed {
                Ok((r, z)) => Ok(Value::Tuple(vec![Value::Bool(true), r, z])),
                Err(_) => Ok(Value::Tuple(vec![
                    Value::Bool(false),
                    Value::Unit,
                    Value::Int(0),
                ])),
            }
        })(),
        "__l0_is_str" => (|| {
            let v = pos_args.first().ok_or("__l0_is_str(v) expects 1 arg")?;
            Ok(Value::Bool(matches!(v, Value::Str(_))))
        })(),
        "__l0_is_bytes" => (|| {
            let v = pos_args.first().ok_or("__l0_is_bytes(v) expects 1 arg")?;
            Ok(Value::Bool(matches!(v, Value::Bytes(_))))
        })(),
        "__l0_is_tuple" => (|| {
            let v = pos_args.first().ok_or("__l0_is_tuple(v) expects 1 arg")?;
            Ok(Value::Bool(matches!(v, Value::Tuple(_))))
        })(),
        "__l0_str_to_bytes" => (|| {
            let s = pos_args
                .first()
                .ok_or("__l0_str_to_bytes(s) expects 1 arg")?
                .as_str()?;
            Ok(Value::Bytes(s.as_bytes().to_vec()))
        })(),
        "__l0_bytes_to_str" => (|| {
            let bs = pos_args
                .first()
                .ok_or("__l0_bytes_to_str(bs) expects 1 arg")?
                .as_bytes()?;
            String::from_utf8(bs)
                .map(Value::Str)
                .map_err(|e| format!("__l0_bytes_to_str: invalid UTF-8: {e}"))
        })(),
        "__l0_str_chars" => (|| {
            let s = pos_args
                .first()
                .ok_or("__l0_str_chars(s) expects 1 arg")?
                .as_str()?;
            Ok(Value::List(
                s.chars().map(|c| Value::Str(c.to_string())).collect(),
            ))
        })(),
        "__l0_join_str" => (|| {
            let Value::List(xs) = pos_args
                .first()
                .ok_or("__l0_join_str(list) expects 1 arg")?
            else {
                return Err("__l0_join_str expects a List".to_string());
            };
            let mut out = String::new();
            for x in xs {
                match x {
                    Value::Str(s) => out.push_str(s),
                    other => out.push_str(&other.to_display_string()),
                }
            }
            Ok(Value::Str(out))
        })(),
        "__l0_value_key_string" => (|| {
            let v = pos_args
                .first()
                .ok_or("__l0_value_key_string(v) expects 1 arg")?;
            Ok(Value::Str(value_key_string(v)))
        })(),
        "__l0_values_equal" => (|| {
            if pos_args.len() != 2 {
                return Err("__l0_values_equal(a, b) expects 2 args".to_string());
            }
            Ok(Value::Bool(values_equal(&pos_args[0], &pos_args[1])))
        })(),
        "__l0_list_set" => (|| {
            if pos_args.len() != 3 {
                return Err("__l0_list_set(list, idx, val) expects 3 args".to_string());
            }
            let Value::List(mut xs) = pos_args[0].clone() else {
                return Err("__l0_list_set expects a List".to_string());
            };
            let idx = usize::try_from(pos_args[1].as_i128()?)
                .map_err(|_| "__l0_list_set index must be non-negative".to_string())?;
            if idx >= xs.len() {
                return Err(format!(
                    "__l0_list_set index {idx} out of range {}",
                    xs.len()
                ));
            }
            xs[idx] = pos_args[2].clone();
            Ok(Value::List(xs))
        })(),
        "__l0_map_entries" => (|| {
            let Value::Map(m) = pos_args
                .first()
                .ok_or("__l0_map_entries(map) expects 1 arg")?
            else {
                return Err("__l0_map_entries expects a Map".to_string());
            };
            Ok(Value::List(
                m.iter()
                    .map(|(k, v)| Value::Tuple(vec![Value::Str(k.clone()), v.clone()]))
                    .collect(),
            ))
        })(),
        "__l0_try_parse_int" => (|| {
            let s = pos_args
                .first()
                .ok_or("__l0_try_parse_int(s) expects 1 arg")?
                .as_str()?;
            match s.parse::<i128>() {
                Ok(n) => Ok(Value::Tuple(vec![Value::Bool(true), Value::Int(n)])),
                Err(_) => Ok(Value::Tuple(vec![Value::Bool(false), Value::Int(0)])),
            }
        })(),
        "__l0_to_bigint_le_bytes" => (|| {
            let bi = value_to_bigint(
                pos_args
                    .first()
                    .ok_or("__l0_to_bigint_le_bytes(x) expects 1 arg")?,
            )?;
            let (_, le) = bi.to_bytes_le();
            Ok(Value::Bytes(le))
        })(),
        "__l0_popcount_byte" => (|| {
            let v = pos_args
                .first()
                .ok_or("__l0_popcount_byte(b) expects 1 arg")?
                .as_i128()?;
            let b = (v & 0xff) as u8;
            Ok(Value::Int(b.count_ones() as i128))
        })(),
        "__l0_matrix_2x2_flat" => (|| {
            let v = pos_args
                .first()
                .ok_or("__l0_matrix_2x2_flat(key) expects 1 arg")?;
            let parsed: Result<[i128; 4], String> = match v {
                Value::Matrix {
                    rows: 2,
                    cols: 2,
                    data,
                    ..
                } if data.len() == 4 => (|| {
                    Ok([
                        data[0].as_i128()?,
                        data[1].as_i128()?,
                        data[2].as_i128()?,
                        data[3].as_i128()?,
                    ])
                })(),
                Value::List(rows) if rows.len() == 2 => match (&rows[0], &rows[1]) {
                    (Value::List(r0), Value::List(r1)) if r0.len() == 2 && r1.len() == 2 => {
                        (|| {
                            Ok([
                                r0[0].as_i128()?,
                                r0[1].as_i128()?,
                                r1[0].as_i128()?,
                                r1[1].as_i128()?,
                            ])
                        })()
                    }
                    _ => Err("not 2x2".to_string()),
                },
                Value::List(flat) if flat.len() == 4 => (|| {
                    Ok([
                        flat[0].as_i128()?,
                        flat[1].as_i128()?,
                        flat[2].as_i128()?,
                        flat[3].as_i128()?,
                    ])
                })(),
                _ => Err("not 2x2".to_string()),
            };
            match parsed {
                Ok([a, b, c, d]) => Ok(Value::Tuple(vec![
                    Value::Bool(true),
                    Value::List(vec![
                        Value::Int(a),
                        Value::Int(b),
                        Value::Int(c),
                        Value::Int(d),
                    ]),
                ])),
                Err(_) => Ok(Value::Tuple(vec![
                    Value::Bool(false),
                    Value::List(Vec::new()),
                ])),
            }
        })(),
        "__l0_ec_ristretto_bsgs" => (|| {
            if pos_args.len() != 2 {
                return Err("__l0_ec_ristretto_bsgs(target_pt, bound) expects 2 args".to_string());
            }
            let target = EdPoint::from_value(&pos_args[0])?;
            let bound = i64::try_from(pos_args[1].as_i128()?)
                .map_err(|_| "__l0_ec_ristretto_bsgs bound out of i64 range".to_string())?;
            match crate::stdlib::frontier::ipfe_bsgs_solve(target, bound) {
                Some(val) => Ok(Value::Tuple(vec![
                    Value::Bool(true),
                    Value::Int(val as i128),
                ])),
                None => Ok(Value::Tuple(vec![Value::Bool(false), Value::Int(0)])),
            }
        })(),
        "__l0_ec_batch_ipfe_enc" => (|| {
            if pos_args.len() != 3 {
                return Err("__l0_ec_batch_ipfe_enc(h_list, x_list, r) expects 3 args".to_string());
            }
            let Value::List(h_vals) = &pos_args[0] else {
                return Err("__l0_ec_batch_ipfe_enc expects h_list as List".to_string());
            };
            let Value::List(x_vals) = &pos_args[1] else {
                return Err("__l0_ec_batch_ipfe_enc expects x_list as List".to_string());
            };
            if h_vals.len() != x_vals.len() {
                return Err("__l0_ec_batch_ipfe_enc length mismatch".to_string());
            }
            let r = value_to_bigint(&pos_args[2])?;
            let g_pt = EdPoint::generator();
            let mut pts = Vec::with_capacity(h_vals.len() + 1);
            pts.push(EdPoint::mul_base(&r));
            for (hv, xv) in h_vals.iter().zip(x_vals.iter()) {
                let h_i = EdPoint::from_value(hv)?;
                let x_i = value_to_bigint(xv)?;
                let rh_i = h_i.mul_scalar(&r);
                let gx_i = g_pt.mul_public_scalar(&x_i);
                pts.push(rh_i.add(gx_i));
            }
            let mut vals = EdPoint::batch_to_values(&pts);
            let ct0 = vals.remove(0);
            Ok(Value::Tuple(vec![ct0, Value::List(vals)]))
        })(),
        "__l0_ec_ristretto_msm" => (|| {
            if pos_args.len() != 2 {
                return Err("__l0_ec_ristretto_msm(scalars, pts) expects 2 args".to_string());
            }
            let Value::List(scalars) = &pos_args[0] else {
                return Err("__l0_ec_ristretto_msm expects scalars as List".to_string());
            };
            let Value::List(pts) = &pos_args[1] else {
                return Err("__l0_ec_ristretto_msm expects pts as List".to_string());
            };
            if scalars.len() != pts.len() {
                return Err("__l0_ec_ristretto_msm length mismatch".to_string());
            }
            let mut acc = EdPoint::ID;
            for (sv, pv) in scalars.iter().zip(pts.iter()) {
                let s = value_to_bigint(sv)?;
                if s.is_zero() {
                    continue;
                }
                let pt = EdPoint::from_value(pv)?;
                if s.is_one() {
                    acc = acc.add(pt);
                } else {
                    acc = acc.add(pt.mul_public_scalar(&s));
                }
            }
            Ok(acc.to_value())
        })(),
        "__l0_ec_ed_encode" => (|| {
            let v = pos_args
                .first()
                .ok_or("__l0_ec_ed_encode(pt) expects 1 arg")?;
            Ok(Value::Bytes(crypto::ed_encode_value_point(v)?.to_vec()))
        })(),
        "__l0_ec_ed_decode_subgroup" => (|| {
            let bs = pos_args
                .first()
                .ok_or("__l0_ec_ed_decode_subgroup(bs) expects 1 arg")?
                .as_bytes()?;
            match crypto::ed_decode_subgroup_to_value(&bs) {
                Ok(pt) => Ok(Value::Tuple(vec![Value::Bool(true), pt])),
                Err(_) => Ok(Value::Tuple(vec![Value::Bool(false), Value::Unit])),
            }
        })(),
        "__l0_ec_hash_to_ristretto" => (|| {
            let dom = pos_args
                .first()
                .ok_or("__l0_ec_hash_to_ristretto(domain_bytes) expects 1 arg")?
                .as_bytes()?;
            Ok(crypto::hash_to_ristretto_value(&dom))
        })(),
        "__l0_cache_get" => (|| {
            let key = pos_args
                .first()
                .ok_or("__l0_cache_get(key_bytes) expects 1 arg")?
                .as_bytes()?;
            let hit = PURE_MEMO_CACHE.with(|c| c.borrow().get(&key).cloned());
            match hit {
                Some(v) => Ok(Value::Tuple(vec![Value::Bool(true), v])),
                None => Ok(Value::Tuple(vec![Value::Bool(false), Value::Unit])),
            }
        })(),
        "__l0_cache_set" => (|| {
            if pos_args.len() != 2 {
                return Err("__l0_cache_set(key_bytes, val) expects 2 args".to_string());
            }
            let key = pos_args[0].as_bytes()?;
            let val = pos_args[1].clone();
            PURE_MEMO_CACHE.with(|c| {
                let mut map = c.borrow_mut();
                if map.len() >= 64 {
                    map.clear();
                }
                map.insert(key, val);
            });
            Ok(Value::Unit)
        })(),
        "__l0_bls_multi_pairing" => (|| {
            if pos_args.len() != 2 {
                return Err("__l0_bls_multi_pairing(g1_list, g2_list) expects 2 args".to_string());
            }
            let Value::List(g1_vals) = &pos_args[0] else {
                return Err("__l0_bls_multi_pairing expects g1_list as List".to_string());
            };
            let Value::List(g2_vals) = &pos_args[1] else {
                return Err("__l0_bls_multi_pairing expects g2_list as List".to_string());
            };
            if g1_vals.len() != g2_vals.len() {
                return Err("__l0_bls_multi_pairing length mismatch".to_string());
            }
            let mut g1s = Vec::with_capacity(g1_vals.len());
            let mut g2s = Vec::with_capacity(g2_vals.len());
            for v in g1_vals {
                g1s.push(crypto::value_to_bls_g1_affine(v)?);
            }
            for v in g2_vals {
                g2s.push(crypto::value_to_bls_g2_affine(v)?);
            }
            let gt = Bls12_381::multi_pairing(g1s, g2s);
            Ok(crypto::make_bls_gt_point(gt))
        })(),
        "__l0_bls_gt_bytes" => (|| {
            let v = pos_args
                .first()
                .ok_or("__l0_bls_gt_bytes(gt) expects 1 arg")?;
            Ok(Value::Bytes(crypto::serialize_bls_gt_bytes(v)?))
        })(),
        "__l0_bls_is_g1" => (|| {
            let v = pos_args.first().ok_or("__l0_bls_is_g1(v) expects 1 arg")?;
            Ok(Value::Bool(crypto::value_to_bls_g1_affine(v).is_ok()))
        })(),
        "__l0_bls_is_g2" => (|| {
            let v = pos_args.first().ok_or("__l0_bls_is_g2(v) expects 1 arg")?;
            Ok(Value::Bool(crypto::value_to_bls_g2_affine(v).is_ok()))
        })(),
        "__l0_merkle_blake3_parallel" => (|| {
            let v = pos_args
                .first()
                .ok_or("__l0_merkle_blake3_parallel(leaves) expects 1 arg")?;
            let items = match v {
                Value::List(xs) | Value::Tuple(xs) => xs,
                other => {
                    return Err(format!(
                        "__l0_merkle_blake3_parallel expects a list of leaves, got {}",
                        other.type_name()
                    ));
                }
            };
            let mut leaves_bytes = Vec::with_capacity(items.len());
            for item in items {
                leaves_bytes.push(value_to_bytes_compact(item)?);
            }
            Ok(Value::Bytes(crate::gpu_kernels::merkle_root_blake3(
                &leaves_bytes,
            )))
        })(),
        "__l0_des_block" => (|| {
            if pos_args.len() != 3 {
                return Err("__l0_des_block(block8, key8, decrypt_bool) expects 3 args".to_string());
            }
            let blk: [u8; 8] = pos_args[0]
                .as_bytes()?
                .try_into()
                .map_err(|_| "__l0_des_block requires an 8-byte block".to_string())?;
            let key: [u8; 8] = pos_args[1]
                .as_bytes()?
                .try_into()
                .map_err(|_| "__l0_des_block requires an 8-byte key".to_string())?;
            let decrypt = pos_args[2].as_bool()?;
            Ok(Value::Bytes(
                crate::stdlib::legacy::des_block(blk, key, decrypt).to_vec(),
            ))
        })(),
        "__l0_repeat_byte" => (|| {
            if pos_args.len() != 2 {
                return Err("__l0_repeat_byte(byte_val, count) expects 2 args".to_string());
            }
            let b = pos_args[0].as_u8()?;
            let n = usize::try_from(pos_args[1].as_i128()?)
                .map_err(|_| "__l0_repeat_byte count must be non-negative".to_string())?;
            Ok(Value::Bytes(vec![b; n]))
        })(),
        "__l0_concat_bytes" => (|| {
            let Value::List(parts) = pos_args
                .first()
                .ok_or("__l0_concat_bytes(parts) expects 1 List arg")?
            else {
                return Err("__l0_concat_bytes expects a List".to_string());
            };
            let mut total = 0usize;
            for p in parts {
                if let Value::Bytes(bs) = p {
                    total += bs.len();
                }
            }
            let mut out = Vec::with_capacity(total);
            for p in parts {
                match p {
                    Value::Bytes(bs) => out.extend_from_slice(bs),
                    other => out.extend_from_slice(&other.as_bytes()?),
                }
            }
            Ok(Value::Bytes(out))
        })(),
        "__l0_sw_pke_register_obf" => (|| {
            if pos_args.len() != 1 {
                return Err("__l0_sw_pke_register_obf(k_32) expects 1 arg".to_string());
            }
            let k_vec = pos_args[0].as_bytes()?;
            if k_vec.len() != 32 {
                return Err("__l0_sw_pke_register_obf expects 32-byte key".to_string());
            }
            let mut k = [0u8; 32];
            k.copy_from_slice(&k_vec);
            let handle = crate::stdlib::frontier::sw_pke_register_obf_program(&k);
            Ok(Value::Bytes(handle.to_vec()))
        })(),
        "__l0_sw_pke_eval_obf" => (|| {
            if pos_args.len() != 2 {
                return Err("__l0_sw_pke_eval_obf(handle_32, r_16) expects 2 args".to_string());
            }
            let handle_vec = pos_args[0].as_bytes()?;
            let handle = crate::stdlib::frontier::sw_pke_has_obf_program(&handle_vec)?;
            let r_vec = pos_args[1].as_bytes()?;
            let (t, pad_key) = crate::stdlib::frontier::sw_pke_eval_obf_program(&handle, &r_vec)?;
            Ok(Value::Tuple(vec![
                Value::Bytes(t.to_vec()),
                Value::Bytes(pad_key.to_vec()),
            ]))
        })(),
        "__l0_sha256_2" => (|| {
            if pos_args.len() != 2 {
                return Err("__l0_sha256_2(a, b) expects 2 args".to_string());
            }
            let mut h = Sha256::new();
            match &pos_args[0] {
                Value::Bytes(bs) => h.update(bs),
                Value::Str(s) => h.update(s.as_bytes()),
                other => h.update(&other.as_bytes()?),
            }
            match &pos_args[1] {
                Value::Bytes(bs) => h.update(bs),
                Value::Str(s) => h.update(s.as_bytes()),
                other => h.update(&other.as_bytes()?),
            }
            Ok(Value::Bytes(h.finalize().to_vec()))
        })(),
        "__l0_ggm_chain" => (|| {
            if pos_args.len() != 3 {
                return Err(
                    "__l0_ggm_chain(seed_32, path_16, start_depth) expects 3 args".to_string(),
                );
            }
            let seed_bs = pos_args[0].as_bytes()?;
            let path_bs = pos_args[1].as_bytes()?;
            let start = usize::try_from(pos_args[2].as_i128()?)
                .map_err(|_| "__l0_ggm_chain start_depth must be non-negative".to_string())?;
            if seed_bs.len() != 32 || path_bs.len() != 16 || start > 128 {
                return Err("__l0_ggm_chain invalid seed/path/start_depth".to_string());
            }
            let mut cur = [0u8; 32];
            cur.copy_from_slice(&seed_bs);
            for d in start..128 {
                let bit = (path_bs[d >> 3] >> (7 - (d & 7))) & 1;
                let mut h = Sha256::new();
                if bit == 0 {
                    h.update(b"ProofOven::GGM::L::");
                } else {
                    h.update(b"ProofOven::GGM::R::");
                }
                h.update(cur);
                cur = h.finalize().into();
            }
            Ok(Value::Bytes(cur.to_vec()))
        })(),
        "__l0_lwe_seq_chain" => (|| {
            if pos_args.len() != 5 {
                return Err("__l0_lwe_seq_chain(seed_A, v0, T, n, q) expects 5 args".to_string());
            }
            let seed_a = pos_args[0].as_bytes()?;
            if seed_a.len() != 32 {
                return Err("__l0_lwe_seq_chain requires 32-byte seed_A".to_string());
            }
            let Value::List(v0_vals) = &pos_args[1] else {
                return Err("__l0_lwe_seq_chain expects v0 as List".to_string());
            };
            let t = u64::try_from(pos_args[2].as_i128()?)
                .map_err(|_| "__l0_lwe_seq_chain T must be non-negative".to_string())?;
            let n = usize::try_from(pos_args[3].as_i128()?)
                .map_err(|_| "__l0_lwe_seq_chain n must be positive".to_string())?;
            let q = u64::try_from(pos_args[4].as_i128()?)
                .map_err(|_| "__l0_lwe_seq_chain q must be positive".to_string())?;
            if !(4..=256).contains(&n) {
                return Err("__l0_lwe_seq_chain requires 4 <= n <= 256".to_string());
            }
            if !(17..=1_073_741_823).contains(&q) {
                return Err("__l0_lwe_seq_chain requires 17 <= q <= 1073741823".to_string());
            }
            if t > 100_000 {
                return Err("__l0_lwe_seq_chain T exceeds limit (100000)".to_string());
            }
            if v0_vals.len() != n {
                return Err("__l0_lwe_seq_chain v0 length must equal n".to_string());
            }

            let mut cur = Vec::with_capacity(n);
            for item in v0_vals {
                let raw = item.as_i128()?;
                let m = raw.rem_euclid(q as i128) as u64;
                cur.push(m);
            }

            // Derive public negacyclic Ring-LWE row `a_row` and LWR offset `b_vec` deterministically from seed_A.
            let derive_zq = |domain: &[u8]| -> Vec<u64> {
                let mut vec = Vec::with_capacity(n);
                let mut blk_idx = 0u32;
                let mut pre = Vec::with_capacity(domain.len() + 32 + 12);
                while vec.len() < n {
                    pre.clear();
                    pre.extend_from_slice(domain);
                    pre.extend_from_slice(&seed_a);
                    pre.extend_from_slice(&(n as u32).to_be_bytes());
                    pre.extend_from_slice(&(q as u32).to_be_bytes());
                    pre.extend_from_slice(&blk_idx.to_be_bytes());
                    let digest = crypto::sha3_256_bytes(&pre);
                    for chunk in digest.chunks_exact(4) {
                        if vec.len() >= n {
                            break;
                        }
                        let w = u32::from_be_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]) as u64;
                        vec.push(w % q);
                    }
                    blk_idx += 1;
                }
                vec
            };

            let a_row = derive_zq(b"ProofOven::LatticeTLP::A::");
            let b_vec = derive_zq(b"ProofOven::LatticeTLP::B::");
            let q128 = q as u128;
            let mut next = vec![0u64; n];

            // T sequential iterated negacyclic Ring-LWE + non-linear LWR-rounding steps.
            for step in 0..t {
                let step_mix = (step + 1) % q;
                for i in 0..n {
                    let mut pos: u128 = 0;
                    let mut neg: u128 = 0;
                    for k in 0..=i {
                        pos += (a_row[i - k] as u128) * (cur[k] as u128);
                    }
                    for k in (i + 1)..n {
                        neg += (a_row[n + i - k] as u128) * (cur[k] as u128);
                    }
                    let p_mod = (pos % q128) as u64;
                    let n_mod = (neg % q128) as u64;
                    let u_i = if p_mod >= n_mod {
                        p_mod - n_mod
                    } else {
                        q - (n_mod - p_mod)
                    };
                    let x = (u_i + b_vec[i] + step_mix) % q;
                    let sq = ((x as u128 * x as u128) % q128) as u64;
                    let rnd = x >> 2;
                    next[i] = (x + sq + rnd) % q;
                }
                std::mem::swap(&mut cur, &mut next);
            }

            Ok(Value::List(
                cur.into_iter().map(|v| Value::Int(v as i128)).collect(),
            ))
        })(),
        _ => return None,
    };
    Some(res)
}

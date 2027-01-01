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


mod dispatch;
mod dispatch_core;
mod dispatch_frontier_adv;
mod dispatch_frontier_modes;
mod dispatch_legacy_pq;
mod dispatch_oram_zk;
mod l0_helpers_core;
mod l0_helpers_crypto;
mod l0_math;
mod namespaces;
mod registry;
mod runtime;
mod scheme_tables;

pub use dispatch::{call, call_rust_reference, is_self_hosted_builtin};
pub use l0_helpers_core::call_l0_helper;
pub use namespaces::{
    abe_namespace, adaptor_sig_namespace, aes_cfb_namespace, aes_cmac_namespace,
    aes_ctr_namespace, aes_ofb_namespace, broadcast_enc_namespace, classical_namespace,
    elgamal_namespace, frost_namespace, goldwasser_micali_namespace, io_namespace, ipfe_namespace,
    lattice_tlp_namespace, legacy_namespace, make_layer1_fn, otp_namespace, paillier_namespace,
    path_oram_namespace, punctured_prf_namespace, rabin_namespace, rsa_oaep_namespace,
    rsa_pss_namespace, shamir_namespace, sigma_bullets_namespace, std_proto_namespace,
    tlp_namespace, traitor_tracing_namespace, vdf_namespace, zkp_namespace,
};
pub use registry::{
    list_self_hosted_modules, SelfHostedModuleSpec, SRC_AES_MODES, SRC_CLASSICAL, SRC_ELGAMAL,
    SRC_FRONTIER_ADV, SRC_FRONTIER_MODES, SRC_HMAC_SHA256, SRC_LEGACY_MODES, SRC_PQ_TLP,
    SRC_PROTOCOLS, SRC_RABIN_GM_PAILLIER, SRC_RSA_PADDING, SRC_SHAMIR, SRC_ZK_HELPERS,
};
pub use runtime::{
    current_mode, inject_l0_helpers, set_mode, verify_all_modules_vm_compiled, with_mode,
    SelfHostedMode,
};

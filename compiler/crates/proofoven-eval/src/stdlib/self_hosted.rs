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
//!
//! Each `.oven` module is embedded via `include_str!` (zero filesystem dependency, 100% `wasm32`-clean)
//! and lazily parsed + compiled ONCE into cached VM bytecode (`OnceLock<CompiledStdModule>`).

use crate::eval::{EvalSession, FnDef};
use crate::stdlib::crypto::{self, EdPoint};
use crate::stdlib::math::{mod_inv_big, mod_norm};
use crate::stdlib::{
    bigint_to_value, default_field_prime, make_builtin_fn, make_namespace, value_to_bigint,
    value_to_bytes_compact,
};
use crate::value::{EvalOptions, Value};
use crate::vm::BytecodeChunk;
use num_bigint::{BigInt, Sign};
use num_traits::{One, ToPrimitive, Zero};
use rand::RngCore;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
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

const MOD_HMAC: usize = 0;
const MOD_AES_MODES: usize = 1;
const MOD_SHAMIR: usize = 2;
const MOD_ELGAMAL: usize = 3;
const MOD_RABIN_GM_PAILLIER: usize = 4;
const MOD_RSA_PADDING: usize = 5;
const MOD_FRONTIER_MODES: usize = 6;
const NUM_MODULES: usize = 8;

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
];

impl CompiledStdModule {
    fn compile(spec: &SelfHostedModuleSpec) -> Self {
        let ast = proofoven_syntax::parse(spec.source).unwrap_or_else(|errs| {
            panic!(
                "self-hosted stdlib module '{}' failed to parse: {errs:?}",
                spec.file_name
            )
        });
        let mut s = EvalSession::new(EvalOptions::default()).with_vm(true);
        if let Some(root) = s.scopes.first_mut() {
            for &h in L0_HELPER_NAMES {
                root.insert(h.to_string(), make_builtin_fn(h));
            }
        }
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
];

fn compiled_module(mod_idx: usize) -> &'static CompiledStdModule {
    COMPILED_MODS[mod_idx].get_or_init(|| CompiledStdModule::compile(&SELF_HOSTED_MODULES[mod_idx]))
}

thread_local! {
    static MODULE_SESSION_POOL: RefCell<[Option<EvalSession>; NUM_MODULES]> = RefCell::new([
        None, None, None, None, None, None, None, None
    ]);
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
    make_namespace(
        "AES_CTR",
        vec![
            ("encrypt", make_layer1_fn("AES_CTR.encrypt")),
            ("decrypt", make_layer1_fn("AES_CTR.decrypt")),
        ],
    )
}

pub fn aes_ofb_namespace() -> Value {
    make_namespace(
        "AES_OFB",
        vec![
            ("encrypt", make_layer1_fn("AES_OFB.encrypt")),
            ("decrypt", make_layer1_fn("AES_OFB.decrypt")),
        ],
    )
}

pub fn aes_cfb_namespace() -> Value {
    make_namespace(
        "AES_CFB",
        vec![
            ("encrypt", make_layer1_fn("AES_CFB.encrypt")),
            ("decrypt", make_layer1_fn("AES_CFB.decrypt")),
        ],
    )
}

pub fn aes_cmac_namespace() -> Value {
    make_namespace(
        "AES_CMAC",
        vec![
            ("mac", make_layer1_fn("AES_CMAC.mac")),
            ("verify", make_layer1_fn("AES_CMAC.verify")),
        ],
    )
}

pub fn shamir_namespace() -> Value {
    make_namespace(
        "Shamir",
        vec![
            ("split", make_layer1_fn("Shamir.split")),
            ("reconstruct", make_layer1_fn("Shamir.reconstruct")),
        ],
    )
}

pub fn elgamal_namespace() -> Value {
    make_namespace(
        "ElGamal",
        vec![
            ("keygen", make_layer1_fn("ElGamal.keygen")),
            ("encrypt", make_layer1_fn("ElGamal.encrypt")),
            ("decrypt", make_layer1_fn("ElGamal.decrypt")),
            // ThresholdExp remains in Layer 0
            ("ThresholdExp", make_builtin_fn("ElGamal.ThresholdExp")),
        ],
    )
}

pub fn rabin_namespace() -> Value {
    make_namespace(
        "Rabin",
        vec![
            ("keygen", make_layer1_fn("Rabin.keygen")),
            ("eval", make_layer1_fn("Rabin.eval")),
            ("invert", make_layer1_fn("Rabin.invert")),
        ],
    )
}

pub fn goldwasser_micali_namespace() -> Value {
    make_namespace(
        "GoldwasserMicali",
        vec![
            ("keygen", make_layer1_fn("GoldwasserMicali.keygen")),
            ("encrypt", make_layer1_fn("GoldwasserMicali.encrypt")),
            ("decrypt", make_layer1_fn("GoldwasserMicali.decrypt")),
        ],
    )
}

pub fn paillier_namespace() -> Value {
    make_namespace(
        "Paillier",
        vec![
            ("keygen", make_layer1_fn("Paillier.keygen")),
            ("encrypt", make_layer1_fn("Paillier.encrypt")),
            ("decrypt", make_layer1_fn("Paillier.decrypt")),
        ],
    )
}

pub fn rsa_oaep_namespace() -> Value {
    make_namespace(
        "RSA_OAEP",
        vec![
            // RSA prime sieve keygen stays in Layer 0; padding/unpadding is Layer 1 `.oven`
            ("keygen", make_builtin_fn("RSA_OAEP.keygen")),
            ("encrypt", make_layer1_fn("RSA_OAEP.encrypt")),
            ("decrypt", make_layer1_fn("RSA_OAEP.decrypt")),
        ],
    )
}

pub fn rsa_pss_namespace() -> Value {
    make_namespace(
        "RSA_PSS",
        vec![
            ("keygen", make_builtin_fn("RSA_PSS.keygen")),
            ("sign", make_layer1_fn("RSA_PSS.sign")),
            ("verify", make_layer1_fn("RSA_PSS.verify")),
        ],
    )
}

pub fn vdf_namespace() -> Value {
    make_namespace(
        "VDF",
        vec![
            ("eval", make_layer1_fn("VDF.eval")),
            ("verify", make_layer1_fn("VDF.verify")),
            ("challenge_prime", make_layer1_fn("VDF.challenge_prime")),
        ],
    )
}

pub fn tlp_namespace() -> Value {
    make_namespace(
        "TLP",
        vec![
            ("setup", make_layer1_fn("TLP.setup")),
            ("lock", make_layer1_fn("TLP.lock")),
            ("unlock", make_layer1_fn("TLP.unlock")),
            ("trapdoor_unlock", make_layer1_fn("TLP.trapdoor_unlock")),
        ],
    )
}

pub fn adaptor_sig_namespace() -> Value {
    make_namespace(
        "AdaptorSig",
        vec![
            ("keygen", make_layer1_fn("AdaptorSig.keygen")),
            ("gen_statement", make_layer1_fn("AdaptorSig.gen_statement")),
            ("pre_sign", make_layer1_fn("AdaptorSig.pre_sign")),
            ("pre_verify", make_layer1_fn("AdaptorSig.pre_verify")),
            ("adapt", make_layer1_fn("AdaptorSig.adapt")),
            ("verify", make_layer1_fn("AdaptorSig.verify")),
            ("extract", make_layer1_fn("AdaptorSig.extract")),
        ],
    )
}

pub fn broadcast_enc_namespace() -> Value {
    make_namespace(
        "BroadcastEnc",
        vec![
            ("setup", make_layer1_fn("BroadcastEnc.setup")),
            ("keygen", make_layer1_fn("BroadcastEnc.keygen")),
            ("encrypt", make_layer1_fn("BroadcastEnc.encrypt")),
            ("decrypt", make_layer1_fn("BroadcastEnc.decrypt")),
        ],
    )
}

pub fn traitor_tracing_namespace() -> Value {
    make_namespace(
        "TraitorTracing",
        vec![
            ("setup", make_layer1_fn("TraitorTracing.setup")),
            ("keygen", make_layer1_fn("TraitorTracing.keygen")),
            ("encrypt", make_layer1_fn("TraitorTracing.encrypt")),
            ("encrypt_index", make_layer1_fn("TraitorTracing.encrypt_index")),
            ("decrypt", make_layer1_fn("TraitorTracing.decrypt")),
            ("trace_keys", make_layer1_fn("TraitorTracing.trace_keys")),
        ],
    )
}

/// Self-hosted protocol templates namespace `std.proto.{PSI, PSI_CA, PSI_SUM, OT, NSL, TLS13}`.
pub fn std_proto_namespace() -> Value {
    let make_proto_entry = |name: &str, theorem: &str, assumptions: &str| {
        let mut m = BTreeMap::new();
        m.insert("__type".to_string(), Value::Str("StdProtoTemplate".to_string()));
        m.insert("name".to_string(), Value::Str(name.to_string()));
        m.insert("module".to_string(), Value::Str("protocols.oven".to_string()));
        m.insert("theorem".to_string(), Value::Str(theorem.to_string()));
        m.insert("assumptions".to_string(), Value::Str(assumptions.to_string()));
        m.insert("source".to_string(), Value::Str(SRC_PROTOCOLS.to_string()));
        Value::Map(m)
    };
    make_namespace(
        "std.proto",
        vec![
            ("PSI", make_proto_entry("PSI", "std_proto_psi_security", "DDH(G)")),
            ("PSI_CA", make_proto_entry("PSI_CA", "std_proto_psi_ca_security", "DDH(G)")),
            ("PSI_SUM", make_proto_entry("PSI_SUM", "std_proto_psi_sum_security", "DDH(G), DCR(N)")),
            ("OT", make_proto_entry("OT", "std_proto_ot_security", "CDH(G)")),
            ("NSL", make_proto_entry("NSL", "std_proto_nsl_security", "IND_CCA2(PKE)")),
            ("TLS13", make_proto_entry("TLS13", "std_proto_tls13_security", "DDH(G), PRF(SHA256)")),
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
    )
}

/// Direct dispatch to the exact prior Rust implementation (used under `SelfHostedMode::RustReference`).
pub fn call_rust_reference(
    canonical_name: &str,
    pos_args: &[Value],
    named_args: &[(String, Value)],
    session: &mut EvalSession,
) -> Option<Result<Value, String>> {
    if let Some(r) = crate::stdlib::crypto::call(canonical_name, pos_args, named_args, session) {
        return Some(r);
    }
    if let Some(r) = crate::stdlib::pk_sym_extra::call(canonical_name, pos_args, named_args, session) {
        return Some(r);
    }
    if let Some(r) = crate::stdlib::frontier::call(canonical_name, pos_args, named_args, session) {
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

fn curve_name_from_arg(v: Option<&Value>) -> &'static str {
    if let Some(Value::Map(m)) = v {
        if let Some(Value::Str(name)) = m.get("__name") {
            if name == "P256" || name == "P384" {
                return "P256";
            }
        }
    }
    "Ristretto255"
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
                return Err(format!("{canonical_name}(data, key_16, iv_16) expects 3 arguments"));
            }
            invoke_self_hosted_fn(
                MOD_AES_MODES,
                "aes_ctr_crypt",
                vec![pos_args[0].clone(), pos_args[1].clone(), pos_args[2].clone()],
                session,
            )
        })(),
        "AES_OFB.encrypt" | "AES_OFB.decrypt" => (|| {
            if pos_args.len() != 3 {
                return Err(format!("{canonical_name}(data, key_16, iv_16) expects 3 arguments"));
            }
            invoke_self_hosted_fn(
                MOD_AES_MODES,
                "aes_ofb_crypt",
                vec![pos_args[0].clone(), pos_args[1].clone(), pos_args[2].clone()],
                session,
            )
        })(),
        "AES_CFB.encrypt" | "AES_CFB.decrypt" => (|| {
            if pos_args.len() != 3 {
                return Err(format!("{canonical_name}(data, key_16, iv_16) expects 3 arguments"));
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
                vec![pos_args[0].clone(), pos_args[1].clone(), pos_args[2].clone()],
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
            let curve = curve_name_from_arg(pos_args.first());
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
            let max_m = pos_args.get(2).and_then(|v| v.as_i128().ok()).unwrap_or(256);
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
                return Err("Rabin.invert(p, q, y) expects 3 arguments (or ((p, q), y))".to_string());
            };
            invoke_self_hosted_fn(MOD_RABIN_GM_PAILLIER, "rabin_invert", vec![p, q, y], session)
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
                        return Err("GoldwasserMicali.encrypt bit must be 0, 1, or Bool".to_string());
                    }
                    Value::Int(v)
                }
            };
            invoke_self_hosted_fn(MOD_RABIN_GM_PAILLIER, "gm_encrypt", vec![n, x, bit], session)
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
                Some(v) => usize::try_from(v.as_i128()?)
                    .map_err(|_| "Paillier.keygen(bits?) expects positive bit length".to_string())?,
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
                return Err("RSA_OAEP.encrypt(pk, msg, label?) expects 2 or 3 arguments".to_string());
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
            let (n, d, bits, has_crt, p, q) =
                extract_rsa_sk_fields(&pos_args[0], "RSA_PSS.sign")?;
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
                    "AdaptorSig.pre_verify(pk, stmt_T, msg, pre_sig) expects 4 arguments".to_string(),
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
                vec![pos_args[0].clone(), pos_args[1].clone(), pos_args[2].clone()],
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
                vec![pos_args[0].clone(), pos_args[1].clone(), pos_args[2].clone()],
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
                vec![pos_args[0].clone(), pos_args[1].clone(), pos_args[2].clone()],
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
            invoke_self_hosted_fn(
                MOD_FRONTIER_MODES,
                "tt_setup",
                vec![Value::Int(n)],
                session,
            )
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
                    "TraitorTracing.encrypt_index(pk, msg, cutoff_i) expects 3 arguments".to_string(),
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
                    "TraitorTracing.trace_keys(pk, msk, traitor_sks) expects 3 arguments".to_string(),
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
        _ => return Err("BroadcastEnc recipient_set must be a list or set of user IDs".to_string()),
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
            let bi = value_to_bigint(
                pos_args
                    .first()
                    .ok_or("__l0_bit_len(x) expects 1 arg")?,
            )?;
            Ok(Value::Int(bi.bits() as i128))
        })(),
        "__l0_bigint_be" => (|| {
            let bi = value_to_bigint(
                pos_args
                    .first()
                    .ok_or("__l0_bigint_be(x) expects 1 arg")?,
            )?;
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
                return Err(format!("__l0_set_byte index {idx} out of range {}", bs.len()));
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
            let v = pos_args.first().ok_or("__l0_ec_is_point(v) expects 1 arg")?;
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
                Err(_) => Ok(Value::Tuple(vec![Value::Bool(false), Value::List(Vec::new())])),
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
                    let s_hat = bigint_to_value(value_to_bigint(
                        m.get("s_hat").ok_or("missing s_hat")?,
                    )?);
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
                Value::Tuple(t) | Value::List(t) if t.len() == 2 => (|| -> Result<(Value, Value), String> {
                    Ok((t[0].clone(), bigint_to_value(value_to_bigint(&t[1])?)))
                })(),
                Value::Map(m) => (|| -> Result<(Value, Value), String> {
                    let r = m.get("R").ok_or("missing R")?.clone();
                    let z = bigint_to_value(value_to_bigint(
                        m.get("z")
                            .or_else(|| m.get("s"))
                            .ok_or("missing z/s")?,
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
        _ => return None,
    };
    Some(res)
}

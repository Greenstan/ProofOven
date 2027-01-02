use crate::eval::{EvalSession, FnDef};
use crate::stdlib::make_builtin_fn;
use crate::value::{EvalOptions, Value};
use crate::vm::BytecodeChunk;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, OnceLock};

use super::registry::{NUM_MODULES, SELF_HOSTED_MODULES, SelfHostedModuleSpec};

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
    "__l0_rand_below",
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
    fn compile(spec: &SelfHostedModuleSpec) -> Result<Self, String> {
        let ast = proofoven_syntax::parse(spec.source).map_err(|errs| {
            format!(
                "self-hosted stdlib module '{}' failed to parse: {errs:?}",
                spec.file_name
            )
        })?;
        let mut s = EvalSession::new(EvalOptions::default()).with_vm(true);
        inject_l0_helpers(&mut s);
        s.load_file(&ast).map_err(|e| {
            format!(
                "self-hosted stdlib module '{}' failed to load: {e}",
                spec.file_name
            )
        })?;
        s.ensure_vm_compiled();
        let root_scope = s.scopes.first().cloned().unwrap_or_default();
        Ok(Self {
            fns: s.fns,
            vm_fn_ids: s.vm_fn_ids,
            vm_chunks: s.vm_chunks,
            root_scope,
        })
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

static COMPILED_MODS: [OnceLock<Result<CompiledStdModule, String>>; NUM_MODULES] = [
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

fn compiled_module(mod_idx: usize) -> Result<&'static CompiledStdModule, String> {
    COMPILED_MODS[mod_idx]
        .get_or_init(|| CompiledStdModule::compile(&SELF_HOSTED_MODULES[mod_idx]))
        .as_ref()
        .map_err(Clone::clone)
}

thread_local! {
    static MODULE_SESSION_POOL: RefCell<[Option<EvalSession>; NUM_MODULES]> = RefCell::new([
        None, None, None, None, None, None, None, None, None, None, None, None, None
    ]);
    pub(super) static PURE_MEMO_CACHE: RefCell<BTreeMap<Vec<u8>, Value>> = const { RefCell::new(BTreeMap::new()) };
}

/// Verify that all embedded `.oven` modules parse cleanly and every executable function compiles
/// to VM bytecode (`BytecodeChunk`). Returns total number of compiled VM functions.
pub fn verify_all_modules_vm_compiled() -> Result<usize, String> {
    let mut total_compiled = 0usize;
    for (idx, spec) in SELF_HOSTED_MODULES.iter().enumerate() {
        let m = compiled_module(idx)?;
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

pub(super) fn invoke_self_hosted_fn(
    mod_idx: usize,
    fn_name: &str,
    args: Vec<Value>,
    caller: &mut EvalSession,
) -> Result<Value, String> {
    let compiled = compiled_module(mod_idx)?;

    // Borrow a cached per-thread EvalSession for this module (or create one if re-entrant)
    let mut mod_session = MODULE_SESSION_POOL
        .with(|pool| pool.borrow_mut()[mod_idx].take())
        .unwrap_or_else(|| compiled.instantiate_session());

    // Share the caller's deterministic ChaCha20Rng so `--seed` runs are 100% bit-for-bit reproducible
    std::mem::swap(&mut caller.rng, &mut mod_session.rng);
    // Propagate active `using` overrides and global `opts.using_overrides` into self-hosted sessions.
    let mut forwarded_using = caller.using_stack.clone();
    if !caller.opts.using_overrides.is_empty() {
        let mut opt_map = BTreeMap::new();
        for (k, target) in &caller.opts.using_overrides {
            let already_bound = forwarded_using.iter().any(|u| u.contains_key(k));
            if !already_bound {
                if let Some(v) = caller.lookup_var(target) {
                    opt_map.insert(k.clone(), v);
                } else {
                    opt_map.insert(k.clone(), make_builtin_fn(target));
                }
            }
        }
        if !opt_map.is_empty() {
            forwarded_using.insert(0, opt_map);
        }
    }
    let has_using = !forwarded_using.is_empty();
    let prev_using = std::mem::replace(&mut mod_session.using_stack, forwarded_using);
    let mut injected_fns: BTreeSet<String> = BTreeSet::new();
    let mut prev_fns: BTreeMap<String, FnDef> = BTreeMap::new();
    let mut has_user_fn_override = false;
    if has_using {
        let mut to_copy: Vec<String> = Vec::new();
        let mut has_closure_override = false;
        for u in &mod_session.using_stack {
            for v in u.values() {
                match v {
                    Value::BuiltinFn(tag) => {
                        if let Some(fname) = tag.strip_prefix("fn:") {
                            to_copy.push(fname.to_string());
                        }
                    }
                    Value::Closure { .. } => {
                        has_closure_override = true;
                    }
                    _ => {}
                }
            }
        }
        if has_closure_override {
            has_user_fn_override = true;
            for (fname, def) in &caller.fns {
                if let Some(old) = mod_session.fns.insert(fname.clone(), def.clone()) {
                    prev_fns.insert(fname.clone(), old);
                }
                injected_fns.insert(fname.clone());
            }
        } else if !to_copy.is_empty() {
            has_user_fn_override = true;
            for fname in to_copy {
                if let Some(def) = caller.fns.get(&fname) {
                    if let Some(old) = mod_session.fns.insert(fname.clone(), def.clone()) {
                        prev_fns.insert(fname.clone(), old);
                    }
                    injected_fns.insert(fname);
                }
            }
        }
    }
    std::mem::swap(&mut caller.ro_tables, &mut mod_session.ro_tables);
    std::mem::swap(&mut caller.prints, &mut mod_session.prints);
    std::mem::swap(&mut caller.logs, &mut mod_session.logs);
    mod_session.opts.trace_into_primitives = caller.opts.trace_into_primitives;
    mod_session.vm_enabled = caller.vm_enabled && !has_user_fn_override;
    mod_session.step_budget_used = 0;
    mod_session.opts.max_steps = 0;
    mod_session.trace.clear();

    let result = if mod_session.vm_enabled {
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

    // Always restore RNG, `using_stack`, injected fns, RO tables, and logs even on error.
    mod_session.using_stack = prev_using;
    for fname in injected_fns {
        if let Some(old) = prev_fns.remove(&fname) {
            mod_session.fns.insert(fname, old);
        } else {
            mod_session.fns.remove(&fname);
        }
    }
    std::mem::swap(&mut caller.ro_tables, &mut mod_session.ro_tables);
    std::mem::swap(&mut caller.prints, &mut mod_session.prints);
    std::mem::swap(&mut caller.logs, &mut mod_session.logs);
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


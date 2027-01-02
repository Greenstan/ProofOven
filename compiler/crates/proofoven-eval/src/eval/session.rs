use super::types::{AttackMessage, BenchDef, ControlFlow, FnDef, FunctionalityDef, FunctionalityInstance, ImportedDefs, ProtocolDef, SBoxDef, ScenarioDef, SchemeInverseRedirect, TestDef, ZkTxDef};
use crate::value::{BenchOutcome, EvalOptions, PartyView, TestOutcome, TraceEvent, Value};
use proofoven_syntax::{Expr, Param, Spanned, TopDecl};
use rand::SeedableRng;
use rand_chacha::ChaCha20Rng;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::PathBuf;

pub struct EvalSession {
    pub opts: EvalOptions,
    pub scopes: Vec<BTreeMap<String, Value>>,
    pub frame_bases: Vec<usize>,
    pub fns: BTreeMap<String, FnDef>,
    pub sboxes: BTreeMap<String, SBoxDef>,
    pub inverse_pairs: BTreeMap<String, String>,
    pub scheme_inverse_redirects: BTreeMap<String, SchemeInverseRedirect>,
    pub scheme_inverse_blocked: BTreeMap<String, String>,
    pub scheme_method_wrt: BTreeMap<String, String>,
    pub derived_inverses: BTreeMap<String, String>,
    pub const_exprs: BTreeMap<String, Spanned<Expr>>,
    pub inverse_tables: BTreeMap<String, BTreeMap<String, Value>>,
    pub protocols: BTreeMap<String, ProtocolDef>,
    pub functionalities: BTreeMap<String, FunctionalityDef>,
    pub func_instances: BTreeMap<u64, FunctionalityInstance>,
    pub default_func_instances: BTreeMap<String, u64>,
    pub next_func_instance_id: u64,
    pub active_func_leakage: Option<Vec<Value>>,
    pub active_func_delivered: Option<BTreeMap<String, Vec<Value>>>,
    pub channel_queues: BTreeMap<(String, String), VecDeque<Value>>,
    pub named_channel_queues: BTreeMap<String, VecDeque<Value>>,
    pub(super) channel_queue_ids: BTreeMap<(String, String), VecDeque<u64>>,
    pub(super) named_channel_queue_ids: BTreeMap<String, VecDeque<u64>>,
    pub(super) consumed_channel_msgs: BTreeSet<u64>,
    pub(super) next_channel_msg_id: u64,
    pub scheme_functors: BTreeMap<String, (Vec<Param>, Vec<Spanned<TopDecl>>)>,
    pub(super) scheme_functor_siblings: BTreeMap<String, BTreeMap<String, String>>,
    pub(super) next_functor_inst_id: u64,
    pub zk_txs: BTreeMap<String, ZkTxDef>,
    pub zk_tx_states: BTreeMap<String, BTreeMap<String, Value>>,
    pub scenarios: Vec<ScenarioDef>,
    pub tests: Vec<TestDef>,
    pub benches: Vec<BenchDef>,
    pub enums: BTreeMap<String, Vec<String>>,
    pub enum_nullary_variants: BTreeSet<String>,
    pub structs: BTreeMap<String, Vec<String>>,
    pub struct_field_types: BTreeMap<String, BTreeMap<String, proofoven_syntax::TypeExpr>>,
    pub type_aliases: BTreeMap<String, proofoven_syntax::TypeExpr>,
    pub modules: BTreeMap<String, BTreeMap<String, Value>>,
    pub stubs: BTreeMap<String, String>,
    pub stub_output_bytes: BTreeMap<String, usize>,
    pub stub_returns_byte: BTreeSet<String>,
    pub using_stack: Vec<BTreeMap<String, Value>>,
    pub ro_tables: BTreeMap<String, BTreeMap<String, Vec<u8>>>,
    pub rng: ChaCha20Rng,
    pub prints: Vec<String>,
    pub logs: Vec<String>,
    pub party_views: BTreeMap<String, PartyView>,
    pub trace: Vec<TraceEvent>,
    pub test_outcomes: Vec<TestOutcome>,
    pub bench_outcomes: Vec<BenchOutcome>,
    pub op_count: u64,
    pub step_budget_used: usize,
    pub call_depth: usize,
    pub warnings: Vec<String>,
    pub current_round: u64,
    pub current_party: Option<String>,
    /// Pinned `Party.coins("label", round = r) = val` tapes keyed by
    /// `(party, round)` and `(party:label, round)`.
    pub coin_pins: BTreeMap<(String, u64), VecDeque<Value>>,
    pub current_sample_label: Option<String>,
    /// Scenario attack blocks active during `run_scenario` execution.
    pub active_attacks: Vec<Spanned<proofoven_syntax::AttackBlock>>,
    /// Injected messages scheduled for delivery at a future protocol round.
    pub pending_attack_deliveries: BTreeMap<u64, Vec<AttackMessage>>,
    /// Functions for which an explicit VM->tree-walker fallback trace was emitted.
    pub(super) vm_fallback_reported: BTreeSet<String>,
    pub active_yields: Option<Vec<Value>>,
    /// When property testing / shrinking, overrides `<-$` samples in order.
    pub sample_log: Option<Vec<Value>>,
    pub sample_replay: Option<std::collections::VecDeque<Value>>,
    pub suppress_logs: bool,
    pub active_imports: BTreeSet<PathBuf>,
    pub loaded_imports: BTreeMap<PathBuf, BTreeMap<String, Value>>,
    pub(super) import_stack: Vec<PathBuf>,
    pub(super) import_defs: BTreeMap<PathBuf, ImportedDefs>,
    pub vm_enabled: bool,
    pub vm_fn_ids: BTreeMap<String, usize>,
    pub vm_chunks: std::sync::Arc<Vec<Option<std::sync::Arc<crate::vm::BytecodeChunk>>>>,
    pub vm_byte_luts: Vec<Option<Box<[Option<u8>; 256]>>>,
    pub vm_lut_count: usize,
    pub vm_lut_watched_globals: BTreeSet<String>,
    pub(super) vm_dirty: bool,
}

/// Snapshot of mutable session state captured prior to running isolated property trials.
#[derive(Clone)]
pub struct TrialSnapshot {
    root_scope: BTreeMap<String, Value>,
    using_stack: Vec<BTreeMap<String, Value>>,
    ro_tables: BTreeMap<String, BTreeMap<String, Vec<u8>>>,
    func_instances: BTreeMap<u64, FunctionalityInstance>,
    default_func_instances: BTreeMap<String, u64>,
    next_func_instance_id: u64,
    vm_chunks: std::sync::Arc<Vec<Option<std::sync::Arc<crate::vm::BytecodeChunk>>>>,
}

fn splitmix_seed_word(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = x;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// Derive a ChaCha20 seed from OS seed bytes plus a logical trial/seed value so
/// `fork_with_seed` and `reset_for_trial` never discard `seed_bytes` (SC-06).
fn rng_for_options(opts: &EvalOptions) -> ChaCha20Rng {
    match opts.seed_bytes {
        Some(bytes) => {
            let mut mixed = bytes;
            let mut x = opts.seed ^ 0xD1B5_4A32_D192_ED03;
            for chunk in mixed.chunks_mut(8) {
                x = splitmix_seed_word(x);
                let word = x.to_le_bytes();
                for (dst, src) in chunk.iter_mut().zip(word.iter()) {
                    *dst ^= *src;
                }
            }
            ChaCha20Rng::from_seed(mixed)
        }
        None => ChaCha20Rng::seed_from_u64(opts.seed),
    }
}

impl EvalSession {
    pub fn new(opts: EvalOptions) -> Self {
        let rng = rng_for_options(&opts);
        Self {
            opts,
            scopes: vec![BTreeMap::new()],
            frame_bases: vec![0],
            fns: BTreeMap::new(),
            sboxes: BTreeMap::new(),
            inverse_pairs: BTreeMap::new(),
            scheme_inverse_redirects: BTreeMap::new(),
            scheme_inverse_blocked: BTreeMap::new(),
            scheme_method_wrt: BTreeMap::new(),
            derived_inverses: BTreeMap::new(),
            const_exprs: BTreeMap::new(),
            inverse_tables: BTreeMap::new(),
            protocols: BTreeMap::new(),
            functionalities: BTreeMap::new(),
            func_instances: BTreeMap::new(),
            default_func_instances: BTreeMap::new(),
            next_func_instance_id: 0,
            active_func_leakage: None,
            active_func_delivered: None,
            channel_queues: BTreeMap::new(),
            named_channel_queues: BTreeMap::new(),
            channel_queue_ids: BTreeMap::new(),
            named_channel_queue_ids: BTreeMap::new(),
            consumed_channel_msgs: BTreeSet::new(),
            next_channel_msg_id: 0,
            scheme_functors: BTreeMap::new(),
            scheme_functor_siblings: BTreeMap::new(),
            next_functor_inst_id: 0,
            zk_txs: BTreeMap::new(),
            zk_tx_states: BTreeMap::new(),
            scenarios: Vec::new(),
            tests: Vec::new(),
            benches: Vec::new(),
            enums: BTreeMap::new(),
            enum_nullary_variants: BTreeSet::new(),
            structs: BTreeMap::new(),
            struct_field_types: BTreeMap::new(),
            type_aliases: BTreeMap::new(),
            modules: BTreeMap::new(),
            stubs: BTreeMap::new(),
            stub_output_bytes: BTreeMap::new(),
            stub_returns_byte: BTreeSet::new(),
            using_stack: Vec::new(),
            ro_tables: BTreeMap::new(),
            rng,
            prints: Vec::new(),
            logs: Vec::new(),
            party_views: BTreeMap::new(),
            trace: Vec::new(),
            test_outcomes: Vec::new(),
            bench_outcomes: Vec::new(),
            op_count: 0,
            step_budget_used: 0,
            call_depth: 0,
            warnings: Vec::new(),
            current_round: 0,
            current_party: None,
            coin_pins: BTreeMap::new(),
            current_sample_label: None,
            active_attacks: Vec::new(),
            pending_attack_deliveries: BTreeMap::new(),
            vm_fallback_reported: BTreeSet::new(),
            active_yields: None,
            sample_log: None,
            sample_replay: None,
            suppress_logs: false,
            active_imports: BTreeSet::new(),
            loaded_imports: BTreeMap::new(),
            import_stack: Vec::new(),
            import_defs: BTreeMap::new(),
            vm_enabled: true,
            vm_fn_ids: BTreeMap::new(),
            vm_chunks: std::sync::Arc::new(Vec::new()),
            vm_byte_luts: Vec::new(),
            vm_lut_count: 0,
            vm_lut_watched_globals: BTreeSet::new(),
            vm_dirty: false,
        }
    }

    pub fn with_vm(mut self, enabled: bool) -> Self {
        self.vm_enabled = enabled;
        self
    }

    #[inline]
    pub fn invalidate_vm_luts(&mut self) {
        if !self.vm_byte_luts.is_empty() {
            self.vm_byte_luts.clear();
            self.vm_lut_count = 0;
        }
    }

    pub fn ensure_vm_compiled(&mut self) {
        if !self.vm_enabled || !self.vm_dirty {
            return;
        }
        self.vm_dirty = false;
        let chunks = std::sync::Arc::make_mut(&mut self.vm_chunks);
        let needed = self.vm_fn_ids.len();
        if chunks.len() < needed {
            chunks.resize(needed, None);
        }
        let fn_ids = &self.vm_fn_ids;
        let type_aliases = &self.type_aliases;
        let mut fn_params: BTreeMap<String, Vec<String>> = BTreeMap::new();
        let mut ambiguous_disp: BTreeSet<String> = BTreeSet::new();
        for (name, def) in &self.fns {
            let pnames: Vec<String> = def.params.iter().map(|p| p.name.clone()).collect();
            fn_params.insert(name.clone(), pnames.clone());
            let disp = proofoven_ir::names::display_from_any_internal(name);
            if disp != *name && !ambiguous_disp.contains(&disp) {
                if fn_params.contains_key(&disp) {
                    fn_params.remove(&disp);
                    ambiguous_disp.insert(disp);
                } else {
                    fn_params.insert(disp, pnames);
                }
            }
        }
        for (name, &id) in fn_ids {
            if chunks[id].is_none() {
                if let Some(def) = self.fns.get(name) {
                    chunks[id] = crate::vm::try_compile_fn_with_params(
                        name,
                        def,
                        fn_ids,
                        type_aliases,
                        &fn_params,
                    )
                    .map(std::sync::Arc::new);
                }
            }
        }
        self.vm_lut_watched_globals = crate::vm::analyze_purity_and_luts(
            chunks,
            &self.scopes[0],
            &self.sboxes,
            &self.stubs,
            &self.protocols,
        );
        self.invalidate_vm_luts();
    }

    pub fn fork_with_seed(&self, seed: u64) -> Self {
        let mut cloned = EvalSession::new(EvalOptions {
            seed,
            ..self.opts.clone()
        });
        cloned.scopes = self.scopes.clone();
        cloned.fns = self.fns.clone();
        cloned.sboxes = self.sboxes.clone();
        cloned.inverse_pairs = self.inverse_pairs.clone();
        cloned.scheme_inverse_redirects = self.scheme_inverse_redirects.clone();
        cloned.scheme_inverse_blocked = self.scheme_inverse_blocked.clone();
        cloned.scheme_method_wrt = self.scheme_method_wrt.clone();
        cloned.derived_inverses = self.derived_inverses.clone();
        cloned.const_exprs = self.const_exprs.clone();
        cloned.inverse_tables = self.inverse_tables.clone();
        cloned.protocols = self.protocols.clone();
        cloned.functionalities = self.functionalities.clone();
        cloned.func_instances = self.func_instances.clone();
        cloned.default_func_instances = self.default_func_instances.clone();
        cloned.next_func_instance_id = self.next_func_instance_id;
        cloned.scheme_functors = self.scheme_functors.clone();
        cloned.scheme_functor_siblings = self.scheme_functor_siblings.clone();
        cloned.next_functor_inst_id = self.next_functor_inst_id;
        cloned.zk_txs = self.zk_txs.clone();
        cloned.zk_tx_states = self.zk_tx_states.clone();
        cloned.scenarios = self.scenarios.clone();
        cloned.tests = self.tests.clone();
        cloned.benches = self.benches.clone();
        cloned.enums = self.enums.clone();
        cloned.enum_nullary_variants = self.enum_nullary_variants.clone();
        cloned.structs = self.structs.clone();
        cloned.struct_field_types = self.struct_field_types.clone();
        cloned.type_aliases = self.type_aliases.clone();
        cloned.modules = self.modules.clone();
        cloned.stubs = self.stubs.clone();
        cloned.stub_output_bytes = self.stub_output_bytes.clone();
        cloned.stub_returns_byte = self.stub_returns_byte.clone();
        cloned.active_imports = self.active_imports.clone();
        cloned.loaded_imports = self.loaded_imports.clone();
        cloned.import_stack = self.import_stack.clone();
        cloned.import_defs = self.import_defs.clone();
        cloned.vm_enabled = self.vm_enabled;
        cloned.vm_fn_ids = self.vm_fn_ids.clone();
        cloned.vm_chunks = std::sync::Arc::clone(&self.vm_chunks);
        cloned.vm_lut_watched_globals = self.vm_lut_watched_globals.clone();
        cloned.vm_dirty = self.vm_dirty;
        cloned.coin_pins = self.coin_pins.clone();
        cloned.current_sample_label = self.current_sample_label.clone();
        cloned.active_attacks = self.active_attacks.clone();
        cloned.pending_attack_deliveries = self.pending_attack_deliveries.clone();
        cloned.vm_fallback_reported = self.vm_fallback_reported.clone();
        cloned
    }

    pub fn reset_step_budget(&mut self) {
        self.step_budget_used = 0;
    }

    pub fn reset_for_trial(&mut self, seed: u64) {
        self.opts.seed = seed;
        self.rng = rng_for_options(&self.opts);
        self.step_budget_used = 0;
        self.call_depth = 0;
        self.scopes.truncate(1);
        self.frame_bases.clear();
        self.frame_bases.push(0);
        self.prints.clear();
        self.logs.clear();
        self.party_views.clear();
        self.trace.clear();
        self.warnings.clear();
        self.current_round = 0;
        self.current_party = None;
        self.zk_tx_states.clear();
        self.coin_pins.clear();
        self.current_sample_label = None;
        self.active_attacks.clear();
        self.pending_attack_deliveries.clear();
        self.vm_fallback_reported.clear();
        self.active_yields = None;
        self.active_func_leakage = None;
        self.active_func_delivered = None;
        self.channel_queues.clear();
        self.named_channel_queues.clear();
        self.channel_queue_ids.clear();
        self.named_channel_queue_ids.clear();
        self.consumed_channel_msgs.clear();
        self.sample_log = None;
        self.sample_replay = None;
        self.inverse_tables.clear();
    }

    /// Snapshot mutable session state before a sequence of property/auto-property trials
    /// so mutations to root-scope globals, RO tables, or functionality instances never leak
    /// across trials (AUD-EVL-30, DS:EXT-GW5-150).
    pub fn snapshot_trial_state(&self) -> TrialSnapshot {
        TrialSnapshot {
            root_scope: self.scopes.first().cloned().unwrap_or_default(),
            using_stack: self.using_stack.clone(),
            ro_tables: self.ro_tables.clone(),
            func_instances: self.func_instances.clone(),
            default_func_instances: self.default_func_instances.clone(),
            next_func_instance_id: self.next_func_instance_id,
            vm_chunks: std::sync::Arc::clone(&self.vm_chunks),
        }
    }

    /// Restore mutable session state from a [`TrialSnapshot`] and reset per-trial counters.
    pub fn restore_trial_state(&mut self, seed: u64, snap: &TrialSnapshot) {
        self.scopes.clear();
        self.scopes.push(snap.root_scope.clone());
        self.using_stack = snap.using_stack.clone();
        self.ro_tables = snap.ro_tables.clone();
        self.func_instances = snap.func_instances.clone();
        self.default_func_instances = snap.default_func_instances.clone();
        self.next_func_instance_id = snap.next_func_instance_id;
        self.vm_chunks = std::sync::Arc::clone(&snap.vm_chunks);
        self.invalidate_vm_luts();
        self.reset_for_trial(seed);
    }

    #[inline]
    pub fn tick(&mut self) -> Result<(), ControlFlow> {
        self.op_count += 1;
        self.step_budget_used += 1;
        if self.opts.max_steps > 0 && self.step_budget_used > self.opts.max_steps {
            return Err(ControlFlow::Error(format!(
                "step limit exceeded ({} steps)",
                self.opts.max_steps
            )));
        }
        Ok(())
    }
}

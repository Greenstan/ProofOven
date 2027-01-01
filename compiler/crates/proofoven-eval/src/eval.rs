use crate::namespace::{
    NamespaceBuilder, NamespaceKind, NAMESPACE_NAME_KEY, NAMESPACE_TYPE_KEY,
};
use crate::stdlib::{
    self, bigint_to_be_bytes_fixed, bigint_to_value, crypto, dist, make_array_domain,
    math, parse_raw_bigint, set_dedup, set_diff_values, set_is_proper_subset, set_is_subset,
    incomparable_values_error, set_sym_diff_values, text_bytes, try_values_equal, value_key_string,
    value_to_bigint, value_to_bytes_compact, value_to_f64, values_equal,
    values_equal_with_literal,
};
use crate::value::{BenchOutcome, EvalOptions, EvalReport, PartyView, TestOutcome, TraceEvent, Value};
use num_bigint::{BigInt, Sign};
use num_traits::{Signed, ToPrimitive, Zero};
use proofoven_ir::names::{display_from_any_internal, is_import_mangled, ImportMangle, QualifiedName};
use proofoven_ir::schemes::{SchemeInfo, SchemeKind, SchemeMethodInfo};
use proofoven_syntax::{
    BinOp, CallArg, Expr, ImportItem, InputBind, InputBindKind, LambdaBody, Param, Pattern,
    ProtoStmt, SourceFile, Spanned, Stmt, TopDecl, TypeArg, TypeExpr, UnaryOp,
};
use rand::{Rng, RngCore, SeedableRng};
use rand_chacha::ChaCha20Rng;
use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};
use std::fs;
use std::path::PathBuf;

#[derive(Debug, Clone)]
pub struct FnDef {
    pub attrs: Vec<proofoven_syntax::Attr>,
    pub params: Vec<Param>,
    pub ret: Option<proofoven_syntax::TypeExpr>,
    pub body: Vec<Spanned<Stmt>>,
    pub env: Option<BTreeMap<String, Value>>,
}

#[derive(Debug, Clone)]
pub struct SchemeInverseRedirect {
    pub target_key: String,
    pub remap: Vec<usize>,
    pub display: String,
}

#[derive(Debug, Clone)]
pub struct SBoxDef {
    pub param: Param,
    pub ret: Option<proofoven_syntax::TypeExpr>,
    pub where_binds: Vec<(String, Spanned<Expr>)>,
    pub table: Option<Vec<i128>>,
    pub body: Vec<Spanned<Stmt>>,
    pub env: Option<BTreeMap<String, Value>>,
}

#[derive(Debug, Clone)]
pub struct ProtocolDef {
    pub name: String,
    pub params: Vec<Param>,
    pub oracles: Vec<(String, Spanned<Expr>)>,
    pub body: Vec<Spanned<ProtoStmt>>,
    pub env: Option<BTreeMap<String, Value>>,
}

#[derive(Debug, Clone)]
pub struct FunctionalityDef {
    pub name: String,
    pub display_name: String,
    pub params: Vec<Param>,
    pub parties: Vec<String>,
    pub state: Vec<(String, Spanned<Expr>)>,
    pub leakage: Vec<(String, Option<proofoven_syntax::TypeExpr>)>,
    pub body: Vec<Spanned<ProtoStmt>>,
    pub env: Option<BTreeMap<String, Value>>,
}

#[derive(Debug, Clone)]
pub struct FunctionalityInstance {
    pub def_key: String,
    pub state: BTreeMap<String, Value>,
    pub leakage: Vec<Value>,
    pub delivered: BTreeMap<String, Vec<Value>>,
    pub params: BTreeMap<String, Value>,
}

#[derive(Debug, Clone)]
pub struct ZkTxDef {
    pub name: String,
    pub public_params: Vec<Param>,
    pub private_params: Vec<Param>,
    pub state: Vec<(String, Spanned<Expr>)>,
    pub requires: Vec<Spanned<Stmt>>,
    pub env: Option<BTreeMap<String, Value>>,
}

pub const MAX_TREE_CALL_DEPTH: usize = 512;

#[derive(Debug, Clone, Default)]
pub struct ImportedDefs {
    pub fns: BTreeMap<String, FnDef>,
    pub sboxes: BTreeMap<String, SBoxDef>,
    pub inverse_pairs: BTreeMap<String, String>,
    pub scheme_inverse_redirects: BTreeMap<String, SchemeInverseRedirect>,
    pub scheme_inverse_blocked: BTreeMap<String, String>,
    pub protocols: BTreeMap<String, ProtocolDef>,
    pub zk_txs: BTreeMap<String, ZkTxDef>,
    pub enums: BTreeMap<String, Vec<String>>,
    pub structs: BTreeMap<String, Vec<String>>,
    pub type_aliases: BTreeMap<String, proofoven_syntax::TypeExpr>,
    pub stubs: BTreeMap<String, String>,
    pub stub_output_bytes: BTreeMap<String, usize>,
}

#[derive(Debug, Clone)]
pub struct ScenarioDef {
    pub name: String,
    pub target: Spanned<Expr>,
    pub seed: Option<u64>,
    pub inputs: Vec<Spanned<proofoven_syntax::InputBind>>,
    pub parties: Vec<String>,
    pub steps: Vec<Spanned<Stmt>>,
    pub expects: Vec<Spanned<Expr>>,
    pub attacks: Vec<Spanned<proofoven_syntax::AttackBlock>>,
}

#[derive(Debug, Clone)]
pub struct AttackMessage {
    pub from: String,
    pub to: String,
    pub value: Value,
}

#[derive(Debug, Clone)]
pub struct TestDef {
    pub name: String,
    pub is_property: bool,
    pub trials: usize,
    pub body: Vec<Spanned<Stmt>>,
}

#[derive(Debug, Clone)]
pub struct BenchDef {
    pub name: String,
    pub body: Vec<Spanned<Stmt>>,
}

#[derive(Debug)]
pub enum ControlFlow {
    Return(Value),
    Break(Option<Value>),
    Continue,
    Abort(String),
    /// Statistical feedback from `Pr[...]`/`tvd(...)` assertions: reported as
    /// inconclusive feedback, never as a hard test failure or verdict.
    Inconclusive(String),
    Error(String),
}

impl ControlFlow {
    pub fn into_error_string(self) -> String {
        match self {
            ControlFlow::Abort(msg) => format!("abort: {msg}"),
            ControlFlow::Inconclusive(msg) => format!("statistical inconclusive: {msg}"),
            ControlFlow::Error(msg) => msg,
            ControlFlow::Return(v) => format!("unexpected return: {v}"),
            ControlFlow::Break(_) => "unexpected break outside loop".to_string(),
            ControlFlow::Continue => "unexpected continue outside loop".to_string(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FiniteDomain {
    Byte,
    Bool,
    Bits(u32),
    Mod(i128),
}

fn scheme_method_not_invertible_reason(
    info: &SchemeInfo,
    kind: SchemeKind,
    role: Option<&str>,
    method: &SchemeMethodInfo,
) -> Option<String> {
    if info.one_way {
        return Some(format!(
            "scheme `{}` is marked @one_way and cannot be inverted",
            info.name
        ));
    }
    match kind {
        SchemeKind::PKE => Some(match role {
            Some("encrypt") => format!(
                "public-key encryption: inverting `{}.encrypt` needs `sk`; call `{}.decrypt(sk, ct)`",
                info.name, info.name
            ),
            Some("decrypt") => format!(
                "public-key decryption: inverting `{}.decrypt` needs `sk`; use `{}.encrypt(pk, m)` with the public key",
                info.name, info.name
            ),
            _ => format!(
                "public-key scheme `{}` is not invertible without its secret key",
                info.name
            ),
        }),
        SchemeKind::KEM => Some(format!(
            "key encapsulation: `{}.{}` is randomized / needs the decapsulation key; call `{}.decapsulate(sk, ct)`",
            info.name, method.name, info.name
        )),
        SchemeKind::Sig => Some(format!(
            "signature scheme: `{}.{}` is one-way; verify with `{}.verify(pk, m, sig)`",
            info.name, method.name, info.name
        )),
        SchemeKind::MAC => Some(format!(
            "message authentication code: `{}.{}` is one-way; verify with `{}.verify(k, m, tag)`",
            info.name, method.name, info.name
        )),
        SchemeKind::Hash => Some(format!(
            "hash function: `{}.{}` is one-way and cannot be inverted",
            info.name, method.name
        )),
        SchemeKind::SymEnc | SchemeKind::BlockCipher if info.probabilistic_encrypt => {
            if matches!(role, Some("encrypt") | Some("decrypt")) {
                Some(format!(
                    "probabilistic encryption: `{}.encrypt` is randomized and not a deterministic function; decrypt with `{}.decrypt(k, ct)`",
                    info.name, info.name
                ))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn compute_scheme_remap(
    info: &SchemeInfo,
    source: &SchemeMethodInfo,
    target: &SchemeMethodInfo,
) -> Option<Vec<usize>> {
    if source.params.len() != target.params.len() {
        return None;
    }
    let n = source.params.len();
    let mut remap = vec![usize::MAX; n];
    let mut used = vec![false; target.params.len()];
    for (i, sp) in source.params.iter().enumerate() {
        if let Some(j) = target.params.iter().position(|tp| tp.name == sp.name) {
            if !used[j] {
                remap[i] = j;
                used[j] = true;
            }
        }
    }
    let roles = info.roles.as_ref();
    let msg = roles.and_then(|r| r.msg.as_deref());
    let ct_names: Vec<&str> = roles
        .map(|r| r.ct.iter().map(String::as_str).collect())
        .unwrap_or_default();
    for (i, sp) in source.params.iter().enumerate() {
        if remap[i] != usize::MAX {
            continue;
        }
        if Some(sp.name.as_str()) == msg {
            let cts: Vec<usize> = target
                .params
                .iter()
                .enumerate()
                .filter(|(j, tp)| {
                    !used[*j] && ct_names.iter().any(|c| *c == tp.name.as_str())
                })
                .map(|(j, _)| j)
                .collect();
            if cts.len() == 1 {
                remap[i] = cts[0];
                used[cts[0]] = true;
                continue;
            }
            let unused: Vec<usize> = (0..target.params.len())
                .filter(|j| !used[*j])
                .collect();
            if unused.len() == 1 {
                remap[i] = unused[0];
                used[unused[0]] = true;
                continue;
            }
        } else if ct_names.contains(&sp.name.as_str()) {
            if let Some(msg_name) = msg {
                if let Some(j) = target.params.iter().enumerate().position(|(j, tp)| {
                    !used[j] && tp.name == msg_name
                }) {
                    remap[i] = j;
                    used[j] = true;
                    continue;
                }
            }
            let unused: Vec<usize> = (0..target.params.len())
                .filter(|j| !used[*j])
                .collect();
            if unused.len() == 1 {
                remap[i] = unused[0];
                used[unused[0]] = true;
                continue;
            }
        }
    }
    // Final positional fallback when the parameter counts line up.
    for i in 0..n {
        if remap[i] == usize::MAX && !used[i] {
            remap[i] = i;
            used[i] = true;
        }
    }
    if remap.iter().any(|&j| j == usize::MAX) {
        return None;
    }
    Some(remap)
}

pub(crate) fn make_inverse_value(
    target: Value,
    wrt: Option<String>,
    remap: Option<Vec<usize>>,
    display: String,
) -> Value {
    Value::Inverse {
        target: Box::new(target),
        wrt,
        remap,
        display,
    }
}

pub(crate) fn inverse_parts(
    v: &Value,
) -> Option<(Value, Option<String>, Option<Vec<usize>>, String)> {
    let Value::Inverse {
        target,
        wrt,
        remap,
        display,
    } = v
    else {
        return None;
    };
    Some(((**target).clone(), wrt.clone(), remap.clone(), display.clone()))
}

fn is_inverse_value(v: &Value) -> bool {
    matches!(v, Value::Inverse { .. })
}

pub(crate) enum LazyIter {
    Items(std::vec::IntoIter<Value>),
    Range {
        cur: i128,
        start: i128,
        end: i128,
        inclusive: bool,
        reversed: bool,
        done: bool,
    },
}

impl LazyIter {
    pub(crate) fn range(start: i128, end: i128, inclusive: bool, reversed: bool) -> Self {
        if !reversed {
            Self::Range {
                cur: start,
                start,
                end,
                inclusive,
                reversed,
                done: false,
            }
        } else {
            let nonempty = if inclusive { start <= end } else { start < end };
            if !nonempty {
                Self::Range {
                    cur: start,
                    start,
                    end,
                    inclusive,
                    reversed,
                    done: true,
                }
            } else {
                Self::Range {
                    cur: if inclusive { end } else { end - 1 },
                    start,
                    end,
                    inclusive,
                    reversed,
                    done: false,
                }
            }
        }
    }

    pub(crate) fn range_count(&self) -> Option<u128> {
        match self {
            LazyIter::Range {
                start,
                end,
                inclusive,
                ..
            } => Some(dist::range_len(*start, *end, *inclusive)),
            LazyIter::Items(_) => None,
        }
    }

    pub(crate) fn next_value(&mut self) -> Option<Value> {
        match self {
            LazyIter::Items(it) => it.next(),
            LazyIter::Range {
                cur,
                start,
                end,
                inclusive,
                reversed,
                done,
            } => {
                if *done {
                    return None;
                }
                if !*reversed {
                    let ok = if *inclusive { *cur <= *end } else { *cur < *end };
                    if !ok {
                        *done = true;
                        return None;
                    }
                    let val = *cur;
                    if let Some(next) = cur.checked_add(1) {
                        *cur = next;
                    } else {
                        *done = true;
                    }
                    Some(Value::Int(val))
                } else {
                    if *cur < *start {
                        *done = true;
                        return None;
                    }
                    let val = *cur;
                    if *cur == i128::MIN {
                        *done = true;
                    } else {
                        *cur -= 1;
                    }
                    Some(Value::Int(val))
                }
            }
        }
    }
}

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
    channel_queue_ids: BTreeMap<(String, String), VecDeque<u64>>,
    named_channel_queue_ids: BTreeMap<String, VecDeque<u64>>,
    consumed_channel_msgs: BTreeSet<u64>,
    next_channel_msg_id: u64,
    pub scheme_functors: BTreeMap<String, (Vec<Param>, Vec<Spanned<TopDecl>>)>,
    scheme_functor_siblings: BTreeMap<String, BTreeMap<String, String>>,
    next_functor_inst_id: u64,
    pub zk_txs: BTreeMap<String, ZkTxDef>,
    pub zk_tx_states: BTreeMap<String, BTreeMap<String, Value>>,
    pub scenarios: Vec<ScenarioDef>,
    pub tests: Vec<TestDef>,
    pub benches: Vec<BenchDef>,
    pub enums: BTreeMap<String, Vec<String>>,
    pub structs: BTreeMap<String, Vec<String>>,
    pub type_aliases: BTreeMap<String, proofoven_syntax::TypeExpr>,
    pub modules: BTreeMap<String, BTreeMap<String, Value>>,
    pub stubs: BTreeMap<String, String>,
    pub stub_output_bytes: BTreeMap<String, usize>,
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
    vm_fallback_reported: BTreeSet<String>,
    pub active_yields: Option<Vec<Value>>,
    /// When property testing / shrinking, overrides `<-$` samples in order.
    pub sample_log: Option<Vec<Value>>,
    pub sample_replay: Option<std::collections::VecDeque<Value>>,
    pub suppress_logs: bool,
    pub active_imports: BTreeSet<PathBuf>,
    pub loaded_imports: BTreeMap<PathBuf, BTreeMap<String, Value>>,
    import_stack: Vec<PathBuf>,
    import_defs: BTreeMap<PathBuf, ImportedDefs>,
    pub vm_enabled: bool,
    pub vm_fn_ids: BTreeMap<String, usize>,
    pub vm_chunks: std::sync::Arc<Vec<Option<std::sync::Arc<crate::vm::BytecodeChunk>>>>,
    pub vm_byte_luts: Vec<Option<Box<[Option<u8>; 256]>>>,
    pub vm_lut_count: usize,
    pub vm_lut_watched_globals: BTreeSet<String>,
    vm_dirty: bool,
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
            structs: BTreeMap::new(),
            type_aliases: BTreeMap::new(),
            modules: BTreeMap::new(),
            stubs: BTreeMap::new(),
            stub_output_bytes: BTreeMap::new(),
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
        for (name, &id) in fn_ids {
            if chunks[id].is_none() {
                if let Some(def) = self.fns.get(name) {
                    chunks[id] = crate::vm::try_compile_fn(name, def, fn_ids, type_aliases)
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
        cloned.structs = self.structs.clone();
        cloned.type_aliases = self.type_aliases.clone();
        cloned.modules = self.modules.clone();
        cloned.stubs = self.stubs.clone();
        cloned.stub_output_bytes = self.stub_output_bytes.clone();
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

    /// Look up a variable in active `using` overrides, current frame locals, and root user scope
    /// (excluding the global stdlib fallback).
    pub fn lookup_user_var(&self, name: &str) -> Option<Value> {
        for u in self.using_stack.iter().rev() {
            if let Some(v) = u.get(name) {
                return Some(v.clone());
            }
        }
        let base = self.frame_bases.last().copied().unwrap_or(0);
        for scope in self.scopes[base..].iter().rev() {
            if let Some(v) = scope.get(name) {
                return Some(v.clone());
            }
        }
        if base > 0 {
            if let Some(v) = self.scopes[0].get(name) {
                return Some(v.clone());
            }
        }
        None
    }

    /// EVL-28: Dynamically resolve `Z_<n>` / `F_<n>` (integer literal suffix) or
    /// `Z_<ident>` / `F_<ident>` where `<ident>` is bound in user scope to a positive integer.
    pub fn resolve_dynamic_mod_ring(&self, name: &str) -> Option<Value> {
        let suffix = name.strip_prefix("Z_").or_else(|| name.strip_prefix("F_"))?;
        if suffix.is_empty() {
            return None;
        }
        if suffix.bytes().all(|b| b.is_ascii_digit()) {
            if let Ok(n) = parse_raw_bigint(suffix) {
                if n.is_positive() {
                    return Some(math::make_mod_ring(n));
                }
            }
            return None;
        }
        if let Some(bound) = self.lookup_user_var(suffix) {
            let modulus = match bound {
                Value::Int(k) if k > 0 => Some(BigInt::from(k)),
                Value::BigInt(b) if b.is_positive() => Some(b),
                _ => None,
            };
            if let Some(m) = modulus {
                return Some(math::make_mod_ring(m));
            }
        }
        None
    }

    pub fn lookup_var(&self, name: &str) -> Option<Value> {
        if let Some(v) = self.lookup_user_var(name) {
            return Some(v);
        }
        if let Some(v) = self.resolve_dynamic_mod_ring(name) {
            return Some(v);
        }
        stdlib::lookup_stdlib(name).cloned()
    }

    pub fn set_var(&mut self, name: String, value: Value) {
        let base = self.frame_bases.last().copied().unwrap_or(0);
        for i in (base..self.scopes.len()).rev() {
            if self.scopes[i].contains_key(&name) {
                if i == 0 {
                    if let Some(&id) = self.vm_fn_ids.get(&name) {
                        if !matches!(&value, Value::BuiltinFn(tag) if tag == &format!("fn:{name}")) {
                            let chunks = std::sync::Arc::make_mut(&mut self.vm_chunks);
                            if id < chunks.len() {
                                chunks[id] = None;
                            }
                            self.invalidate_vm_luts();
                        }
                    } else if !self.vm_lut_watched_globals.is_empty()
                        && self.vm_lut_watched_globals.contains(&name)
                    {
                        self.invalidate_vm_luts();
                    }
                }
                self.scopes[i].insert(name, value);
                return;
            }
        }
        let is_root = self.scopes.len() == 1;
        if is_root {
            if let Some(&id) = self.vm_fn_ids.get(&name) {
                if !matches!(&value, Value::BuiltinFn(tag) if tag == &format!("fn:{name}")) {
                    let chunks = std::sync::Arc::make_mut(&mut self.vm_chunks);
                    if id < chunks.len() {
                        chunks[id] = None;
                    }
                    self.invalidate_vm_luts();
                }
            } else if !self.vm_lut_watched_globals.is_empty()
                && self.vm_lut_watched_globals.contains(&name)
            {
                self.invalidate_vm_luts();
            }
        }
        if let Some(top) = self.scopes.last_mut() {
            top.insert(name, value);
        }
    }

    pub fn push_frame(&mut self) {
        let base = self.scopes.len();
        self.frame_bases.push(base);
        self.scopes.push(BTreeMap::new());
    }

    pub fn pop_frame(&mut self) {
        if let Some(base) = self.frame_bases.pop() {
            if base >= 1 {
                self.scopes.truncate(base);
            }
        }
        if self.frame_bases.is_empty() {
            self.frame_bases.push(0);
        }
    }

    pub fn define_local(&mut self, name: String, value: Value) {
        if self.scopes.len() == 1
            && !self.vm_lut_watched_globals.is_empty()
            && self.vm_lut_watched_globals.contains(&name)
        {
            self.invalidate_vm_luts();
        }
        if let Some(top) = self.scopes.last_mut() {
            top.insert(name, value);
        }
    }

    pub fn push_scope(&mut self) {
        self.scopes.push(BTreeMap::new());
    }

    pub fn pop_scope(&mut self) {
        if self.scopes.len() > 1 {
            self.scopes.pop();
        }
    }

    pub fn record_trace(&mut self, kind: &str, detail: String) {
        if self.suppress_logs {
            return;
        }
        self.trace.push(TraceEvent {
            step: self.trace.len(),
            round: self.current_round,
            party: self.current_party.clone(),
            kind: kind.to_string(),
            detail,
        });
    }

    pub fn record_ro_query(&mut self, oracle: &str, input: &str, output: &str) {
        if self.suppress_logs {
            return;
        }
        if let Some(party) = self.current_party.clone() {
            let pv = self
                .party_views
                .entry(party.clone())
                .or_insert_with(|| PartyView::new(party));
            pv.ro_queries
                .push((oracle.to_string(), input.to_string(), output.to_string()));
        }
        self.record_trace("ro_query", format!("{oracle}({input}) -> {output}"));
    }

    fn extract_stub_output_bytes(&mut self, ty: Option<&proofoven_syntax::TypeExpr>) -> Option<usize> {
        use proofoven_syntax::TypeExpr;
        let t = ty?;
        let ret = match t {
            TypeExpr::Fn { ret, .. } => ret.as_ref(),
            other => other,
        };
        if let TypeExpr::Bits(Some(expr)) = ret {
            if let Ok(v) = self.eval_expr_cf(expr) {
                if let Ok(bits) = v.as_i128() {
                    if bits > 0 {
                        return Some(((bits as usize) + 7) / 8);
                    }
                }
            }
        }
        None
    }

    fn target_params_for(
        &self,
        target: &Value,
    ) -> Result<Vec<(String, Option<TypeExpr>)>, String> {
        match target {
            Value::BuiltinFn(tag) => {
                if let Some(key) = tag.strip_prefix("fn:") {
                    let def = self
                        .fns
                        .get(key)
                        .ok_or_else(|| format!("E_INVERSE_NOT_FOUND: undefined function `{}`", display_from_any_internal(key)))?;
                    Ok(def
                        .params
                        .iter()
                        .map(|p| (p.name.clone(), p.ty.clone()))
                        .collect())
                } else if let Some(key) = tag.strip_prefix("sbox:") {
                    let def = self
                        .sboxes
                        .get(key)
                        .ok_or_else(|| format!("E_INVERSE_NOT_FOUND: undefined sbox `{}`", display_from_any_internal(key)))?;
                    Ok(vec![(def.param.name.clone(), def.param.ty.clone())])
                } else {
                    Err(format!(
                        "E_NOT_INVERTIBLE: builtin `{tag}` is not invertible"
                    ))
                }
            }
            Value::Closure { params, .. } => Ok(params
                .iter()
                .map(|p| (p.name.clone(), p.ty.clone()))
                .collect()),
            other if is_inverse_value(&other) => {
                let display = inverse_parts(&other)
                    .map(|(_, _, _, d)| d)
                    .unwrap_or_else(|| "<inverse>".to_string());
                Err(format!(
                    "E_NOT_INVERTIBLE: inverting `{display}` again is not supported"
                ))
            }
            other => Err(format!(
                "E_INVERSE_NOT_FOUND: cannot invert non-function value of type {}",
                other.type_name()
            )),
        }
    }

    fn target_param_count(&self, target: &Value) -> Option<usize> {
        match target {
            Value::BuiltinFn(tag) => {
                if let Some(key) = tag.strip_prefix("fn:") {
                    self.fns.get(key).map(|d| d.params.len())
                } else if tag.starts_with("sbox:") {
                    Some(1)
                } else {
                    None
                }
            }
            Value::Closure { params, .. } => Some(params.len()),
            other if is_inverse_value(other) => inverse_parts(other)
                .and_then(|(t, _, _, _)| self.target_param_count(&t)),
            _ => None,
        }
    }

    fn register_scheme_inverse_metadata(&mut self, ast: &SourceFile) {
        let schemes = proofoven_ir::schemes::analyze_all_schemes(ast);
        for info in &schemes {
            let Some(kind) = info.effective_kind else {
                continue;
            };
            let qparts: Vec<&str> = info.qualified_name.split('.').collect();
            let scheme_name = qparts.last().copied().unwrap_or(info.name.as_str());
            let module_path: Vec<String> = qparts[..qparts.len().saturating_sub(1)]
                .iter()
                .map(|s| (*s).to_string())
                .collect();
            let key_for = |method: &str| {
                QualifiedName::new(
                    module_path.clone(),
                    Some(scheme_name.to_string()),
                    method,
                )
                .internal_name()
            };
            let role_method = |role: &str| {
                info.methods
                    .iter()
                    .find(|m| m.role_key.as_deref() == Some(role))
            };
            if let Some(roles) = info.roles.as_ref() {
                for m in &info.methods {
                    let mkey = key_for(&m.name);
                    let wrt_name = match m.role_key.as_deref() {
                        Some("encrypt") | Some("encode") => roles.msg.clone(),
                        Some("decrypt") | Some("decode") => roles.ct.first().cloned(),
                        _ => None,
                    };
                    if let Some(w) = wrt_name {
                        self.scheme_method_wrt.insert(mkey, w);
                    }
                }
            }
            for m in &info.methods {
                let mkey = key_for(&m.name);
                let role = m.role_key.as_deref();
                if let Some(reason) = scheme_method_not_invertible_reason(info, kind, role, m) {
                    self.scheme_inverse_blocked.insert(mkey, reason);
                    continue;
                }
                if !matches!(
                    kind,
                    SchemeKind::SymEnc | SchemeKind::BlockCipher | SchemeKind::Codec
                ) {
                    self.scheme_inverse_blocked.insert(
                        mkey,
                        format!("scheme `{}` ({kind}) is not invertible", info.name),
                    );
                    continue;
                }
                let partner_role = match role {
                    Some("encrypt") => Some("decrypt"),
                    Some("decrypt") => Some("encrypt"),
                    Some("encode") => Some("decode"),
                    Some("decode") => Some("encode"),
                    _ => None,
                };
                if let Some(pr) = partner_role {
                    if let Some(partner) = role_method(pr) {
                        if !partner.is_alias {
                            if let Some(remap) = compute_scheme_remap(info, m, partner) {
                                self.scheme_inverse_redirects.insert(
                                    mkey,
                                    SchemeInverseRedirect {
                                        target_key: key_for(&partner.name),
                                        remap,
                                        display: format!("{}.{}", info.name, partner.name),
                                    },
                                );
                            }
                        }
                    }
                }
            }
        }
    }

    /// Build a first-class inverse value for a function/closure/sbox value.
    pub(crate) fn invert_function_value(
        &mut self,
        target: Value,
        wrt: Option<String>,
    ) -> Result<Value, String> {
        match target {
            Value::BuiltinFn(tag) => {
                if let Some(key) = tag.strip_prefix("fn:") {
                    let wrt = wrt.or_else(|| self.scheme_method_wrt.get(key).cloned());
                    if let Some(redirect) = self.scheme_inverse_redirects.get(key).cloned() {
                        let target_val =
                            Value::BuiltinFn(format!("fn:{}", redirect.target_key));
                        return Ok(make_inverse_value(
                            target_val,
                            None,
                            Some(redirect.remap),
                            redirect.display,
                        ));
                    }
                    if let Some(reason) = self.scheme_inverse_blocked.get(key) {
                        return Err(format!("E_NOT_INVERTIBLE: {reason}"));
                    }
                    if let Some(partner) = self.inverse_pairs.get(key).cloned() {
                        let target_val = if self.fns.contains_key(&partner) {
                            Value::BuiltinFn(format!("fn:{partner}"))
                        } else if self.sboxes.contains_key(&partner) {
                            Value::BuiltinFn(format!("sbox:{partner}"))
                        } else {
                            return Err(format!(
                                "E_INVERSE_NOT_FOUND: inverse `{}` registered for `{}` does not exist",
                                display_from_any_internal(&partner),
                                display_from_any_internal(key)
                            ));
                        };
                        let Some(n) = self.target_param_count(&target_val) else {
                            return Err(format!(
                                "E_NOT_INVERTIBLE: function `{}` has no callable inverse target",
                                display_from_any_internal(key)
                            ));
                        };
                        return Ok(make_inverse_value(
                            target_val,
                            wrt,
                            Some((0..n).collect()),
                            format!("{}^-1", display_from_any_internal(key)),
                        ));
                    }
                    if let Some(def) = self.fns.get(key) {
                        if def.attrs.iter().any(|a| a.name == "one_way") {
                            return Err(format!(
                                "E_NOT_INVERTIBLE: function `{}` is marked @one_way and cannot be inverted",
                                display_from_any_internal(key)
                            ));
                        }
                    }
                    return Ok(make_inverse_value(
                        Value::BuiltinFn(tag.clone()),
                        wrt,
                        None,
                        format!("{}^-1", display_from_any_internal(key)),
                    ));
                }
                if let Some(key) = tag.strip_prefix("sbox:") {
                    return Ok(make_inverse_value(
                        Value::BuiltinFn(tag.clone()),
                        wrt,
                        None,
                        format!("{}^-1", display_from_any_internal(key)),
                    ));
                }
                Err(format!(
                    "E_NOT_INVERTIBLE: builtin `{tag}` is not invertible"
                ))
            }
            Value::Closure { .. } => Ok(make_inverse_value(
                target,
                wrt,
                None,
                "<lambda>^-1".to_string(),
            )),
            other if is_inverse_value(&other) => {
                let display = inverse_parts(&other)
                    .map(|(_, _, _, d)| d)
                    .unwrap_or_else(|| "<inverse>".to_string());
                Err(format!(
                    "E_NOT_INVERTIBLE: inverting `{display}` again is not supported"
                ))
            }
            other => Err(format!(
                "E_INVERSE_NOT_FOUND: cannot invert non-function value of type {}",
                other.type_name()
            )),
        }
    }

    fn finite_domain_spec(
        &mut self,
        ty: Option<&TypeExpr>,
        depth: usize,
    ) -> Result<Option<FiniteDomain>, String> {
        if depth > 16 {
            return Ok(None);
        }
        let Some(ty) = ty else {
            return Ok(None);
        };
        match ty {
            TypeExpr::Bits(Some(expr)) => {
                let w = self
                    .eval_expr_cf(expr)
                    .map_err(|e| e.into_error_string())?
                    .as_i128()
                    .map_err(|e| format!("invalid Bits width: {e}"))?;
                if w <= 0 {
                    return Err(format!("invalid Bits width {w}"));
                }
                if w > 16 {
                    return Err(format!(
                        "E_NOT_INVERTIBLE: Bits({w}) domain exceeds the tabulation limit Bits(<= 16)"
                    ));
                }
                Ok(Some(FiniteDomain::Bits(w as u32)))
            }
            TypeExpr::Bits(None) => Ok(None),
            TypeExpr::Named { path, args } => {
                let last = path.last().map(String::as_str).unwrap_or("");
                match last {
                    "Byte" => return Ok(Some(FiniteDomain::Byte)),
                    "Bool" => return Ok(Some(FiniteDomain::Bool)),
                    _ => {}
                }
                if let Some(rest) = last.strip_prefix("Z_") {
                    if let Ok(n) = rest.parse::<i128>() {
                        if n <= 0 {
                            return Err(format!("invalid modulus {n}"));
                        }
                        if n > 65_536 {
                            return Err(format!(
                                "E_NOT_INVERTIBLE: Z_{n} domain exceeds the tabulation limit 2^16"
                            ));
                        }
                        return Ok(Some(FiniteDomain::Mod(n)));
                    }
                }
                if last == "Z" && args.len() == 1 {
                    if let TypeArg::Expr(e) = &args[0] {
                        let n = self
                            .eval_expr_cf(e)
                            .map_err(|err| err.into_error_string())?
                            .as_i128()
                            .map_err(|err| format!("invalid modulus: {err}"))?;
                        if n <= 0 {
                            return Err(format!("invalid modulus {n}"));
                        }
                        if n > 65_536 {
                            return Err(format!(
                                "E_NOT_INVERTIBLE: Z({n}) domain exceeds the tabulation limit 2^16"
                            ));
                        }
                        return Ok(Some(FiniteDomain::Mod(n)));
                    }
                }
                if let Some(alias) = self.type_aliases.get(last).cloned() {
                    return self.finite_domain_spec(Some(&alias), depth + 1);
                }
                if let Some(Value::Map(m)) = self.lookup_var(last) {
                    if matches!(m.get("__type"), Some(Value::Str(t)) if t == "ModRing" || t == "GFField") {
                        if let Some(modv) = m.get("modulus") {
                            if let Ok(n) = value_to_bigint(modv)?.try_into() {
                                let n: i128 = n;
                                if n > 0 && n <= 65_536 {
                                    return Ok(Some(FiniteDomain::Mod(n)));
                                }
                            }
                        }
                    }
                }
                Ok(None)
            }
            _ => Ok(None),
        }
    }

    fn finite_domain_values(
        &mut self,
        ty: Option<&TypeExpr>,
        display: &str,
        wrt_name: &str,
    ) -> Result<Vec<Value>, String> {
        let spec = self
            .finite_domain_spec(ty, 0)?
            .ok_or_else(|| {
                format!(
                    "E_NOT_INVERTIBLE: cannot invert `{display}` by tabulation: parameter `{wrt_name}` has no small finite domain (supported: Byte, Bool, Bits(n <= 16), Z(n)/Z_n with n <= 2^16); register an explicit inverse with @inverse"
                )
            })?;
        let raw_vals: Vec<Value> = match spec {
            FiniteDomain::Byte => (0u16..=255).map(|b| Value::Byte(b as u8)).collect(),
            FiniteDomain::Bool => vec![Value::Bool(false), Value::Bool(true)],
            FiniteDomain::Bits(w) => (0u64..(1u64 << w))
                .map(|i| Value::Int(i as i128))
                .collect(),
            FiniteDomain::Mod(n) => (0..n).map(|i| Value::Int(i)).collect(),
        };
        let mut out = Vec::with_capacity(raw_vals.len());
        for v in raw_vals {
            out.push(coerce_for_type_expr(v, ty, self)?);
        }
        Ok(out)
    }

    fn has_small_tab_domain(&self, ty: Option<&TypeExpr>) -> bool {
        let Some(ty) = ty else { return false; };
        match ty {
            TypeExpr::Named { path, args } => {
                let last = path.last().map(String::as_str).unwrap_or("");
                match last {
                    "Byte" | "Bool" => true,
                    "Z" if args.len() == 1 => {
                        if let TypeArg::Expr(e) = &args[0] {
                            self.eval_const_i128(e).ok().is_some_and(|n| n > 0 && n <= 65_536)
                        } else { false }
                    }
                    _ => {
                        if let Some(rest) = last.strip_prefix("Z_") {
                            rest.parse::<i128>().ok().is_some_and(|n| n > 0 && n <= 65_536)
                        } else if let Some(alias) = self.type_aliases.get(last) {
                            let alias = alias.clone();
                            self.has_small_tab_domain(Some(&alias))
                        } else { false }
                    }
                }
            }
            TypeExpr::Bits(Some(e)) => self
                .eval_const_i128(e)
                .ok()
                .is_some_and(|w| (1..=16).contains(&w)),
            _ => false,
        }
    }

    fn eval_const_i128(&self, expr: &Spanned<Expr>) -> Result<i128, String> {
        match &expr.node {
            Expr::Int(n) => Ok(*n),
            Expr::Bits { raw, .. } => {
                let cleaned: String = raw.chars().filter(|c| *c != '_').collect();
                if let Some(hex) = cleaned.strip_prefix("0x").or_else(|| cleaned.strip_prefix("0X")) {
                    i128::from_str_radix(hex, 16).map_err(|e| e.to_string())
                } else {
                    cleaned.parse::<i128>().map_err(|e| e.to_string())
                }
            }
            Expr::Unary { op: UnaryOp::Neg, expr: e } => Ok(-self.eval_const_i128(e)?),
            Expr::Binary { op, lhs, rhs } => {
                let a = self.eval_const_i128(lhs)?;
                let b = self.eval_const_i128(rhs)?;
                match op {
                    BinOp::Add => a.checked_add(b).ok_or("overflow".to_string()),
                    BinOp::Sub => a.checked_sub(b).ok_or("overflow".to_string()),
                    BinOp::Mul => a.checked_mul(b).ok_or("overflow".to_string()),
                    BinOp::Pow if (0..=63).contains(&b) => {
                        a.checked_pow(b as u32).ok_or("overflow".to_string())
                    }
                    _ => Err("unsupported constant expression".to_string()),
                }
            }
            Expr::Ident(n) => {
                if let Some(e) = self.const_exprs.get(n) {
                    self.eval_const_i128(e)
                } else if let Some(Value::Int(v)) = self.lookup_var(n) {
                    Ok(v)
                } else {
                    Err(format!("unknown constant `{n}`"))
                }
            }
            _ => Err("unsupported constant expression".to_string()),
        }
    }

    fn gf_desc_from_expr(&self, expr: &Expr) -> Option<(u8, u64)> {
        let Expr::Call { callee, args, .. } = expr else { return None };
        let Expr::Ident(name) = &callee.node else { return None };
        if name != "GF" || args.is_empty() {
            return None;
        }
        let order = self.eval_const_i128(&args[0].value).ok()?;
        if order < 2 || (order & (order - 1)) != 0 {
            return None;
        }
        let deg = (127 - order.leading_zeros()) as u8;
        let mask = if deg >= 64 { u64::MAX } else { (1u64 << deg) - 1 };
        let low = if let Some(a1) = args.get(1) {
            let p = self.eval_const_i128(&a1.value).unwrap_or(0x11b) as u64;
            if p & (1u64 << deg) != 0 && deg < 64 { p & mask } else { p & mask }
        } else if deg == 8 {
            0x1b
        } else {
            return None;
        };
        Some((deg, low))
    }

    fn build_derive_context(&self) -> proofoven_ir::invert::DeriveContext {
        use proofoven_ir::invert::{DeriveContext, FnDecl};
        let mut ctx = DeriveContext::default();
        for (k, def) in &self.fns {
            let decl = FnDecl {
                name: k.clone(),
                attrs: def.attrs.clone(),
                params: def.params.clone(),
                ret: def.ret.clone(),
                body: def.body.clone(),
                cost: None,
                decreases: None,
            };
            ctx.functions.insert(k.clone(), decl);
            let display = display_from_any_internal(k);
            if display != *k {
                if !ctx.functions.contains_key(&display) {
                    ctx.functions.insert(display, ctx.functions.get(k).unwrap().clone());
                }
            }
        }
        for k in self.sboxes.keys() {
            ctx.sboxes.insert(k.clone());
            let display = display_from_any_internal(k);
            if display != *k {
                ctx.sboxes.insert(display);
            }
        }
        for (k, expr) in &self.const_exprs {
            ctx.consts.insert(k.clone(), expr.clone());
            if let Some(spec) = self.gf_desc_from_expr(&expr.node) {
                ctx.gf_fields.insert(k.clone(), spec);
            }
        }
        ctx.type_aliases = self.type_aliases.clone();
        ctx
    }

    fn try_derive_inverse_call(
        &mut self,
        target: &Value,
        wrt_name: &str,
        wrt_ty: &Option<TypeExpr>,
        args: &[Value],
        _display: &str,
    ) -> Result<Option<Value>, String> {
        let Value::BuiltinFn(tag) = target else {
            return Ok(None);
        };
        let Some(key) = tag.strip_prefix("fn:") else {
            return Ok(None);
        };
        if self.inverse_pairs.contains_key(key) {
            return Ok(None);
        }
        let Some(def) = self.fns.get(key).cloned() else {
            return Ok(None);
        };
        if def.attrs.iter().any(|a| a.name == "one_way") {
            return Ok(None);
        }
        let cache_key = format!("{key}|{wrt_name}");
        if let Some(internal) = self.derived_inverses.get(&cache_key).cloned() {
            if self.fns.contains_key(&internal) {
                let callee = Value::BuiltinFn(format!("fn:{internal}"));
                let out = self.invoke_value(&callee, args.to_vec(), Vec::new(), Vec::new())?;
                return Ok(Some(out));
            }
        }
        let decl = proofoven_ir::invert::FnDecl {
            name: key.to_string(),
            attrs: def.attrs.clone(),
            params: def.params.clone(),
            ret: def.ret.clone(),
            body: def.body.clone(),
            cost: None,
            decreases: None,
        };
        let ctx = self.build_derive_context();
        match proofoven_ir::invert::derive_inverse(&decl, wrt_name, &ctx) {
            Ok(derived) => {
                let internal = format!("__po_derived_inv_{}", self.derived_inverses.len());
                let new_def = FnDef {
                    attrs: derived.attrs,
                    params: derived.params,
                    ret: derived.ret,
                    body: derived.body,
                    env: None,
                };
                self.fns.insert(internal.clone(), new_def);
                self.derived_inverses.insert(cache_key, internal.clone());
                let callee = Value::BuiltinFn(format!("fn:{internal}"));
                let out = self.invoke_value(&callee, args.to_vec(), Vec::new(), Vec::new())?;
                Ok(Some(out))
            }
            Err(err) => {
                if self.has_small_tab_domain(wrt_ty.as_ref()) {
                    Ok(None)
                } else {
                    Err(format!(
                        "{} (and parameter `{wrt_name}` has no small finite domain for tabulation; supported: Byte, Bool, Bits(n <= 16), Z(n)/Z_n with n <= 2^16)",
                        err.message()
                    ))
                }
            }
        }
    }

    fn invoke_inverse_value(
        &mut self,
        inv_target: &Value,
        wrt: &Option<String>,
        remap: &Option<Vec<usize>>,
        display: &str,
        pos_args: Vec<Value>,
        named_args: Vec<(String, Value)>,
    ) -> Result<Value, String> {
        let target = inv_target.clone();
        if let Some(remap) = remap {
            let n = self
                .target_param_count(&target)
                .unwrap_or(remap.len());
            if pos_args.len() != remap.len() {
                return Err(format!(
                    "inverse `{display}` expects {} argument(s), got {}",
                    remap.len(),
                    pos_args.len()
                ));
            }
            let mut args = vec![Value::Unit; n];
            let mut filled = vec![false; n];
            for (i, v) in pos_args.into_iter().enumerate() {
                let j = remap[i];
                if j >= n || filled[j] {
                    return Err(format!(
                        "inverse `{display}` has an invalid argument mapping"
                    ));
                }
                args[j] = v;
                filled[j] = true;
            }
            let mut extra_named = Vec::new();
            let target_param_names: Vec<String> = match &target {
                Value::BuiltinFn(tag) if tag.starts_with("fn:") => self
                    .fns
                    .get(&tag[3..])
                    .map(|d| d.params.iter().map(|p| p.name.clone()).collect())
                    .unwrap_or_default(),
                Value::BuiltinFn(tag) if tag.starts_with("sbox:") => self
                    .sboxes
                    .get(&tag[5..])
                    .map(|d| vec![d.param.name.clone()])
                    .unwrap_or_default(),
                Value::Closure { params, .. } => params.iter().map(|p| p.name.clone()).collect(),
                _ => Vec::new(),
            };
            for (k, v) in named_args {
                if let Some(j) = target_param_names.iter().position(|n| n == &k) {
                    if j < n && !filled[j] {
                        args[j] = v;
                        filled[j] = true;
                    } else {
                        return Err(format!(
                            "duplicate or unknown argument `{k}` for inverse `{display}`"
                        ));
                    }
                } else {
                    extra_named.push((k, v));
                }
            }
            if filled.iter().any(|f| !f) {
                return Err(format!(
                    "inverse `{display}` is missing required argument(s)"
                ));
            }
            return self.invoke_value(&target, args, extra_named, Vec::new());
        }

        let params = self.target_params_for(&target)?;
        let wrt_idx = match wrt {
            Some(name) => params
                .iter()
                .position(|(n, _)| n == name)
                .ok_or_else(|| {
                    format!(
                        "E_NOT_INVERTIBLE: function `{display}` has no parameter named `{name}` (parameters: [{}])",
                        params
                            .iter()
                            .map(|(n, _)| n.as_str())
                            .collect::<Vec<_>>()
                            .join(", ")
                    )
                })?,
            None => {
                if params.is_empty() {
                    return Err(format!(
                        "E_NOT_INVERTIBLE: zero-argument function `{display}` has no wrt parameter to invert"
                    ));
                }
                0
            }
        };
        let wrt_name = params[wrt_idx].0.clone();
        let mut args = vec![Value::Unit; params.len()];
        let mut filled = vec![false; params.len()];
        if pos_args.len() > params.len() {
            return Err(format!(
                "inverse `{display}` expects at most {} argument(s), got {}",
                params.len(),
                pos_args.len()
            ));
        }
        for (i, v) in pos_args.into_iter().enumerate() {
            args[i] = v;
            filled[i] = true;
        }
        for (k, v) in named_args {
            let Some(j) = params.iter().position(|(n, _)| n == &k) else {
                return Err(format!(
                    "unknown named argument '{k}' for inverse `{display}`"
                ));
            };
            if filled[j] {
                return Err(format!(
                    "duplicate argument for parameter '{}' in inverse `{display}`",
                    k
                ));
            }
            args[j] = v;
            filled[j] = true;
        }
        if filled.iter().any(|f| !f) {
            return Err(format!(
                "inverse `{display}` is missing required argument(s)"
            ));
        }
        let target_key = value_key_string(&target);
        let bound_keys: Vec<String> = (0..params.len())
            .filter(|i| *i != wrt_idx)
            .map(|i| value_key_string(&args[i]))
            .collect();
        let cache_key = format!("{}|{}|{}", target_key, wrt_idx, bound_keys.join(","));
        // Phase 11 Step 6: Tier C static derivation (before Tier B fallback for
        // functions whose wrt domain is not tabulatable).
        if let Some(result) = self.try_derive_inverse_call(
            &target,
            &wrt_name,
            &params[wrt_idx].1,
            &args,
            display,
        )? {
            return Ok(result);
        }
        let table = if let Some(existing) = self.inverse_tables.get(&cache_key) {
            existing.clone()
        } else {
            let wrt_ty = params[wrt_idx].1.clone();
            let domain = self.finite_domain_values(wrt_ty.as_ref(), display, &wrt_name)?;
            let mut table: BTreeMap<String, Value> = BTreeMap::new();
            for d in domain {
                let mut call_args = args.clone();
                call_args[wrt_idx] = d.clone();
                let out = self.invoke_value(&target, call_args, Vec::new(), Vec::new())?;
                let out_key = value_key_string(&out);
                if let Some(prev) = table.get(&out_key) {
                    if !values_equal(prev, &d) {
                        return Err(format!(
                            "E_NOT_INVERTIBLE: function `{display}` is not injective on parameter `{wrt_name}`: inputs {} and {} both map to {}",
                            prev.to_display_string(),
                            d.to_display_string(),
                            out.to_display_string()
                        ));
                    }
                } else {
                    table.insert(out_key, d);
                }
            }
            self.inverse_tables.insert(cache_key, table.clone());
            table
        };
        let out_arg = &args[wrt_idx];
        let out_key = value_key_string(out_arg);
        match table.get(&out_key) {
            Some(input) => Ok(input.clone()),
            None => Err(format!(
                "E_NOT_INVERTIBLE: inverse of `{display}` has no preimage for output {} on parameter `{wrt_name}`",
                out_arg.to_display_string()
            )),
        }
    }

    fn eval_decl_sequence_in_ctx(
        &mut self,
        items: &[Spanned<TopDecl>],
        ctx: &NamespaceCtx,
        siblings: &BTreeMap<String, String>,
        current_ns_key: Option<&str>,
        ns_builders: &mut BTreeMap<String, NamespaceBuilder>,
    ) -> Result<Value, ControlFlow> {
        let mut last = Value::Unit;
        // Phase 1: constants and security parameters (so sbox tables can read them).
        for item in items {
            if matches!(
                item.node,
                TopDecl::Const { .. } | TopDecl::SecParam { .. }
            ) {
                last = self.eval_top_decl_in_ctx(
                    &item.node,
                    ctx,
                    siblings,
                    current_ns_key,
                    ns_builders,
                )?;
            }
        }
        // Phase 2: sbox tables (DCL-12: evaluated after consts are registered).
        for item in items {
            if matches!(item.node, TopDecl::SBox { .. }) {
                last = self.eval_top_decl_in_ctx(
                    &item.node,
                    ctx,
                    siblings,
                    current_ns_key,
                    ns_builders,
                )?;
            }
        }
        // Phase 3: all remaining declarations/statements in source order.
        for item in items {
            if matches!(
                item.node,
                TopDecl::Const { .. } | TopDecl::SecParam { .. } | TopDecl::SBox { .. }
            ) {
                continue;
            }
            last = self.eval_top_decl_in_ctx(
                &item.node,
                ctx,
                siblings,
                current_ns_key,
                ns_builders,
            )?;
        }
        Ok(last)
    }

    pub fn load_file(&mut self, ast: &SourceFile) -> Result<Value, String> {
        let mut ns_builders: BTreeMap<String, NamespaceBuilder> = BTreeMap::new();
        let root_ctx = NamespaceCtx::default();
        let root_siblings: BTreeMap<String, String> = BTreeMap::new();
        // Phase 11 Step 5/6: record scheme method invertibility/redirect metadata.
        self.register_scheme_inverse_metadata(ast);
        // First pass: register declarations so mutual recursion and forward references work!
        self.register_decls_in_ctx(
            &ast.items,
            &root_ctx,
            &root_siblings,
            None,
            &mut ns_builders,
        );
        // Second pass: evaluate constants, sbox tables, then remaining declarations/statements.
        let last = self
            .eval_decl_sequence_in_ctx(
                &ast.items,
                &root_ctx,
                &root_siblings,
                None,
                &mut ns_builders,
            )
            .map_err(|cf| cf.into_error_string())?;
        // Apply global using_overrides from EvalOptions
        if !self.opts.using_overrides.is_empty() {
            let mut map = BTreeMap::new();
            for (k, target) in &self.opts.using_overrides {
                if let Some(val) = self.lookup_var(target) {
                    map.insert(k.clone(), val);
                }
            }
            if !map.is_empty() {
                self.using_stack.push(map);
            }
        }
        Ok(last)
    }

    fn sync_namespace_builder(
        &mut self,
        ns_key: &str,
        ns_builders: &BTreeMap<String, NamespaceBuilder>,
    ) {
        if let Some(builder) = ns_builders.get(ns_key) {
            let snap = builder.snapshot();
            if builder.kind() == NamespaceKind::Module {
                self.modules.insert(ns_key.to_string(), snap.clone());
            }
            self.define_local(ns_key.to_string(), Value::Map(snap));
        }
    }

    fn register_decls_in_ctx(
        &mut self,
        items: &[Spanned<TopDecl>],
        ctx: &NamespaceCtx,
        siblings: &BTreeMap<String, String>,
        current_ns_key: Option<&str>,
        ns_builders: &mut BTreeMap<String, NamespaceBuilder>,
    ) {
        for item in items {
            match &item.node {
                TopDecl::Fn {
                    attrs,
                    name,
                    params,
                    ret,
                    body,
                    ..
                } => {
                    let key = ctx.key_for(name);
                    let mut rw_params = params.clone();
                    let mut rw_ret = ret.clone();
                    let mut rw_body = body.clone();
                    if !siblings.is_empty() {
                        let mut shadowed = HashSet::new();
                        rewrite_params(&mut rw_params, siblings, &mut shadowed);
                        if let Some(r) = rw_ret.as_mut() {
                            rewrite_type_expr(r, siblings);
                        }
                        rewrite_stmts(&mut rw_body, siblings, &mut shadowed);
                    }
                    self.fns.insert(
                        key.clone(),
                        FnDef {
                            attrs: attrs.clone(),
                            params: rw_params,
                            ret: rw_ret,
                            body: rw_body,
                            env: None,
                        },
                    );
                    if let Some(&id) = self.vm_fn_ids.get(&key) {
                        let chunks = std::sync::Arc::make_mut(&mut self.vm_chunks);
                        if id < chunks.len() {
                            chunks[id] = None;
                        }
                    } else {
                        let id = self.vm_fn_ids.len();
                        self.vm_fn_ids.insert(key.clone(), id);
                        let chunks = std::sync::Arc::make_mut(&mut self.vm_chunks);
                        chunks.push(None);
                    }
                    self.vm_dirty = true;
                    self.invalidate_vm_luts();
                    self.define_local(key.clone(), Value::BuiltinFn(format!("fn:{key}")));
                    // Phase 11 Step 5: register `@inverse(target)` pairs (both directions).
                    for attr in attrs {
                        if attr.name == "inverse" {
                            if let Some(arg) = attr.args.first() {
                                if let Expr::Ident(target_name) = &arg.value.node {
                                    let target_key = siblings
                                        .get(target_name)
                                        .cloned()
                                        .unwrap_or_else(|| ctx.key_for(target_name));
                                    self.inverse_pairs
                                        .insert(key.clone(), target_key.clone());
                                    self.inverse_pairs.insert(target_key, key.clone());
                                }
                            }
                        }
                    }
                    if let Some(ns_key) = current_ns_key {
                        if let Some(b) = ns_builders.get_mut(ns_key) {
                            b.insert_fn(name, &key);
                        }
                    }
                }
                TopDecl::TypeAlias { name, target, .. } => {
                    let key = ctx.key_for(name);
                    let rw_target = target.clone().map(|mut t| {
                        if !siblings.is_empty() {
                            rewrite_type_expr(&mut t, siblings);
                        }
                        t
                    });
                    if let Some(t) = &rw_target {
                        self.type_aliases.insert(key.clone(), t.clone());
                    }
                    if let Some(ns_key) = current_ns_key {
                        if let Some(b) = ns_builders.get_mut(ns_key) {
                            let desc = rw_target
                                .as_ref()
                                .map(format_type_expr)
                                .unwrap_or_else(|| name.clone());
                            b.insert_type_alias(name, Value::Str(desc));
                        }
                    }
                }
                TopDecl::SBox {
                    name,
                    param,
                    ret,
                    where_binds,
                    table,
                    body,
                    ..
                } => {
                    let key = ctx.key_for(name);
                    // DCL-12: defer table evaluation to the second pass so sibling
                    // constants are already registered and non-integer cells error.
                    let _ = table;
                    let mut rw_param = param.clone();
                    let mut rw_ret = ret.clone();
                    let mut rw_body = body.clone();
                    let mut rw_where = where_binds.clone();
                    if !siblings.is_empty() {
                        let mut shadowed = HashSet::new();
                        rewrite_param(&mut rw_param, siblings, &mut shadowed);
                        if let Some(r) = rw_ret.as_mut() {
                            rewrite_type_expr(r, siblings);
                        }
                        rewrite_stmts(&mut rw_body, siblings, &mut shadowed);
                        for (_, expr) in rw_where.iter_mut() {
                            rewrite_expr(expr, siblings, &HashSet::new());
                        }
                    }
                    self.sboxes.insert(
                        key.clone(),
                        SBoxDef {
                            param: rw_param,
                            ret: rw_ret,
                            where_binds: rw_where,
                            table: None,
                            body: rw_body,
                            env: None,
                        },
                    );
                    let val = Value::BuiltinFn(format!("sbox:{key}"));
                    self.define_local(key.clone(), val.clone());
                    if let Some(ns_key) = current_ns_key {
                        if let Some(b) = ns_builders.get_mut(ns_key) {
                            b.insert_sbox(name, val);
                        }
                    }
                }
                TopDecl::Enum { name, variants, .. } => {
                    let key = ctx.key_for(name);
                    let mut vmap = BTreeMap::new();
                    vmap.insert("__type".to_string(), Value::Str("Enum".to_string()));
                    vmap.insert("__name".to_string(), Value::Str(name.clone()));
                    let mut names = Vec::new();
                    for (vname, fields) in variants {
                        names.push(vname.clone());
                        if fields.is_empty() {
                            vmap.insert(
                                vname.clone(),
                                make_enum_variant(name, vname, Vec::new()),
                            );
                        } else {
                            vmap.insert(
                                vname.clone(),
                                Value::BuiltinFn(format!("ctor:{name}.{vname}")),
                            );
                        }
                    }
                    self.enums.insert(key.clone(), names);
                    let val = Value::Map(vmap);
                    self.define_local(key.clone(), val.clone());
                    if let Some(ns_key) = current_ns_key {
                        if let Some(b) = ns_builders.get_mut(ns_key) {
                            b.insert_enum(name, val);
                        }
                    }
                }
                TopDecl::Struct { name, fields, .. } => {
                    let key = ctx.key_for(name);
                    self.structs
                        .insert(key.clone(), fields.iter().map(|(f, _)| f.clone()).collect());
                    let val = Value::BuiltinFn(format!("struct:{key}"));
                    self.define_local(key.clone(), val.clone());
                    if let Some(ns_key) = current_ns_key {
                        if let Some(b) = ns_builders.get_mut(ns_key) {
                            b.insert_struct(name, val);
                        }
                    }
                }
                TopDecl::Protocol {
                    name,
                    params,
                    oracles,
                    body,
                    ..
                } => {
                    let key = ctx.key_for(name);
                    let mut rw_params = params.clone();
                    let mut rw_oracles = oracles.clone();
                    let mut rw_body = body.clone();
                    if !siblings.is_empty() {
                        let mut shadowed = HashSet::new();
                        rewrite_params(&mut rw_params, siblings, &mut shadowed);
                        for (oname, oexpr) in &mut rw_oracles {
                            rewrite_expr(oexpr, siblings, &shadowed);
                            shadowed.insert(oname.clone());
                        }
                        rewrite_proto_stmts(&mut rw_body, siblings, &mut shadowed);
                    }
                    self.protocols.insert(
                        key.clone(),
                        ProtocolDef {
                            name: key.clone(),
                            params: rw_params,
                            oracles: rw_oracles,
                            body: rw_body,
                            env: None,
                        },
                    );
                    self.define_local(key.clone(), Value::ProtocolRef(key.clone()));
                    if let Some(ns_key) = current_ns_key {
                        if let Some(b) = ns_builders.get_mut(ns_key) {
                            b.insert_protocol(name, &key);
                        }
                    }
                }
                TopDecl::Functionality {
                    name,
                    params,
                    parties,
                    state,
                    leakage,
                    body,
                    ..
                } => {
                    // Register message constructor tags used inside on input / deliver
                    for ps in body {
                        if let ProtoStmt::OnHandler {
                            args, body: hbody, ..
                        } = &ps.node
                        {
                            for a in args {
                                if let Expr::Call { callee, .. } = &a.node {
                                    if let Expr::Ident(cname) = &callee.node {
                                        if self.lookup_var(cname).is_none() {
                                            self.define_local(
                                                cname.clone(),
                                                Value::BuiltinFn(format!("tag:{cname}")),
                                            );
                                        }
                                    }
                                }
                            }
                            self.register_func_deliver_tags(hbody);
                        }
                    }

                    let key = ctx.key_for(name);
                    let mut rw_params = params.clone();
                    let mut rw_state = state.clone();
                    let mut rw_body = body.clone();
                    if !siblings.is_empty() {
                        let mut shadowed = HashSet::new();
                        rewrite_params(&mut rw_params, siblings, &mut shadowed);
                        for (sname, sexpr) in &mut rw_state {
                            rewrite_expr(sexpr, siblings, &shadowed);
                            shadowed.insert(sname.clone());
                        }
                        rewrite_func_proto_stmts(&mut rw_body, siblings, &mut shadowed);
                    }
                    self.functionalities.insert(
                        key.clone(),
                        FunctionalityDef {
                            name: key.clone(),
                            display_name: name.clone(),
                            params: rw_params,
                            parties: parties.clone(),
                            state: rw_state,
                            leakage: leakage.clone(),
                            body: rw_body,
                            env: None,
                        },
                    );
                    let func_val = make_functionality_value(name, &key, parties);
                    self.define_local(key.clone(), func_val.clone());
                    if let Some(ns_key) = current_ns_key {
                        if let Some(b) = ns_builders.get_mut(ns_key) {
                            b.insert_const(name, func_val);
                        }
                    }
                }
                TopDecl::ZkTx {
                    name,
                    public_params,
                    private_params,
                    state,
                    requires,
                    ..
                } => {
                    let key = ctx.key_for(name);
                    let mut rw_pub = public_params.clone();
                    let mut rw_priv = private_params.clone();
                    let mut rw_state = state.clone();
                    let mut rw_req = requires.clone();
                    if !siblings.is_empty() {
                        let mut shadowed = HashSet::new();
                        rewrite_params(&mut rw_pub, siblings, &mut shadowed);
                        rewrite_params(&mut rw_priv, siblings, &mut shadowed);
                        for (sname, sexpr) in &mut rw_state {
                            rewrite_expr(sexpr, siblings, &shadowed);
                            shadowed.insert(sname.clone());
                        }
                        rewrite_stmts(&mut rw_req, siblings, &mut shadowed);
                    }
                    self.zk_txs.insert(
                        key.clone(),
                        ZkTxDef {
                            name: key.clone(),
                            public_params: rw_pub,
                            private_params: rw_priv,
                            state: rw_state,
                            requires: rw_req,
                            env: None,
                        },
                    );
                    let val = Value::BuiltinFn(format!("zktx:{key}"));
                    self.define_local(key.clone(), val.clone());
                    if let Some(ns_key) = current_ns_key {
                        if let Some(b) = ns_builders.get_mut(ns_key) {
                            b.insert_const(name, val);
                        }
                    }
                }
                TopDecl::Stub {
                    name, ty, as_ideal, ..
                } => {
                    let key = ctx.key_for(name);
                    let rw_ty = ty.clone().map(|mut t| {
                        if !siblings.is_empty() {
                            rewrite_type_expr(&mut t, siblings);
                        }
                        t
                    });
                    let ideal = as_ideal
                        .as_ref()
                        .map(|e| e.node.id_string())
                        .unwrap_or_else(|| "RandomOracle".to_string());
                    self.stubs.insert(key.clone(), ideal);
                    if let Some(out_bytes) = self.extract_stub_output_bytes(rw_ty.as_ref()) {
                        self.stub_output_bytes.insert(key.clone(), out_bytes);
                    }
                    let val = Value::BuiltinFn(format!("RO:{key}"));
                    self.define_local(key.clone(), val.clone());
                    if let Some(ns_key) = current_ns_key {
                        if let Some(b) = ns_builders.get_mut(ns_key) {
                            b.insert_stub(name, val);
                        }
                    }
                }
                TopDecl::Module {
                    name, params, body, ..
                } => {
                    let ns_key = ctx.key_for(name);
                    let child_ctx = ctx.enter_module(name);
                    let child_siblings =
                        collect_namespace_siblings(&child_ctx, params, body, siblings);
                    ns_builders.insert(ns_key.clone(), NamespaceBuilder::module(name));
                    self.register_decls_in_ctx(
                        body,
                        &child_ctx,
                        &child_siblings,
                        Some(&ns_key),
                        ns_builders,
                    );
                    let snap = ns_builders[&ns_key].snapshot();
                    self.modules.insert(ns_key.clone(), snap.clone());
                    self.define_local(ns_key.clone(), Value::Map(snap.clone()));
                    if let Some(parent_key) = current_ns_key {
                        if let Some(parent_b) = ns_builders.get_mut(parent_key) {
                            parent_b.insert_nested_namespace(name, snap);
                        }
                    }
                }
                TopDecl::Scheme {
                    name, params, body, ..
                } => {
                    let ns_key = ctx.key_for(name);
                    if is_functor_scheme_params_eval(params) {
                        self.scheme_functors
                            .insert(ns_key.clone(), (params.clone(), body.clone()));
                        self.scheme_functor_siblings
                            .insert(ns_key.clone(), siblings.clone());
                        ns_builders.insert(ns_key.clone(), NamespaceBuilder::scheme(name));
                        let mut snap = ns_builders[&ns_key].snapshot();
                        if ns_key != *name {
                            snap.insert("__functor_key".to_string(), Value::Str(ns_key.clone()));
                        }
                        self.define_local(ns_key.clone(), Value::Map(snap.clone()));
                        if let Some(parent_key) = current_ns_key {
                            if let Some(parent_b) = ns_builders.get_mut(parent_key) {
                                parent_b.insert_nested_namespace(name, snap);
                            }
                        }
                    } else {
                        let child_ctx = ctx.enter_scheme(name);
                        let child_siblings =
                            collect_namespace_siblings(&child_ctx, params, body, siblings);
                        ns_builders.insert(ns_key.clone(), NamespaceBuilder::scheme(name));
                        self.register_decls_in_ctx(
                            body,
                            &child_ctx,
                            &child_siblings,
                            Some(&ns_key),
                            ns_builders,
                        );
                        let snap = ns_builders[&ns_key].snapshot();
                        self.define_local(ns_key.clone(), Value::Map(snap.clone()));
                        if let Some(parent_key) = current_ns_key {
                            if let Some(parent_b) = ns_builders.get_mut(parent_key) {
                                parent_b.insert_nested_namespace(name, snap);
                            }
                        }
                    }
                }
                // D1: `impl` blocks are completely ignored at runtime and never leak bare functions.
                TopDecl::Impl { .. } => {}
                _ => {}
            }
        }
    }

    fn eval_top_decl_in_ctx(
        &mut self,
        decl: &TopDecl,
        ctx: &NamespaceCtx,
        siblings: &BTreeMap<String, String>,
        current_ns_key: Option<&str>,
        ns_builders: &mut BTreeMap<String, NamespaceBuilder>,
    ) -> Result<Value, ControlFlow> {
        match decl {
            TopDecl::Import(items) => {
                for item in items {
                    self.eval_import_item(item).map_err(ControlFlow::Error)?;
                }
                Ok(Value::Unit)
            }
            TopDecl::SecParam { name, default } => {
                let key = ctx.key_for(name);
                let v = if let Some(d) = default {
                    let mut rw = d.clone();
                    if !siblings.is_empty() {
                        rewrite_expr(&mut rw, siblings, &HashSet::new());
                    }
                    self.eval_expr_cf(&rw)?
                } else {
                    Value::Int(128)
                };
                self.define_local(key, v.clone());
                if let Some(ns_key) = current_ns_key {
                    if let Some(b) = ns_builders.get_mut(ns_key) {
                        b.insert_const(name, v.clone());
                    }
                    self.sync_namespace_builder(ns_key, ns_builders);
                }
                Ok(v)
            }
            TopDecl::Const { name, ty, value } => {
                let key = ctx.key_for(name);
                let mut rw_val = value.clone();
                let mut rw_ty = ty.clone();
                if !siblings.is_empty() {
                    rewrite_expr(&mut rw_val, siblings, &HashSet::new());
                    if let Some(t) = rw_ty.as_mut() {
                        rewrite_type_expr(t, siblings);
                    }
                }
                let raw = self.eval_expr_cf(&rw_val)?;
                let v =
                    coerce_for_type_expr(raw, rw_ty.as_ref(), self).map_err(ControlFlow::Error)?;
                self.const_exprs.insert(key.clone(), rw_val.clone());
                self.define_local(key, v.clone());
                if let Some(ns_key) = current_ns_key {
                    if let Some(b) = ns_builders.get_mut(ns_key) {
                        b.insert_const(name, v.clone());
                    }
                    self.sync_namespace_builder(ns_key, ns_builders);
                }
                Ok(v)
            }
            TopDecl::SchemeAlias { name, value, .. } => {
                let key = ctx.key_for(name);
                let mut rw_val = value.clone();
                if !siblings.is_empty() {
                    rewrite_expr(&mut rw_val, siblings, &HashSet::new());
                }
                let v = self.eval_expr_cf(&rw_val)?;
                self.define_local(key, v.clone());
                if let Some(ns_key) = current_ns_key {
                    if let Some(b) = ns_builders.get_mut(ns_key) {
                        b.insert_alias(name, v.clone());
                    }
                    self.sync_namespace_builder(ns_key, ns_builders);
                }
                Ok(v)
            }
            TopDecl::SBox { name, table, where_binds, .. } => {
                // DCL-12/DCL-14: evaluate S-box tables (and their `where` bindings)
                // in the second pass after consts are registered; reject
                // non-integer cells instead of silently dropping them.
                if let Some(elems) = table {
                    let key = ctx.key_for(name);
                    let empty = HashSet::new();
                    self.push_scope();
                    for (bname, bexpr) in where_binds {
                        let mut rw = bexpr.clone();
                        if !siblings.is_empty() {
                            rewrite_expr(&mut rw, siblings, &empty);
                        }
                        let bv = self.eval_expr_cf(&rw)?;
                        self.define_local(bname.clone(), bv);
                    }
                    let mut vals = Vec::with_capacity(elems.len());
                    for (idx, e) in elems.iter().enumerate() {
                        let mut rw = e.clone();
                        if !siblings.is_empty() {
                            rewrite_expr(&mut rw, siblings, &empty);
                        }
                        let v = self.eval_expr_cf(&rw)?;
                        let n = v.as_i128().map_err(|_| {
                            ControlFlow::Error(format!(
                                "sbox `{name}` table entry {idx} must be an integer, got {} ({})",
                                v.to_display_string(),
                                v.type_name()
                            ))
                        })?;
                        vals.push(n);
                    }
                    self.pop_scope();
                    if let Some(sb) = self.sboxes.get_mut(&key) {
                        sb.table = Some(vals);
                    }
                }
                Ok(Value::Unit)
            }
            TopDecl::Stub { name, ty, .. } => {
                if let Some(t) = ty {
                    let key = ctx.key_for(name);
                    if !self.stub_output_bytes.contains_key(&key) {
                        let mut rw_ty = t.clone();
                        if !siblings.is_empty() {
                            rewrite_type_expr(&mut rw_ty, siblings);
                        }
                        if let Some(out_bytes) = self.extract_stub_output_bytes(Some(&rw_ty)) {
                            self.stub_output_bytes.insert(key, out_bytes);
                        }
                    }
                }
                Ok(Value::Unit)
            }
            TopDecl::Module {
                name, params, body, ..
            } => {
                let ns_key = ctx.key_for(name);
                let child_ctx = ctx.enter_module(name);
                let child_siblings =
                    collect_namespace_siblings(&child_ctx, params, body, siblings);
                for p in params {
                    let pkey = child_ctx.key_for(&p.name);
                    let val_opt = if let Some(d) = &p.default {
                        let mut rw_d = d.clone();
                        let mut rw_ty = p.ty.clone();
                        rewrite_expr(&mut rw_d, &child_siblings, &HashSet::new());
                        if let Some(t) = rw_ty.as_mut() {
                            rewrite_type_expr(t, &child_siblings);
                        }
                        let raw = self.eval_expr_cf(&rw_d)?;
                        Some(
                            coerce_for_type_expr(raw, rw_ty.as_ref(), self)
                                .map_err(ControlFlow::Error)?,
                        )
                    } else if p.is_secparam {
                        Some(Value::Int(128))
                    } else {
                        None
                    };
                    if let Some(v) = val_opt {
                        self.define_local(pkey, v.clone());
                        if let Some(b) = ns_builders.get_mut(&ns_key) {
                            b.insert_const(&p.name, v);
                        }
                    }
                }
                self.sync_namespace_builder(&ns_key, ns_builders);
                let last = self.eval_decl_sequence_in_ctx(
                    body,
                    &child_ctx,
                    &child_siblings,
                    Some(&ns_key),
                    ns_builders,
                )?;
                self.sync_namespace_builder(&ns_key, ns_builders);
                if let Some(parent_key) = current_ns_key {
                    let final_map = ns_builders[&ns_key].snapshot();
                    if let Some(parent_b) = ns_builders.get_mut(parent_key) {
                        parent_b.insert_nested_namespace(name, final_map);
                    }
                    self.sync_namespace_builder(parent_key, ns_builders);
                }
                Ok(last)
            }
            TopDecl::Scheme {
                name, params, body, ..
            } => {
                if is_functor_scheme_params_eval(params) {
                    return Ok(Value::Unit);
                }
                let ns_key = ctx.key_for(name);
                let child_ctx = ctx.enter_scheme(name);
                let child_siblings =
                    collect_namespace_siblings(&child_ctx, params, body, siblings);
                for p in params {
                    let pkey = child_ctx.key_for(&p.name);
                    let val_opt = if let Some(d) = &p.default {
                        let mut rw_d = d.clone();
                        let mut rw_ty = p.ty.clone();
                        rewrite_expr(&mut rw_d, &child_siblings, &HashSet::new());
                        if let Some(t) = rw_ty.as_mut() {
                            rewrite_type_expr(t, &child_siblings);
                        }
                        let raw = self.eval_expr_cf(&rw_d)?;
                        Some(
                            coerce_for_type_expr(raw, rw_ty.as_ref(), self)
                                .map_err(ControlFlow::Error)?,
                        )
                    } else if p.is_secparam {
                        Some(Value::Int(128))
                    } else {
                        None
                    };
                    if let Some(v) = val_opt {
                        self.define_local(pkey, v.clone());
                        if let Some(b) = ns_builders.get_mut(&ns_key) {
                            b.insert_const(&p.name, v);
                        }
                    }
                }
                self.sync_namespace_builder(&ns_key, ns_builders);
                let last = self.eval_decl_sequence_in_ctx(
                    body,
                    &child_ctx,
                    &child_siblings,
                    Some(&ns_key),
                    ns_builders,
                )?;
                self.sync_namespace_builder(&ns_key, ns_builders);
                if let Some(parent_key) = current_ns_key {
                    let final_map = ns_builders[&ns_key].snapshot();
                    if let Some(parent_b) = ns_builders.get_mut(parent_key) {
                        parent_b.insert_nested_namespace(name, final_map);
                    }
                    self.sync_namespace_builder(parent_key, ns_builders);
                }
                Ok(last)
            }
            TopDecl::Algebra { name, alias, .. } => {
                let key = ctx.key_for(name);
                if self.lookup_var(&key).is_none() {
                    let v = match alias {
                        Some(TypeExpr::Named { path, .. }) => {
                            let n = path.last().map(|s| s.as_str()).unwrap_or("");
                            match n {
                                "P256" => crypto::p256_namespace(),
                                "Ristretto255" => crypto::ristretto255_namespace(),
                                "BLS12_381" => crypto::bls12_381_namespace(),
                                _ => crypto::ristretto255_namespace(),
                            }
                        }
                        _ => crypto::ristretto255_namespace(),
                    };
                    self.define_local(key, v.clone());
                    if let Some(ns_key) = current_ns_key {
                        if let Some(b) = ns_builders.get_mut(ns_key) {
                            b.insert_const(name, v);
                        }
                        self.sync_namespace_builder(ns_key, ns_builders);
                    }
                }
                Ok(Value::Unit)
            }
            TopDecl::Test { name, body, .. } => {
                let mut rw_body = body.clone();
                if !siblings.is_empty() {
                    let mut shadowed = HashSet::new();
                    rewrite_stmts(&mut rw_body, siblings, &mut shadowed);
                }
                self.tests.push(TestDef {
                    name: name.clone(),
                    is_property: false,
                    trials: 1,
                    body: rw_body,
                });
                Ok(Value::Unit)
            }
            TopDecl::Property {
                name, trials, body, ..
            } => {
                let mut rw_body = body.clone();
                if !siblings.is_empty() {
                    let mut shadowed = HashSet::new();
                    rewrite_stmts(&mut rw_body, siblings, &mut shadowed);
                }
                self.tests.push(TestDef {
                    name: name.clone(),
                    is_property: true,
                    trials: *trials,
                    body: rw_body,
                });
                Ok(Value::Unit)
            }
            TopDecl::Bench { name, body, .. } => {
                let mut rw_body = body.clone();
                if !siblings.is_empty() {
                    let mut shadowed = HashSet::new();
                    rewrite_stmts(&mut rw_body, siblings, &mut shadowed);
                }
                self.benches.push(BenchDef {
                    name: name.clone().unwrap_or_else(|| "bench".to_string()),
                    body: rw_body,
                });
                Ok(Value::Unit)
            }
            TopDecl::Scenario {
                name,
                target,
                seed,
                inputs,
                parties,
                attacks,
                steps,
                expects,
                ..
            } => {
                let mut rw_target = target.clone();
                let mut rw_inputs = inputs.clone();
                let mut rw_steps = steps.clone();
                let mut rw_expects = expects.clone();
                if !siblings.is_empty() {
                    let empty = HashSet::new();
                    rewrite_expr(&mut rw_target, siblings, &empty);
                    rewrite_input_binds(&mut rw_inputs, siblings, &empty);
                    let mut shadowed = HashSet::new();
                    rewrite_stmts(&mut rw_steps, siblings, &mut shadowed);
                    for e in &mut rw_expects {
                        rewrite_expr(e, siblings, &shadowed);
                    }
                }
                self.scenarios.push(ScenarioDef {
                    name: name.clone(),
                    target: rw_target,
                    seed: *seed,
                    inputs: rw_inputs,
                    parties: parties.clone(),
                    steps: rw_steps,
                    expects: rw_expects,
                    attacks: attacks.clone(),
                });
                Ok(Value::Unit)
            }
            TopDecl::Stmt(s) => {
                if siblings.is_empty() {
                    self.eval_stmt_cf(s)
                } else {
                    let mut rw = Spanned::new(s.clone(), proofoven_syntax::Span::default());
                    let mut shadowed = HashSet::new();
                    rewrite_stmt(&mut rw, siblings, &mut shadowed);
                    self.eval_stmt_cf(&rw.node)
                }
            }
            // D1: `impl` blocks are completely ignored at runtime.
            TopDecl::Impl { .. } => Ok(Value::Unit),
            _ => Ok(Value::Unit),
        }
    }

    pub fn eval_expr(&mut self, expr: &Spanned<Expr>) -> Result<Value, String> {
        self.eval_expr_cf(expr).map_err(|e| e.into_error_string())
    }

    pub fn eval_stmt(&mut self, stmt: &Spanned<Stmt>) -> Result<Value, String> {
        self.eval_stmt_cf(&stmt.node).map_err(|e| e.into_error_string())
    }

    pub fn eval_stmts(&mut self, stmts: &[Spanned<Stmt>]) -> Result<Value, String> {
        self.eval_block_cf(stmts).map_err(|e| e.into_error_string())
    }

    pub fn call_fn(&mut self, name: &str, args: Vec<Value>) -> Result<Value, String> {
        let callee = self.resolve_callable_for_host(name)?;
        self.invoke_value(&callee, args, Vec::new(), Vec::new())
    }

    /// Returns true when [`call_fn`] can resolve `name` (bare, dotted, or a unique scoped member).
    pub fn has_callable(&self, name: &str) -> bool {
        self.fns.contains_key(name) || self.resolve_callable_for_host(name).is_ok()
    }

    /// Host-API name resolution for [`call_fn`] (Wave 3 scoping).
    ///
    /// 1. A visible binding (`f`, or a stdlib name).
    /// 2. A dotted path through namespace maps (`M.f`, `Outer.Inner.get`, `S.encrypt`).
    /// 3. A bare member name that matches exactly ONE scheme/module-scoped declaration.
    ///    Ambiguous matches are an error listing every candidate, never a silent pick.
    fn resolve_callable_for_host(&self, name: &str) -> Result<Value, String> {
        if let Some(v) = self.lookup_var(name) {
            return Ok(v);
        }
        if name.contains('.') {
            let mut parts = name.split('.');
            let head = parts.next().unwrap_or_default();
            let mut cur = self
                .lookup_var(head)
                .ok_or_else(|| format!("undefined function: {name}"))?;
            for seg in parts {
                cur = match &cur {
                    Value::Map(m) => m
                        .get(seg)
                        .cloned()
                        .ok_or_else(|| format!("undefined function: {name}"))?,
                    _ => return Err(format!("undefined function: {name}")),
                };
            }
            return Ok(cur);
        }
        let mut matches: Vec<(String, Value)> = Vec::new();
        let mut seen: BTreeSet<String> = BTreeSet::new();
        if let Some(globals) = self.scopes.first() {
            for (key, val) in globals {
                if let Some(q) = proofoven_ir::names::QualifiedName::parse_internal(key) {
                    if q.member == name && !q.is_top_level() && seen.insert(key.clone()) {
                        matches.push((q.display_name(), val.clone()));
                    }
                }
            }
        }
        for key in self.fns.keys() {
            if let Some(q) = proofoven_ir::names::QualifiedName::parse_internal(key) {
                if q.member == name && !q.is_top_level() && seen.insert(key.clone()) {
                    matches.push((q.display_name(), Value::BuiltinFn(format!("fn:{key}"))));
                }
            }
        }
        match matches.len() {
            0 => Err(format!("undefined function: {name}")),
            1 => Ok(matches.pop().map(|(_, v)| v).unwrap_or(Value::Unit)),
            _ => Err(format!(
                "ambiguous function `{name}`: candidates {}; call it by qualified name",
                matches.iter().map(|(d, _)| d.as_str()).collect::<Vec<_>>().join(", ")
            )),
        }
    }

    pub fn call_protocol(
        &mut self,
        name: &str,
        proto_args: Vec<(Option<String>, Value)>,
        using_overrides: Vec<(String, Value)>,
        party_inputs: Vec<(Option<String>, Value)>,
    ) -> Result<Value, String> {
        let mut all_named = Vec::new();
        let mut pos = Vec::new();
        for (k, v) in proto_args.into_iter().chain(party_inputs.into_iter()) {
            if let Some(name) = k {
                all_named.push((name, v));
            } else {
                pos.push(v);
            }
        }
        self.exec_protocol(name, &BTreeMap::new(), pos, all_named, using_overrides)
            .map_err(|e| e.into_error_string())
    }

    fn resolve_import_path(&self, item: &ImportItem) -> Result<PathBuf, String> {
        let mut search_dirs: Vec<PathBuf> = Vec::new();
        if let Some(base) = &self.opts.base_dir {
            search_dirs.push(PathBuf::from(base));
        }
        for d in &self.opts.search_dirs {
            search_dirs.push(PathBuf::from(d));
        }
        if search_dirs.is_empty() {
            if let Ok(cwd) = std::env::current_dir() {
                search_dirs.push(cwd);
            } else {
                search_dirs.push(PathBuf::from("."));
            }
        }
        let mut tried = Vec::new();
        for dir in &search_dirs {
            let mut p1 = dir.clone();
            for seg in &item.path[..item.path.len().saturating_sub(1)] {
                p1.push(seg);
            }
            if let Some(last) = item.path.last() {
                p1.push(format!("{last}.oven"));
            }
            if p1.is_file() {
                return Ok(p1);
            }
            tried.push(p1.display().to_string());

            let mut p2 = dir.clone();
            for seg in &item.path {
                p2.push(seg);
            }
            p2.push("mod.oven");
            if p2.is_file() {
                return Ok(p2);
            }
            tried.push(p2.display().to_string());
        }
        Err(format!(
            "cannot resolve import '{}': tried [{}]",
            item.path.join("."),
            tried.join(", ")
        ))
    }

    fn merge_imported_defs(&mut self, defs: &ImportedDefs) {
        for (k, v) in &defs.fns {
            self.fns.entry(k.clone()).or_insert_with(|| v.clone());
        }
        for (k, v) in &defs.sboxes {
            self.sboxes.entry(k.clone()).or_insert_with(|| v.clone());
        }
        for (k, v) in &defs.inverse_pairs {
            self.inverse_pairs.insert(k.clone(), v.clone());
        }
        for (k, v) in &defs.scheme_inverse_redirects {
            self.scheme_inverse_redirects.insert(k.clone(), v.clone());
        }
        for (k, v) in &defs.scheme_inverse_blocked {
            self.scheme_inverse_blocked.insert(k.clone(), v.clone());
        }
        for (k, v) in &defs.protocols {
            self.protocols.entry(k.clone()).or_insert_with(|| v.clone());
        }
        for (k, v) in &defs.zk_txs {
            self.zk_txs.entry(k.clone()).or_insert_with(|| v.clone());
        }
        for (k, v) in &defs.enums {
            self.enums.entry(k.clone()).or_insert_with(|| v.clone());
        }
        for (k, v) in &defs.structs {
            self.structs.entry(k.clone()).or_insert_with(|| v.clone());
        }
        for (k, v) in &defs.type_aliases {
            self.type_aliases
                .entry(k.clone())
                .or_insert_with(|| v.clone());
        }
        for (k, v) in &defs.stubs {
            self.stubs.entry(k.clone()).or_insert_with(|| v.clone());
        }
        for (k, v) in &defs.stub_output_bytes {
            self.stub_output_bytes.entry(k.clone()).or_insert(*v);
        }
    }

    fn eval_import_item(&mut self, item: &ImportItem) -> Result<(), String> {
        if item.path.is_empty() {
            return Ok(());
        }
        if item.path.first().map(|s| s.as_str()) == Some("std") {
            // Walk `std` namespace tree to bind imported stdlib symbols (e.g. `std.classical.Caesar`, `std.legacy.{DES, MD5}`)
            let mut cur: Option<&Value> = stdlib::lookup_stdlib("std");
            for seg in &item.path[1..] {
                cur = match cur {
                    Some(Value::Map(m)) => m.get(seg),
                    _ => None,
                };
            }
            if !item.group.is_empty() {
                if let Some(Value::Map(m)) = cur {
                    for sym in &item.group {
                        if let Some(val) = m.get(sym) {
                            self.define_local(sym.clone(), val.clone());
                        }
                    }
                }
            } else if let Some(alias) = &item.alias {
                if let Some(val) = cur.or_else(|| {
                    item.path
                        .last()
                        .and_then(|last| stdlib::lookup_stdlib(last))
                }) {
                    self.define_local(alias.clone(), val.clone());
                }
            } else if item.path.len() >= 2 {
                if let (Some(last), Some(val)) = (item.path.last(), cur) {
                    self.define_local(last.clone(), val.clone());
                }
            }
            return Ok(());
        }

        let resolved = self.resolve_import_path(item)?;
        let canon = fs::canonicalize(&resolved).unwrap_or_else(|_| resolved.clone());

        if self.active_imports.contains(&canon) {
            let mut chain: Vec<String> = self
                .import_stack
                .iter()
                .map(|p| p.display().to_string())
                .collect();
            chain.push(canon.display().to_string());
            return Err(format!("circular import detected: {}", chain.join(" -> ")));
        }

        let exports = if let Some(cached) = self.loaded_imports.get(&canon).cloned() {
            if let Some(cached_defs) = self.import_defs.get(&canon).cloned() {
                self.merge_imported_defs(&cached_defs);
            }
            cached
        } else {
            let source = fs::read_to_string(&canon)
                .map_err(|e| format!("failed to read import '{}': {e}", canon.display()))?;
            let ast = proofoven_syntax::parse(&source).map_err(|errs| {
                format!(
                    "parse error in imported file '{}': {errs:?}",
                    canon.display()
                )
            })?;

            let mut child_opts = self.opts.clone();
            child_opts.base_dir = canon
                .parent()
                .map(|p| p.to_string_lossy().into_owned());
            child_opts.scenario_filter = None;
            child_opts.input_overrides.clear();
            child_opts.gen_override = None;
            child_opts.random_inputs = false;

            let mut child = EvalSession::new(child_opts);
            child.active_imports = self.active_imports.clone();
            child.active_imports.insert(canon.clone());
            child.import_stack = self.import_stack.clone();
            child.import_stack.push(canon.clone());
            child.loaded_imports = self.loaded_imports.clone();
            child.import_defs = self.import_defs.clone();

            child.load_file(&ast)?;

            let mut raw_exports: BTreeMap<String, Value> = BTreeMap::new();
            for (k, v) in &child.scopes[0] {
                if k.starts_with("__") {
                    continue;
                }
                if stdlib::lookup_stdlib(k) == Some(v) {
                    continue;
                }
                raw_exports.insert(k.clone(), v.clone());
            }

            let import_mangle = ImportMangle::from_canonical_path(&canon.to_string_lossy());
            let defs = prefix_module_defs(&child, &import_mangle, &mut raw_exports);

            self.op_count += child.op_count;
            self.prints.extend(child.prints);
            self.logs.extend(child.logs);
            self.warnings.extend(child.warnings);
            for (p, ex) in child.loaded_imports {
                self.loaded_imports.entry(p).or_insert(ex);
            }
            for (p, df) in child.import_defs {
                self.import_defs.entry(p).or_insert(df);
            }
            self.loaded_imports.insert(canon.clone(), raw_exports.clone());
            self.import_defs.insert(canon.clone(), defs.clone());
            self.merge_imported_defs(&defs);
            raw_exports
        };

        let mod_name = item.path.join(".");
        if !item.group.is_empty() {
            for sym in &item.group {
                let val = exports.get(sym).cloned().ok_or_else(|| {
                    format!("import error: symbol '{sym}' not found in module '{mod_name}'")
                })?;
                self.define_local(sym.clone(), val);
            }
        } else {
            let ns_name = item
                .alias
                .clone()
                .or_else(|| item.path.last().cloned())
                .unwrap_or_default();
            let mut builder = NamespaceBuilder::module(&ns_name);
            builder.insert_exports(exports);
            let mmap = builder.build();
            self.modules.insert(ns_name.clone(), mmap.clone());
            self.define_local(ns_name, Value::Map(mmap));
        }

        Ok(())
    }

    pub fn to_report(&self, last_value: Value) -> EvalReport {
        let mut report = EvalReport {
            last_value,
            prints: self.prints.clone(),
            logs: self.logs.clone(),
            party_views: self.party_views.clone(),
            trace: self.trace.clone(),
            test_outcomes: self.test_outcomes.clone(),
            bench_outcomes: self.bench_outcomes.clone(),
            op_count: self.op_count,
            warnings: self.warnings.clone(),
        };
        if self.opts.redact_secrets {
            redact_report(&mut report);
        }
        report
    }

    pub fn eval_block_cf(&mut self, stmts: &[Spanned<Stmt>]) -> Result<Value, ControlFlow> {
        match stmts {
            [] => Ok(Value::Unit),
            [only] => self.eval_stmt_cf(&only.node),
            many => self.eval_block_multi(many),
        }
    }

    #[inline(never)]
    fn eval_block_multi(&mut self, stmts: &[Spanned<Stmt>]) -> Result<Value, ControlFlow> {
        let mut last = Value::Unit;
        for st in stmts {
            last = self.eval_stmt_cf(&st.node)?;
        }
        Ok(last)
    }

    fn take_pinned_coin(&mut self) -> Option<Value> {
        let party = self.current_party.clone()?;
        let round = self.current_round;
        let label = self.current_sample_label.clone();
        if let Some(label) = label {
            if let Some(q) = self
                .coin_pins
                .get_mut(&(format!("{party}:{label}"), round))
            {
                if let Some(v) = q.pop_front() {
                    return Some(v);
                }
            }
        }
        if let Some(q) = self.coin_pins.get_mut(&(party.clone(), round)) {
            if let Some(v) = q.pop_front() {
                return Some(v);
            }
        }
        // Pins with an omitted round default to 0; allow them to match the next draw.
        if let Some(q) = self.coin_pins.get_mut(&(party, 0)) {
            if round != 0 {
                if let Some(v) = q.front().cloned() {
                    q.pop_front();
                    return Some(v);
                }
            }
        }
        None
    }

    #[inline(never)]
    fn eval_sample(&mut self, dist_expr: &Spanned<Expr>) -> Result<Value, ControlFlow> {
        // Check replay buffer first (for property counterexample shrinking)
        if let Some(replay) = self.sample_replay.as_mut() {
            if let Some(val) = replay.pop_front() {
                return Ok(val);
            }
        }
        if let Some(pinned) = self.take_pinned_coin() {
            if let Some(log) = self.sample_log.as_mut() {
                log.push(pinned.clone());
            }
            if let Some(party) = self.current_party.clone() {
                let pv = self
                    .party_views
                    .entry(party.clone())
                    .or_insert_with(|| PartyView::new(party));
                pv.coins.push((format!("r{}", self.current_round), pinned.to_display_string()));
            }
            return Ok(pinned);
        }
        let spec = self.eval_expr_cf(dist_expr)?;
        // EVL-29 + EVL-07: If `dist_expr` is a call expression (like `enc.encrypt_batch(...)`,
        // `bernoulli(0.5)`, `cbd(2)`, `discrete_gauss(s)`, `laplace(b)`, `choose(...)`), it
        // either returns a samplable domain/distribution descriptor (`uniform(...)`, `Z(23)`,
        // `GF(...)`, `Bits(n)`, `Set(...)`) which we sample from, or it already produced the
        // sampled outcome directly.
        let val = if matches!(&dist_expr.node, Expr::Call { .. }) && !is_sample_descriptor(&spec) {
            spec
        } else {
            if !is_sample_descriptor(&spec) {
                return Err(ControlFlow::Error(format!(
                    "cannot sample from {} value `{}`: expected a distribution or domain descriptor (e.g. `uniform(...)`, `Z(n)`, `Bits(n)`)",
                    spec.type_name(),
                    spec.to_display_string()
                )));
            }
            dist::sample_from_value(&spec, self).map_err(ControlFlow::Error)?
        };
        if let Some(log) = self.sample_log.as_mut() {
            log.push(val.clone());
        }
        if let Some(party) = self.current_party.clone() {
            let pv = self
                .party_views
                .entry(party.clone())
                .or_insert_with(|| PartyView::new(party));
            pv.coins.push((format!("r{}", self.current_round), val.to_display_string()));
        }
        Ok(val)
    }

    #[inline(never)]
    fn eval_stmt_assign(
        &mut self,
        pattern: &Pattern,
        ty: Option<&proofoven_syntax::TypeExpr>,
        value: &Spanned<Expr>,
    ) -> Result<Value, ControlFlow> {
        let raw_val = self.eval_expr_cf(value)?;
        let val = coerce_for_type_expr(raw_val, ty, self).map_err(ControlFlow::Error)?;
        if let Some((root_name, steps)) = extract_nested_lhs_path(pattern, value) {
            let mut eval_steps = Vec::with_capacity(steps.len());
            for step in steps {
                match step {
                    LhsStep::Index(idx_expr) => {
                        let iv = self.eval_expr_cf(idx_expr)?;
                        eval_steps.push(EvalLhsStep::Index(iv));
                    }
                    LhsStep::Field(f) => {
                        eval_steps.push(EvalLhsStep::Field(f.to_string()));
                    }
                }
            }
            let mut root_val = self
                .lookup_var(&root_name)
                .ok_or_else(|| ControlFlow::Error(format!("undefined variable: {root_name}")))?;
            assign_nested_path(&mut root_val, &eval_steps, val.clone(), &self.structs)
                .map_err(ControlFlow::Error)?;
            self.set_var(root_name, root_val);
        } else {
            self.bind_pattern_assign(pattern, val.clone())?;
        }
        Ok(val)
    }

    #[inline(never)]
    fn eval_stmt_recv(
        &mut self,
        pattern: &Pattern,
        source: &Spanned<Expr>,
        from_recv: bool,
    ) -> Result<Value, ControlFlow> {
        let val = if from_recv {
            if let Some(queued) = self.try_recv_from_channel(source) {
                self.record_trace("recv", queued.to_display_string());
                queued
            } else {
                let evaled = self.eval_expr_cf(source)?;
                if let Value::Str(ref ch) = evaled {
                    if let Some(queued) = self.try_recv_from_channel_name(ch) {
                        self.record_trace("recv", queued.to_display_string());
                        queued
                    } else {
                        evaled
                    }
                } else {
                    evaled
                }
            }
        } else {
            self.eval_expr_cf(source)?
        };
        self.bind_pattern_assign(pattern, val.clone())?;
        Ok(val)
    }

    #[inline(never)]
    fn eval_stmt_return(&mut self, expr: Option<&Spanned<Expr>>) -> Result<Value, ControlFlow> {
        let v = match expr {
            Some(e) => self.eval_expr_cf(e)?,
            None => Value::Unit,
        };
        Err(ControlFlow::Return(v))
    }

    #[inline(never)]
    fn eval_stmt_break(&mut self, expr: Option<&Spanned<Expr>>) -> Result<Value, ControlFlow> {
        let v = match expr {
            Some(e) => Some(self.eval_expr_cf(e)?),
            None => None,
        };
        Err(ControlFlow::Break(v))
    }

    #[inline(never)]
    pub fn eval_stmt_cf(&mut self, stmt: &Stmt) -> Result<Value, ControlFlow> {
        self.tick()?;
        match stmt {
            Stmt::Assign { pattern, ty, value } => {
                self.eval_stmt_assign(pattern, ty.as_ref(), value)
            }
            Stmt::Sample { pattern, dist } => self.eval_stmt_sample(pattern, dist),
            Stmt::Recv {
                pattern,
                source,
                from_recv,
            } => self.eval_stmt_recv(pattern, source, *from_recv),
            Stmt::Verify { cond, abort_msg } => self.eval_stmt_verify(cond, abort_msg.as_deref()),
            Stmt::Assert { cond, msg } => self.eval_stmt_assert(cond, msg.as_deref()),
            Stmt::Print(exprs) => self.eval_stmt_print(exprs),
            Stmt::Log(exprs) => self.eval_stmt_log(exprs),
            Stmt::Output(expr) => self.eval_stmt_output(expr),
            Stmt::Deliver { party, msg } => self.eval_stmt_deliver(party, msg),
            Stmt::Leak(args) => self.eval_stmt_leak(args),
            Stmt::Send { msg, to } => self.eval_stmt_send(msg, to),
            Stmt::Yield(expr) => self.eval_stmt_yield(expr),
            Stmt::Return(expr) => self.eval_stmt_return(expr.as_ref()),
            Stmt::Abort(msg) => self.eval_stmt_abort(msg.as_deref()),
            Stmt::Break(expr) => self.eval_stmt_break(expr.as_ref()),
            Stmt::Continue => Err(ControlFlow::Continue),
            Stmt::For { var, iter, body } => self.eval_stmt_for(var, iter, body),
            Stmt::While { cond, body, .. } => self.eval_stmt_while(cond, body),
            Stmt::Loop { body } => self.eval_stmt_loop(body),
            Stmt::If {
                cond,
                then_branch,
                else_branch,
            } => self.eval_stmt_if(cond, then_branch, else_branch.as_deref()),
            Stmt::Match { scrutinee, arms } => self.eval_stmt_match(scrutinee, arms),
            Stmt::StepRound { round } => self.eval_stmt_step_round(round),
            Stmt::Time { .. } => Err(ControlFlow::Error(
                "`time(...)` is only valid inside a `bench` block".to_string(),
            )),
            Stmt::BigO { .. } => Err(ControlFlow::Error(
                "`bigo(...)` is only valid inside a `bench` block".to_string(),
            )),
            Stmt::Plot { .. } => Err(ControlFlow::Error(
                "`plot(...)` is only valid inside a `bench` block".to_string(),
            )),
            Stmt::Expr(e) => self.eval_expr_cf(e),
        }
    }

    #[inline(never)]
    fn eval_stmt_sample(&mut self, pattern: &Pattern, dist_expr: &Spanned<Expr>) -> Result<Value, ControlFlow> {
        let prev_label = self.current_sample_label.take();
        if let Pattern::Ident(name) = pattern {
            self.current_sample_label = Some(name.clone());
        }
        let val = self.eval_sample(dist_expr);
        self.current_sample_label = prev_label;
        let val = val?;
        self.bind_pattern_assign(pattern, val.clone())?;
        Ok(val)
    }

    #[inline(never)]
    fn eval_stmt_verify(&mut self, cond: &Spanned<Expr>, abort_msg: Option<&str>) -> Result<Value, ControlFlow> {
        let ok = self.eval_expr_cf(cond)?.as_bool().map_err(ControlFlow::Error)?;
        if !ok {
            let msg = abort_msg.unwrap_or("verification_failed").to_string();
            if let Some(party) = self.current_party.clone() {
                let pv = self
                    .party_views
                    .entry(party.clone())
                    .or_insert_with(|| PartyView::new(party));
                pv.aborted = Some(msg.clone());
            }
            self.record_trace("abort", msg.clone());
            return Err(ControlFlow::Abort(msg));
        }
        Ok(Value::Unit)
    }

    #[inline(never)]
    fn eval_stmt_assert(&mut self, cond: &Spanned<Expr>, msg: Option<&str>) -> Result<Value, ControlFlow> {
        // EVL-17: Evaluate comparison operands strictly ONCE so side-effecting calls or RNG draws
        // in `assert(lhs <op> rhs)` are never executed a second time on failure.
        let (ok, detail) = if let Expr::Binary { op, lhs, rhs } = &cond.node {
            let op_str = match op {
                BinOp::Eq => Some("=="),
                BinOp::Ne => Some("!="),
                BinOp::Lt => Some("<"),
                BinOp::Le => Some("<="),
                BinOp::Gt => Some(">"),
                BinOp::Ge => Some(">="),
                _ => None,
            };
            if let Some(op_s) = op_str {
                let lv = self.eval_expr_cf(lhs)?;
                let rv = self.eval_expr_cf(rhs)?;
                let stat_operands = dist::statistical_interval(&lv).is_some()
                    || dist::statistical_interval(&rv).is_some();
                let cmp_ok = match op {
                    BinOp::Eq | BinOp::Ne if !stat_operands => {
                        eval_eq_expr(*op, &lv, &rv, &lhs.node, &rhs.node)?
                            .as_bool()
                            .map_err(ControlFlow::Error)?
                    }
                    BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                        eval_order_expr(*op, &lv, &rv, &lhs.node, &rhs.node)?
                            .as_bool()
                            .map_err(ControlFlow::Error)?
                    }
                    _ => unreachable!(),
                };
                if cmp_ok {
                    (true, None)
                } else {
                    (
                        false,
                        Some(format!(
                            "left: {} {op_s} right: {}",
                            lv.to_display_string(),
                            rv.to_display_string()
                        )),
                    )
                }
            } else {
                let ok = self
                    .eval_expr_cf(cond)?
                    .as_bool()
                    .map_err(ControlFlow::Error)?;
                (ok, None)
            }
        } else {
            let ok = self
                .eval_expr_cf(cond)?
                .as_bool()
                .map_err(ControlFlow::Error)?;
            (ok, None)
        };
        if !ok {
            let base = match msg {
                Some(m) if !m.is_empty() => format!("assertion failed: {m}"),
                _ => "assertion failed".to_string(),
            };
            return Err(ControlFlow::Error(match detail {
                Some(d) => format!("{base} ({d})"),
                None => base,
            }));
        }
        Ok(Value::Unit)
    }

    #[inline(never)]
    fn eval_stmt_print(&mut self, exprs: &[Spanned<Expr>]) -> Result<Value, ControlFlow> {
        let mut parts = Vec::with_capacity(exprs.len());
        for e in exprs {
            let v = self.eval_expr_cf(e)?;
            parts.push(match v {
                Value::Str(s) => s,
                other => other.to_display_string(),
            });
        }
        self.prints.push(parts.join(" "));
        Ok(Value::Unit)
    }

    #[inline(never)]
    fn eval_stmt_log(&mut self, exprs: &[Spanned<Expr>]) -> Result<Value, ControlFlow> {
        if self.suppress_logs {
            return Ok(Value::Unit);
        }
        let mut parts = Vec::with_capacity(exprs.len());
        for e in exprs {
            let v = self.eval_expr_cf(e)?;
            parts.push(match v {
                Value::Str(s) => s,
                other => other.to_display_string(),
            });
        }
        let line = parts.join(" ");
        self.logs.push(line.clone());
        self.record_trace("log", line);
        Ok(Value::Unit)
    }

    #[inline(never)]
    fn eval_stmt_output(&mut self, expr: &Spanned<Expr>) -> Result<Value, ControlFlow> {
        let v = self.eval_expr_cf(expr)?;
        if let Some(party) = self.current_party.clone() {
            let pv = self
                .party_views
                .entry(party.clone())
                .or_insert_with(|| PartyView::new(party));
            pv.outputs.push(v.to_display_string());
        }
        self.record_trace("output", v.to_display_string());
        Ok(v)
    }

    #[inline(never)]
    fn eval_stmt_deliver(&mut self, party: &str, msg: &Spanned<Expr>) -> Result<Value, ControlFlow> {
        let v = self.eval_expr_cf(msg)?;
        if let Some(delivered) = self.active_func_delivered.as_mut() {
            delivered
                .entry(party.to_string())
                .or_default()
                .push(v.clone());
        }
        let pv = self
            .party_views
            .entry(party.to_string())
            .or_insert_with(|| PartyView::new(party));
        pv.outputs.push(v.to_display_string());
        pv.received.push((self.current_round, "F".to_string(), v.to_display_string()));
        self.record_trace("deliver", format!("-> {party}: {v}"));
        Ok(v)
    }

    #[inline(never)]
    fn eval_stmt_leak(&mut self, args: &[CallArg]) -> Result<Value, ControlFlow> {
        let mut parts = Vec::new();
        let mut leak_map = BTreeMap::new();
        let mut leak_pos = Vec::new();
        for a in args {
            let v = self.eval_expr_cf(&a.value)?;
            if let Some(n) = &a.name {
                parts.push(format!("{n}={v}"));
                leak_map.insert(n.clone(), v);
            } else {
                parts.push(v.to_display_string());
                leak_pos.push(v);
            }
        }
        if let Some(leak_log) = self.active_func_leakage.as_mut() {
            let entry = if !leak_map.is_empty() && leak_pos.is_empty() {
                Value::Map(leak_map)
            } else if leak_map.is_empty() && leak_pos.len() == 1 {
                leak_pos.into_iter().next().unwrap()
            } else if leak_map.is_empty() {
                Value::Tuple(leak_pos)
            } else {
                for (i, pv) in leak_pos.into_iter().enumerate() {
                    leak_map.insert(format!("_{i}"), pv);
                }
                Value::Map(leak_map)
            };
            leak_log.push(entry);
        }
        self.record_trace("leak", parts.join(", "));
        Ok(Value::Unit)
    }

    #[inline(never)]
    fn eval_stmt_send(&mut self, msg: &Spanned<Expr>, to: &str) -> Result<Value, ControlFlow> {
        let v = self.eval_expr_cf(msg)?;
        let from = self.current_party.clone().unwrap_or_else(|| "?".to_string());
        self.intercept_and_deliver_message("msg", &from, to, v.clone())?;
        Ok(v)
    }

    #[inline(never)]
    fn eval_stmt_yield(&mut self, expr: &Spanned<Expr>) -> Result<Value, ControlFlow> {
        let v = self.eval_expr_cf(expr)?;
        if let Some(ys) = self.active_yields.as_mut() {
            ys.push(v.clone());
        }
        Ok(v)
    }

    #[inline(never)]
    fn eval_stmt_abort(&mut self, msg: Option<&str>) -> Result<Value, ControlFlow> {
        let m = msg.unwrap_or("abort").to_string();
        if let Some(party) = self.current_party.clone() {
            let pv = self
                .party_views
                .entry(party.clone())
                .or_insert_with(|| PartyView::new(party));
            pv.aborted = Some(m.clone());
        }
        Err(ControlFlow::Abort(m))
    }

    #[inline(never)]
    fn eval_stmt_for(&mut self, var: &Pattern, iter: &Spanned<Expr>, body: &[Spanned<Stmt>]) -> Result<Value, ControlFlow> {
        let mut it = self.eval_iterable_lazy(iter)?;
        let mut last = Value::Unit;
        while let Some(item) = it.next_value() {
            self.tick()?;
            self.bind_pattern_assign(var, item)?;
            match self.eval_block_cf(body) {
                Ok(v) => last = v,
                Err(ControlFlow::Continue) => continue,
                Err(ControlFlow::Break(v)) => return Ok(v.unwrap_or(Value::Unit)),
                Err(other) => return Err(other),
            }
        }
        Ok(last)
    }

    #[inline(never)]
    fn eval_stmt_while(&mut self, cond: &Spanned<Expr>, body: &[Spanned<Stmt>]) -> Result<Value, ControlFlow> {
        let mut last = Value::Unit;
        while self.eval_expr_cf(cond)?.as_bool().map_err(ControlFlow::Error)? {
            self.tick()?;
            match self.eval_block_cf(body) {
                Ok(v) => last = v,
                Err(ControlFlow::Continue) => continue,
                Err(ControlFlow::Break(v)) => return Ok(v.unwrap_or(Value::Unit)),
                Err(other) => return Err(other),
            }
        }
        Ok(last)
    }

    #[inline(never)]
    fn eval_stmt_loop(&mut self, body: &[Spanned<Stmt>]) -> Result<Value, ControlFlow> {
        loop {
            self.tick()?;
            match self.eval_block_cf(body) {
                Ok(_) => {}
                Err(ControlFlow::Continue) => continue,
                Err(ControlFlow::Break(v)) => return Ok(v.unwrap_or(Value::Unit)),
                Err(other) => return Err(other),
            }
        }
    }

    #[inline(never)]
    fn eval_stmt_if(&mut self, cond: &Spanned<Expr>, then_branch: &[Spanned<Stmt>], else_branch: Option<&[Spanned<Stmt>]>) -> Result<Value, ControlFlow> {
        if self.eval_expr_cf(cond)?.as_bool().map_err(ControlFlow::Error)? {
            self.eval_block_cf(then_branch)
        } else if let Some(eb) = else_branch {
            self.eval_block_cf(eb)
        } else {
            Ok(Value::Unit)
        }
    }

    #[inline(never)]
    fn find_match_arm(
        &mut self,
        scrutinee: &Spanned<Expr>,
        arms: &[(Pattern, Vec<Spanned<Stmt>>)],
    ) -> Result<(usize, Vec<(String, Value)>), ControlFlow> {
        let val = self.eval_expr_cf(scrutinee)?;
        for (idx, (pat, _body)) in arms.iter().enumerate() {
            let mut bindings = Vec::new();
            if self.match_pattern(pat, &val, &mut bindings)? {
                return Ok((idx, bindings));
            }
        }
        Err(ControlFlow::Error(format!("non-exhaustive match on {val}")))
    }

    #[inline(never)]
    fn eval_stmt_match(&mut self, scrutinee: &Spanned<Expr>, arms: &[(Pattern, Vec<Spanned<Stmt>>)]) -> Result<Value, ControlFlow> {
        let (arm_idx, bindings) = self.find_match_arm(scrutinee, arms)?;
        let body = &arms[arm_idx].1;
        if bindings.is_empty() {
            return self.eval_block_cf(body);
        }
        self.push_scope();
        for (k, v) in bindings {
            self.define_local(k, v);
        }
        let res = self.eval_block_cf(body);
        self.pop_scope();
        res
    }

    #[inline(never)]
    fn eval_stmt_step_round(&mut self, round: &Spanned<Expr>) -> Result<Value, ControlFlow> {
        let r = self.eval_expr_cf(round)?.as_i128().map_err(ControlFlow::Error)? as u64;
        self.current_round = r;
        self.record_trace("step_round", format!("round {r}"));
        Ok(Value::Int(r as i128))
    }

    fn eval_iterable_lazy(&mut self, expr: &Spanned<Expr>) -> Result<LazyIter, ControlFlow> {
        let v = self.eval_expr_cf(expr)?;
        if dist::is_range_value(&v) {
            let (start, end, inclusive, reversed) =
                dist::range_bounds(&v).map_err(ControlFlow::Error)?;
            return Ok(LazyIter::range(start, end, inclusive, reversed));
        }
        let items = match v {
            Value::List(xs) | Value::Tuple(xs) | Value::Set(xs) => xs,
            Value::Bytes(bs) => bs.into_iter().map(Value::Byte).collect(),
            Value::Matrix {
                rows, cols, data, ..
            } => {
                let mut out = Vec::with_capacity(rows);
                for r in 0..rows {
                    out.push(Value::List(data[r * cols..(r + 1) * cols].to_vec()));
                }
                out
            }
            Value::Str(s) => s.chars().map(|c| Value::Str(c.to_string())).collect(),
            other => {
                return Err(ControlFlow::Error(format!(
                    "value of type {} is not iterable",
                    other.type_name()
                )))
            }
        };
        Ok(LazyIter::Items(items.into_iter()))
    }

    #[allow(dead_code)]
    fn eval_iterable(&mut self, expr: &Spanned<Expr>) -> Result<Vec<Value>, ControlFlow> {
        let mut it = self.eval_iterable_lazy(expr)?;
        if let Some(len) = it.range_count() {
            if len > dist::MAX_RANGE_MATERIALIZE as u128 {
                return Err(ControlFlow::Error(format!(
                    "range length {len} exceeds materialization limit ({})",
                    dist::MAX_RANGE_MATERIALIZE
                )));
            }
        }
        let mut out = Vec::new();
        while let Some(v) = it.next_value() {
            if out.len() >= dist::MAX_RANGE_MATERIALIZE {
                return Err(ControlFlow::Error(format!(
                    "range length exceeds materialization limit ({})",
                    dist::MAX_RANGE_MATERIALIZE
                )));
            }
            out.push(v);
        }
        Ok(out)
    }

    fn bind_pattern_assign(&mut self, pat: &Pattern, val: Value) -> Result<(), ControlFlow> {
        match pat {
            Pattern::Ident(name) => {
                if name != "_" {
                    self.set_var(name.clone(), val);
                }
                Ok(())
            }
            Pattern::Wildcard => Ok(()),
            Pattern::Tuple(pats) => {
                let items = match val {
                    Value::Tuple(xs) | Value::List(xs) => xs,
                    other => {
                        return Err(ControlFlow::Error(format!(
                            "cannot destructure {} into tuple pattern",
                            other.type_name()
                        )))
                    }
                };
                if items.len() != pats.len() {
                    return Err(ControlFlow::Error(format!(
                        "tuple destructuring length mismatch: expected {}, got {}",
                        pats.len(),
                        items.len()
                    )));
                }
                for (p, item) in pats.iter().zip(items.into_iter()) {
                    self.bind_pattern_assign(p, item)?;
                }
                Ok(())
            }
            Pattern::Index { base, index } => {
                let iv = self.eval_expr_cf(index)?;
                let mut container = self
                    .lookup_var(base)
                    .ok_or_else(|| ControlFlow::Error(format!("undefined variable: {base}")))?;
                match &mut container {
                    Value::Map(m) => {
                        let k = match iv {
                            Value::Str(s) => s,
                            other => other.to_display_string(),
                        };
                        m.insert(k, val);
                    }
                    Value::List(xs) => {
                        let idx = iv.as_i128().map_err(ControlFlow::Error)?;
                        let i = if idx < 0 {
                            (xs.len() as i128 + idx) as usize
                        } else {
                            idx as usize
                        };
                        if i < xs.len() {
                            xs[i] = val;
                        } else if i == xs.len() {
                            // Supports sequential array construction like AES expand_key_128: `w[i] = ...`
                            xs.push(val);
                        } else {
                            return Err(ControlFlow::Error(format!(
                                "list index {idx} out of bounds (len {})",
                                xs.len()
                            )));
                        }
                    }
                    Value::Bytes(bs) => {
                        let idx = iv.as_i128().map_err(ControlFlow::Error)?;
                        let i = if idx < 0 {
                            (bs.len() as i128 + idx) as usize
                        } else {
                            idx as usize
                        };
                        let b = val.as_u8().map_err(ControlFlow::Error)?;
                        if i < bs.len() {
                            bs[i] = b;
                        } else if i == bs.len() {
                            bs.push(b);
                        } else {
                            return Err(ControlFlow::Error(format!("bytes index {idx} out of bounds")));
                        }
                    }
                    Value::Matrix {
                        field,
                        rows,
                        cols,
                        data,
                    } => {
                        let idx = iv.as_i128().map_err(ControlFlow::Error)?;
                        let i = if idx < 0 {
                            (*rows as i128 + idx) as usize
                        } else {
                            idx as usize
                        };
                        if i >= *rows {
                            return Err(ControlFlow::Error(format!(
                                "matrix row index {idx} out of bounds (rows {})",
                                *rows
                            )));
                        }
                        let new_row = match val {
                            Value::List(xs) if xs.len() == *cols => xs,
                            Value::Bytes(bs) if bs.len() == *cols => {
                                bs.into_iter().map(Value::Byte).collect()
                            }
                            other => {
                                return Err(ControlFlow::Error(format!(
                                    "matrix row assignment expects list of length {}, got {}",
                                    *cols,
                                    other.type_name()
                                )))
                            }
                        };
                        for (c, cell) in new_row.into_iter().enumerate() {
                            let v = match field {
                                Some(fd) => math::coerce_into_field_desc(fd, &cell)
                                    .unwrap_or(cell),
                                None => cell,
                            };
                            data[i * *cols + c] = v;
                        }
                    }
                    other => {
                        return Err(ControlFlow::Error(format!(
                            "cannot index-assign into {}",
                            other.type_name()
                        )))
                    }
                }
                self.set_var(base.clone(), container);
                Ok(())
            }
            Pattern::Field { base, field } => {
                let mut obj = self
                    .lookup_var(base)
                    .ok_or_else(|| ControlFlow::Error(format!("undefined variable: {base}")))?;
                match &mut obj {
                    Value::Map(m) => {
                        assign_map_field(m, field, val, &self.structs)
                            .map_err(ControlFlow::Error)?;
                    }
                    other => {
                        return Err(ControlFlow::Error(format!(
                            "cannot field-assign on {}",
                            other.type_name()
                        )))
                    }
                }
                self.set_var(base.clone(), obj);
                Ok(())
            }
            _ => Err(ControlFlow::Error(format!(
                "unsupported assignment pattern: {pat:?}"
            ))),
        }
    }

    fn match_pattern(
        &mut self,
        pat: &Pattern,
        val: &Value,
        bindings: &mut Vec<(String, Value)>,
    ) -> Result<bool, ControlFlow> {
        match pat {
            Pattern::Wildcard => Ok(true),
            Pattern::Ident(name) => {
                // If ident matches an existing nullary enum variant, compare equality!
                if let Some(existing) = self.lookup_var(name) {
                    if is_enum_variant(&existing) {
                        return Ok(values_equal(&existing, val));
                    }
                }
                if name != "_" {
                    bindings.push((name.clone(), val.clone()));
                }
                Ok(true)
            }
            Pattern::Literal(lit_expr) => {
                let lit = self.eval_expr_cf(lit_expr)?;
                Ok(values_equal_with_literal(&lit, val).unwrap_or(false))
            }
            Pattern::Tuple(pats) => {
                let Value::Tuple(xs) = val else {
                    return Ok(false);
                };
                if xs.len() != pats.len() {
                    return Ok(false);
                }
                for (p, x) in pats.iter().zip(xs.iter()) {
                    if !self.match_pattern(p, x, bindings)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Pattern::Field { base, field } => {
                if let Some(Value::Map(enum_map)) = self.lookup_var(base) {
                    if let Some(variant) = enum_map.get(field) {
                        return Ok(values_equal(variant, val));
                    }
                }
                Ok(false)
            }
            Pattern::Constructor { name, args } => {
                let Value::Map(m) = val else {
                    return Ok(false);
                };
                let is_var = matches!(m.get("__type"), Some(Value::Str(t)) if t == "Variant");
                if !is_var {
                    return Ok(false);
                }
                let vname = m.get("__name").and_then(|v| v.as_str().ok()).unwrap_or("");
                let full_match = vname == name || name.ends_with(&format!(".{vname}"));
                if !full_match {
                    return Ok(false);
                }
                let Some(Value::List(vargs)) = m.get("args") else {
                    return Ok(args.is_empty());
                };
                if vargs.len() != args.len() {
                    return Ok(false);
                }
                for (p, a) in args.iter().zip(vargs.iter()) {
                    if !self.match_pattern(p, a, bindings)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Pattern::Index { .. } => Ok(false),
        }
    }

    #[inline(never)]
    pub fn eval_expr_cf(&mut self, expr: &Spanned<Expr>) -> Result<Value, ControlFlow> {
        self.tick()?;
        match &expr.node {
            Expr::Int(n) => Ok(Value::Int(*n)),
            Expr::BigInt(raw) => self.eval_expr_bigint(raw),
            Expr::Float(x) => Ok(Value::Float(*x)),
            Expr::Bool(b) => Ok(Value::Bool(*b)),
            Expr::Str(s) => Ok(Value::Str(s.clone())),
            Expr::Bits { raw, width } => self.eval_expr_bits(raw, *width),
            Expr::HexBytes(bs) => Ok(Value::Bytes(bs.clone())),
            Expr::Ident(name) => self.eval_expr_ident(name),
            Expr::Unary { op, expr } => self.eval_expr_unary(*op, expr),
            Expr::Binary { op, lhs, rhs } => self.eval_binary(*op, lhs, rhs),
            Expr::Call { callee, using, args } => self.eval_call(callee, using, args),
            Expr::Field { base, field } => self.eval_expr_field(base, field),
            Expr::Index { base, index } => self.eval_expr_index(base, index),
            Expr::Slice { base, start, end } => self.eval_expr_slice(base, start.as_deref(), end.as_deref()),
            Expr::Range { start, end, inclusive } => self.eval_expr_range(start, end, *inclusive),
            Expr::Tuple(xs) => self.eval_expr_seq(xs, false),
            Expr::List(xs) => self.eval_expr_seq(xs, true),
            Expr::Set(xs) => self.eval_expr_set(xs),
            Expr::Map(pairs) => self.eval_expr_map(pairs),
            Expr::ListComp { elem, var, iter, filter } => self.eval_expr_comp(elem, var, iter, filter.as_deref(), false),
            Expr::SetComp { elem, var, iter, filter } => self.eval_expr_comp(elem, var, iter, filter.as_deref(), true),
            Expr::Lambda { params, body } => self.eval_expr_lambda(params, body),
            Expr::InlineSample(inner) => self.eval_sample(inner),
            Expr::Card(inner) => self.eval_expr_card(inner),
            Expr::IfExpr { cond, then_expr, else_expr } => self.eval_expr_if(cond, then_expr, else_expr),
            Expr::Prob(event) => self.eval_expr_prob(event),
            Expr::Realizes { proto, func } => self.eval_expr_realizes(proto, func),
            Expr::Indiff { construction, ideal, simulator } => {
                self.eval_expr_indiff(construction, ideal, simulator.as_deref())
            }
        }
    }

    #[inline(never)]
    fn eval_expr_bigint(&self, raw: &str) -> Result<Value, ControlFlow> {
        let b = parse_raw_bigint(raw).map_err(ControlFlow::Error)?;
        Ok(bigint_to_value(b))
    }

    #[inline(never)]
    fn eval_expr_ident(&self, name: &str) -> Result<Value, ControlFlow> {
        self.lookup_var(name)
            .ok_or_else(|| ControlFlow::Error(format!("undefined identifier: {name}")))
    }

    #[cold]
    #[inline(never)]
    fn eval_expr_realizes(
        &mut self,
        _proto: &Spanned<Expr>,
        _func: &Spanned<Expr>,
    ) -> Result<Value, ControlFlow> {
        Err(ControlFlow::Error(
            "`realizes` is proof-only and has no runtime truth value".to_string(),
        ))
    }

    #[cold]
    #[inline(never)]
    fn eval_expr_indiff(
        &mut self,
        _construction: &Spanned<Expr>,
        _ideal: &Spanned<Expr>,
        _simulator: Option<&Spanned<Expr>>,
    ) -> Result<Value, ControlFlow> {
        Err(ControlFlow::Error(
            "`indiff` is proof-only and has no runtime truth value".to_string(),
        ))
    }

    #[inline(never)]
    fn eval_expr_field(&mut self, base: &Spanned<Expr>, field: &str) -> Result<Value, ControlFlow> {
        let bv = self.eval_expr_cf(base)?;
        self.eval_field(bv, field)
    }

    #[inline(never)]
    fn eval_expr_bits(&mut self, raw: &str, width: Option<usize>) -> Result<Value, ControlFlow> {
        let b = parse_raw_bigint(raw).map_err(ControlFlow::Error)?;
        match width {
            Some(8) => Ok(Value::Int(math::mod_norm(&b, &BigInt::from(256)).to_i128().unwrap_or(0))),
            Some(w) if w >= 16 => Ok(Value::Bytes(bigint_to_be_bytes_fixed(&b, (w + 7) / 8))),
            Some(w) => Ok(bigint_to_value(b & ((BigInt::from(1u8) << w) - 1))),
            None => Ok(bigint_to_value(b)),
        }
    }

    #[inline(never)]
    fn eval_expr_unary(&mut self, op: UnaryOp, expr: &Spanned<Expr>) -> Result<Value, ControlFlow> {
        if op == UnaryOp::Inv {
            let v = match self.eval_expr_cf(expr) {
                Ok(v) => v,
                Err(ControlFlow::Error(msg))
                    if matches!(&expr.node, Expr::Ident(_) | Expr::Field { .. })
                        && (msg.starts_with("undefined identifier:")
                            || msg.starts_with("undefined function:")
                            || msg.starts_with("field '")) =>
                {
                    return Err(ControlFlow::Error(format!(
                        "E_INVERSE_NOT_FOUND: unknown inverse target ({msg})"
                    )));
                }
                Err(e) => return Err(e),
            };
            return self.eval_inverse_value(v);
        }
        let v = self.eval_expr_cf(expr)?;
        match op {
            UnaryOp::Neg => eval_unary_neg(v),
            UnaryOp::BitNot => eval_unary_bitnot(v),
            UnaryOp::Not => Ok(Value::Bool(!v.as_bool().map_err(ControlFlow::Error)?)),
            UnaryOp::Inv => unreachable!(),
        }
    }

    pub(crate) fn eval_inverse_value(&mut self, v: Value) -> Result<Value, ControlFlow> {
        if matches!(v, Value::BuiltinFn(_) | Value::Closure { .. }) || is_inverse_value(&v) {
            self.invert_function_value(v, None)
                .map_err(ControlFlow::Error)
        } else {
            eval_unary_inv(&v)
        }
    }

    #[inline(never)]
    fn eval_expr_index(&mut self, base: &Spanned<Expr>, index: &Spanned<Expr>) -> Result<Value, ControlFlow> {
        let bv = self.eval_expr_cf(base)?;
        let iv = self.eval_expr_cf(index)?;
        if stdlib::is_domain(&bv) {
            let len_raw = iv.as_i128().map_err(ControlFlow::Error)?;
            let len = dist::checked_domain_len(len_raw, "ArrayDomain")
                .map_err(ControlFlow::Error)?;
            return Ok(make_array_domain(bv, len));
        }
        self.eval_index(&bv, &iv)
    }

    #[inline(never)]
    fn eval_expr_slice(&mut self, base: &Spanned<Expr>, start: Option<&Spanned<Expr>>, end: Option<&Spanned<Expr>>) -> Result<Value, ControlFlow> {
        let bv = self.eval_expr_cf(base)?;
        let s = match start {
            Some(e) => Some(self.eval_expr_cf(e)?.as_i128().map_err(ControlFlow::Error)?),
            None => None,
        };
        let e = match end {
            Some(e) => Some(self.eval_expr_cf(e)?.as_i128().map_err(ControlFlow::Error)?),
            None => None,
        };
        self.eval_slice(&bv, s, e)
    }

    #[inline(never)]
    fn eval_expr_range(&mut self, start: &Spanned<Expr>, end: &Spanned<Expr>, inclusive: bool) -> Result<Value, ControlFlow> {
        let s = self.eval_expr_cf(start)?.as_i128().map_err(ControlFlow::Error)?;
        let e = self.eval_expr_cf(end)?.as_i128().map_err(ControlFlow::Error)?;
        Ok(dist::make_range_value(s, e, inclusive))
    }

    #[inline(never)]
    fn eval_expr_seq(&mut self, xs: &[Spanned<Expr>], is_list: bool) -> Result<Value, ControlFlow> {
        let mut out = Vec::with_capacity(xs.len());
        for x in xs {
            out.push(self.eval_expr_cf(x)?);
        }
        Ok(if is_list { Value::List(out) } else { Value::Tuple(out) })
    }

    #[inline(never)]
    fn eval_expr_set(&mut self, xs: &[Spanned<Expr>]) -> Result<Value, ControlFlow> {
        let mut out = Vec::with_capacity(xs.len());
        for x in xs {
            out.push(self.eval_expr_cf(x)?);
        }
        Ok(Value::Set(set_dedup(out)))
    }

    #[inline(never)]
    fn eval_expr_map(&mut self, pairs: &[(Spanned<Expr>, Spanned<Expr>)]) -> Result<Value, ControlFlow> {
        let mut m = BTreeMap::new();
        for (k, v) in pairs {
            let kv = match &k.node {
                Expr::Ident(s) => {
                    // Bare identifier keys are record-style literal names unless a
                    // variable of that name is in scope, in which case its value is the key.
                    if let Some(bound) = self.lookup_var(s) {
                        match bound {
                            Value::Str(st) => st,
                            other => other.to_display_string(),
                        }
                    } else {
                        s.clone()
                    }
                }
                _ => match self.eval_expr_cf(k)? {
                    Value::Str(s) => s,
                    other => other.to_display_string(),
                },
            };
            let vv = self.eval_expr_cf(v)?;
            m.insert(kv, vv);
        }
        Ok(Value::Map(m))
    }

    #[inline(never)]
    fn eval_expr_comp(&mut self, elem: &Spanned<Expr>, var: &Pattern, iter: &Spanned<Expr>, filter: Option<&Spanned<Expr>>, is_set: bool) -> Result<Value, ControlFlow> {
        let mut it = self.eval_iterable_lazy(iter)?;
        if filter.is_none() {
            if let Some(len) = it.range_count() {
                if len > dist::MAX_RANGE_MATERIALIZE as u128 {
                    return Err(ControlFlow::Error(format!(
                        "range length {len} exceeds materialization limit ({})",
                        dist::MAX_RANGE_MATERIALIZE
                    )));
                }
            }
        }
        let mut out = Vec::new();
        while let Some(item) = it.next_value() {
            self.tick()?;
            self.push_scope();
            self.bind_pattern_local(var, item)?;
            let keep = match filter {
                Some(f) => self.eval_expr_cf(f)?.as_bool().map_err(ControlFlow::Error)?,
                None => true,
            };
            if keep {
                if out.len() >= dist::MAX_RANGE_MATERIALIZE {
                    self.pop_scope();
                    return Err(ControlFlow::Error(format!(
                        "range/list materialization exceeded limit ({})",
                        dist::MAX_RANGE_MATERIALIZE
                    )));
                }
                let val = self.eval_expr_cf(elem)?;
                out.push(val);
            }
            self.pop_scope();
        }
        Ok(if is_set { Value::Set(set_dedup(out)) } else { Value::List(out) })
    }

    #[inline(never)]
    fn eval_expr_lambda(&mut self, params: &[Param], body: &LambdaBody) -> Result<Value, ControlFlow> {
        let base = self.frame_bases.last().copied().unwrap_or(0);
        let mut free_vars = BTreeSet::new();
        collect_lambda_free_vars(body, params, &mut free_vars);
        let mut captured = BTreeMap::new();
        for scope in &self.scopes[base..] {
            for (k, v) in scope {
                if !free_vars.contains(k) {
                    continue;
                }
                if base == 0 && is_static_global_binding(v) {
                    continue;
                }
                captured.insert(k.clone(), v.clone());
            }
        }
        Ok(Value::Closure {
            params: params.to_vec(),
            body: body.clone(),
            captured,
        })
    }

    #[inline(never)]
    fn eval_expr_card(&mut self, inner: &Spanned<Expr>) -> Result<Value, ControlFlow> {
        let v = self.eval_expr_cf(inner)?;
        let n = math::value_len(&v).map_err(ControlFlow::Error)?;
        Ok(Value::Int(n as i128))
    }

    #[inline(never)]
    fn eval_expr_if(&mut self, cond: &Spanned<Expr>, then_expr: &Spanned<Expr>, else_expr: &Spanned<Expr>) -> Result<Value, ControlFlow> {
        if self.eval_expr_cf(cond)?.as_bool().map_err(ControlFlow::Error)? {
            self.eval_expr_cf(then_expr)
        } else {
            self.eval_expr_cf(else_expr)
        }
    }

    #[inline(never)]
    fn eval_expr_prob(&mut self, event: &Spanned<Expr>) -> Result<Value, ControlFlow> {
        // Deterministic literal events stay exact Float values for backwards compatibility.
        if let Expr::Bool(b) = &event.node {
            return Ok(Value::Float(if *b { 1.0 } else { 0.0 }));
        }
        // `Pr[bernoulli(p)]` is an exact Bernoulli(p) event; never report 0 because
        // p < 1/trials.
        if let Expr::Call { callee, using, args } = &event.node
            && using.is_empty()
            && matches!(&callee.node, Expr::Ident(name) if name == "bernoulli")
            && let Some(arg) = args.first()
        {
            let pv = self.eval_expr_cf(&arg.value)?;
            let p = value_to_f64(&pv).map_err(ControlFlow::Error)?;
            if !p.is_finite() || !(0.0..=1.0).contains(&p) {
                return Err(ControlFlow::Error(format!(
                    "bernoulli(p) requires 0 <= p <= 1, got {p}"
                )));
            }
            return Ok(dist::make_statistical_value(
                "probability",
                p,
                p,
                p,
                1.0,
                0,
                true,
                true,
                "exact Bernoulli parameter",
                "exact probability from the declared Bernoulli distribution (no Monte Carlo sampling needed)",
            ));
        }
        let trials = self.opts.default_property_trials.unwrap_or(1_000);
        if trials == 0 {
            return Err(ControlFlow::Error(
                "Pr[...] trial count must be > 0 (set exec.property_trials or default 1000)"
                    .to_string(),
            ));
        }
        let mut hits = 0usize;
        for _ in 0..trials {
            self.push_scope();
            let evaluated = self.eval_expr_cf(event);
            self.pop_scope();
            let ok = match evaluated? {
                Value::Bool(b) => b,
                other => {
                    return Err(ControlFlow::Error(format!(
                        "Pr[...] event must evaluate to Bool, got {} ({})",
                        other.to_display_string(),
                        other.type_name()
                    )));
                }
            };
            if ok {
                hits += 1;
            }
        }
        let confidence = 0.95;
        let estimate = hits as f64 / trials as f64;
        let (lower, upper) = dist::wilson_interval(hits, trials, confidence);
        let sufficient = hits > 0;
        let message = if hits == 0 {
            format!(
                "insufficient samples: 0/{trials} hits; {:.0}% Wilson CI [{lower:.6}, {upper:.6}] only upper-bounds the event (increase trials or use an exact small-domain event)",
                confidence * 100.0
            )
        } else {
            format!(
                "Wilson {:.0}% CI [{lower:.6}, {upper:.6}] from {hits}/{trials} hits",
                confidence * 100.0
            )
        };
        Ok(dist::make_statistical_value(
            "probability",
            estimate,
            lower,
            upper,
            confidence,
            trials,
            sufficient,
            false,
            "Wilson score interval",
            &message,
        ))
    }

    fn bind_pattern_local(&mut self, pat: &Pattern, val: Value) -> Result<(), ControlFlow> {
        match pat {
            Pattern::Ident(name) => {
                if name != "_" {
                    self.define_local(name.clone(), val);
                }
                Ok(())
            }
            Pattern::Wildcard => Ok(()),
            Pattern::Tuple(pats) => {
                let items = match val {
                    Value::Tuple(xs) | Value::List(xs) => xs,
                    other => {
                        return Err(ControlFlow::Error(format!(
                            "cannot destructure {} into tuple pattern",
                            other.type_name()
                        )))
                    }
                };
                for (p, it) in pats.iter().zip(items.into_iter()) {
                    self.bind_pattern_local(p, it)?;
                }
                Ok(())
            }
            _ => self.bind_pattern_assign(pat, val),
        }
    }

    #[inline(never)]
    fn eval_binary(
        &mut self,
        op: BinOp,
        lhs: &Spanned<Expr>,
        rhs: &Spanned<Expr>,
    ) -> Result<Value, ControlFlow> {
        match op {
            BinOp::Indist
            | BinOp::IndistComp
            | BinOp::IndistStat
            | BinOp::IndistPerf
            | BinOp::IsNotion => {
                return Err(ControlFlow::Error(
                    "indistinguishability operators (`~=`) are proof-only and have no runtime truth value"
                        .to_string(),
                ));
            }
            BinOp::Tensor | BinOp::After => {
                return Err(ControlFlow::Error(
                    "`tensor` / `after` are proof-only operators and have no runtime value"
                        .to_string(),
                ));
            }
            _ => {}
        }
        if matches!(op, BinOp::And) {
            let l = self.eval_expr_cf(lhs)?.as_bool().map_err(ControlFlow::Error)?;
            if !l {
                return Ok(Value::Bool(false));
            }
            return Ok(Value::Bool(
                self.eval_expr_cf(rhs)?.as_bool().map_err(ControlFlow::Error)?,
            ));
        }
        if matches!(op, BinOp::Or) {
            let l = self.eval_expr_cf(lhs)?.as_bool().map_err(ControlFlow::Error)?;
            if l {
                return Ok(Value::Bool(true));
            }
            return Ok(Value::Bool(
                self.eval_expr_cf(rhs)?.as_bool().map_err(ControlFlow::Error)?,
            ));
        }
        let lv = self.eval_expr_cf(lhs)?;
        let rv = self.eval_expr_cf(rhs)?;
        match op {
            BinOp::Eq | BinOp::Ne
                if dist::statistical_interval(&lv).is_some()
                    || dist::statistical_interval(&rv).is_some() =>
            {
                eval_bin_cmp(op, &lv, &rv)
            }
            BinOp::Eq | BinOp::Ne => eval_eq_expr(op, &lv, &rv, &lhs.node, &rhs.node),
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                eval_order_expr(op, &lv, &rv, &lhs.node, &rhs.node)
            }
            BinOp::Add => eval_bin_add(&lv, &rv),
            BinOp::Sub => eval_bin_sub(&lv, &rv),
            BinOp::Mul => eval_bin_mul(&lv, &rv),
            BinOp::Div => eval_bin_div(&lv, &rv),
            BinOp::Mod => eval_bin_mod(&lv, &rv),
            BinOp::Pow => {
                if matches!(&lv, Value::BuiltinFn(_) | Value::Closure { .. })
                    || is_inverse_value(&lv)
                {
                    let is_neg_one = match &rv {
                        Value::Int(-1) => true,
                        Value::BigInt(b) => *b == BigInt::from(-1),
                        _ => false,
                    };
                    if is_neg_one {
                        self.invert_function_value(lv, None)
                            .map_err(ControlFlow::Error)
                    } else {
                        eval_bin_pow(&lv, &rv)
                    }
                } else {
                    eval_bin_pow(&lv, &rv)
                }
            }
            BinOp::ClMul => eval_bin_clmul(&lv, &rv),
            BinOp::Xor => eval_bin_xor(&lv, &rv),
            BinOp::BitAnd => eval_bin_bitand(&lv, &rv),
            BinOp::BitOr => eval_bin_bitor(&lv, &rv),
            BinOp::Shl => eval_bin_shl(lv, rv),
            BinOp::Shr => eval_bin_shr(lv, rv),
            BinOp::RotL => eval_bin_rotl(lv, rv),
            BinOp::RotR => eval_bin_rotr(lv, rv),
            BinOp::Concat => eval_bin_concat(&lv, &rv),
            BinOp::Inter => eval_bin_inter(&lv, &rv),
            BinOp::Union => eval_bin_union(&lv, &rv),
            BinOp::In => eval_bin_in(&lv, &rv),
            BinOp::Implies => Ok(Value::Bool(!lv.as_bool().map_err(ControlFlow::Error)? || rv.as_bool().map_err(ControlFlow::Error)?)),
            BinOp::Iff => Ok(Value::Bool(lv.as_bool().map_err(ControlFlow::Error)? == rv.as_bool().map_err(ControlFlow::Error)?)),
            BinOp::Indist
            | BinOp::IndistComp
            | BinOp::IndistStat
            | BinOp::IndistPerf
            | BinOp::IsNotion => Err(ControlFlow::Error(
                "indistinguishability operators (`~=`) are proof-only and have no runtime truth value"
                    .to_string(),
            )),
            BinOp::Tensor | BinOp::After => Err(ControlFlow::Error(
                "`tensor` / `after` are proof-only operators and have no runtime value".to_string(),
            )),
            BinOp::And | BinOp::Or => unreachable!(),
        }
    }

    fn eval_index(&mut self, base: &Value, index: &Value) -> Result<Value, ControlFlow> {
        // EVL-03: Handle Value::Map BEFORE attempting integer conversion on `index`.
        if let Value::Map(m) = base {
            let k = match index {
                Value::Str(s) => s.clone(),
                other => other.to_display_string(),
            };
            return m
                .get(&k)
                .cloned()
                .ok_or_else(|| ControlFlow::Error(format!("map key '{k}' not found")));
        }
        let idx = index.as_i128().map_err(ControlFlow::Error)?;
        match base {
            Value::List(xs) | Value::Tuple(xs) => {
                let i = if idx < 0 {
                    (xs.len() as i128 + idx) as usize
                } else {
                    idx as usize
                };
                xs.get(i).cloned().ok_or_else(|| {
                    ControlFlow::Error(format!("index {idx} out of bounds (len {})", xs.len()))
                })
            }
            Value::Bytes(bs) => {
                let i = if idx < 0 {
                    (bs.len() as i128 + idx) as usize
                } else {
                    idx as usize
                };
                bs.get(i).map(|b| Value::Byte(*b)).ok_or_else(|| {
                    ControlFlow::Error(format!("byte index {idx} out of bounds (len {})", bs.len()))
                })
            }
            Value::Matrix {
                rows, cols, data, ..
            } => {
                let i = if idx < 0 {
                    (*rows as i128 + idx) as usize
                } else {
                    idx as usize
                };
                if i >= *rows {
                    return Err(ControlFlow::Error(format!(
                        "matrix row index {idx} out of bounds (rows {})",
                        *rows
                    )));
                }
                Ok(Value::List(data[i * *cols..(i + 1) * *cols].to_vec()))
            }
            Value::Str(s) => {
                let chars: Vec<char> = s.chars().collect();
                let i = if idx < 0 {
                    (chars.len() as i128 + idx) as usize
                } else {
                    idx as usize
                };
                chars
                    .get(i)
                    .map(|c| Value::Str(c.to_string()))
                    .ok_or_else(|| ControlFlow::Error(format!("string index {idx} out of bounds")))
            }
            Value::Map(m) => {
                let k = match index {
                    Value::Str(s) => s.clone(),
                    other => other.to_display_string(),
                };
                m.get(&k)
                    .cloned()
                    .ok_or_else(|| ControlFlow::Error(format!("map key '{k}' not found")))
            }
            Value::Int(n) => {
                // Bit indexing on small int (e.g. `path.indices[i]` where indices is 8-bit)
                let bit = (n >> (idx.max(0) as u32)) & 1;
                Ok(Value::Int(bit))
            }
            other => Err(ControlFlow::Error(format!(
                "cannot index into {}",
                other.type_name()
            ))),
        }
    }

    pub(crate) fn eval_slice(
        &mut self,
        base: &Value,
        start: Option<i128>,
        end: Option<i128>,
    ) -> Result<Value, ControlFlow> {
        match base {
            Value::List(xs) => {
                let len = xs.len() as i128;
                let s = start.unwrap_or(0).clamp(0, len) as usize;
                let e = end.unwrap_or(len).clamp(0, len) as usize;
                Ok(Value::List(if s <= e {
                    xs[s..e].to_vec()
                } else {
                    Vec::new()
                }))
            }
            Value::Bytes(bs) => {
                // EVL-10: `a[lo..hi]` is always byte/element slicing (no bit/byte heuristic).
                // Use explicit `a[i : w]` bit-range syntax for bit slices.
                let len = bs.len() as i128;
                let s = start.unwrap_or(0).clamp(0, len) as usize;
                let e = end.unwrap_or(len).clamp(0, len) as usize;
                Ok(Value::Bytes(if s <= e {
                    bs[s..e].to_vec()
                } else {
                    Vec::new()
                }))
            }
            Value::Str(str_val) => {
                let chars: Vec<char> = str_val.chars().collect();
                let len = chars.len() as i128;
                let s = start.unwrap_or(0).clamp(0, len) as usize;
                let e = end.unwrap_or(len).clamp(0, len) as usize;
                Ok(Value::Str(if s <= e {
                    chars[s..e].iter().collect()
                } else {
                    String::new()
                }))
            }
            other => Err(ControlFlow::Error(format!(
                "cannot slice {}",
                other.type_name()
            ))),
        }
    }

    pub(crate) fn eval_field(&mut self, base: Value, field: &str) -> Result<Value, ControlFlow> {
        // Matrix transpose shortcut `.T`
        if field == "T" {
            if matches!(base, Value::List(_) | Value::Matrix { .. }) {
                return math::transpose_value(&base).map_err(ControlFlow::Error);
            }
        }
        match base {
            Value::Matrix { rows, cols, .. } => match field {
                "len" | "rows" => Ok(Value::Int(rows as i128)),
                "cols" => Ok(Value::Int(cols as i128)),
                other => Err(ControlFlow::Error(format!(
                    "unknown Matrix field '{other}'"
                ))),
            },
            Value::Lattice(lat) => stdlib::lattice::get_field(&lat, field).map_err(ControlFlow::Error),
            Value::Map(m) => {
                if let Some(v) = m.get(field) {
                    return Ok(v.clone());
                }
                if field == "len" {
                    return Ok(Value::Int(
                        m.keys().filter(|k| !k.starts_with("__")).count() as i128,
                    ));
                }
                if field == "to_hex" && crypto::is_ec_point(&Value::Map(m.clone())) {
                    return Ok(Value::Str(
                        crypto::ec_point_to_hex(&Value::Map(m)).map_err(ControlFlow::Error)?,
                    ));
                }
                // Check methods on Map/ECPoint/Namespace
                Err(ControlFlow::Error(format!("field '{field}' not found on map")))
            }
            Value::PartyViewVal(pv) => match field {
                "party" => Ok(Value::Str(pv.party)),
                "inputs" => Ok(Value::Map(
                    pv.inputs
                        .into_iter()
                        .map(|(k, v)| (k, Value::Str(v)))
                        .collect(),
                )),
                "outputs" => Ok(Value::List(pv.outputs.into_iter().map(Value::Str).collect())),
                "sent" => Ok(Value::List(
                    pv.sent
                        .into_iter()
                        .map(|(r, t, m)| {
                            Value::Tuple(vec![Value::Int(r as i128), Value::Str(t), Value::Str(m)])
                        })
                        .collect(),
                )),
                "received" => Ok(Value::List(
                    pv.received
                        .into_iter()
                        .map(|(r, f, m)| {
                            Value::Tuple(vec![Value::Int(r as i128), Value::Str(f), Value::Str(m)])
                        })
                        .collect(),
                )),
                "coins" => Ok(Value::List(
                    pv.coins
                        .into_iter()
                        .map(|(k, v)| Value::Tuple(vec![Value::Str(k), Value::Str(v)]))
                        .collect(),
                )),
                "ro_queries" => Ok(Value::List(
                    pv.ro_queries
                        .into_iter()
                        .map(|(o, i, out)| {
                            Value::Tuple(vec![Value::Str(o), Value::Str(i), Value::Str(out)])
                        })
                        .collect(),
                )),
                "aborted" => Ok(match pv.aborted {
                    Some(s) => Value::Str(s),
                    None => Value::Unit,
                }),
                other => Err(ControlFlow::Error(format!("unknown PartyView field '{other}'"))),
            },
            Value::Bytes(ref bs) => match field {
                "len" => Ok(Value::Int(bs.len() as i128)),
                "to_hex" => Ok(Value::Str(text_bytes::hex_encode(bs))),
                other => Err(ControlFlow::Error(format!("unknown Bytes field '{other}'"))),
            },
            Value::Tuple(xs) => {
                if field == "len" {
                    return Ok(Value::Int(xs.len() as i128));
                }
                if let Ok(idx) = field.parse::<usize>() {
                    return xs.get(idx).cloned().ok_or_else(|| {
                        ControlFlow::Error(format!(
                            "tuple index '.{idx}' out of bounds (len {})",
                            xs.len()
                        ))
                    });
                }
                Err(ControlFlow::Error(format!(
                    "field access '.{field}' unsupported on Tuple"
                )))
            }
            Value::List(ref xs) => match field {
                "len" => Ok(Value::Int(xs.len() as i128)),
                other => Err(ControlFlow::Error(format!("unknown List field '{other}'"))),
            },
            Value::Str(ref s) => match field {
                "len" => Ok(Value::Int(s.chars().count() as i128)),
                "to_hex" => Ok(Value::Str(text_bytes::hex_encode(s.as_bytes()))),
                other => Err(ControlFlow::Error(format!("unknown Str field '{other}'"))),
            },
            other => Err(ControlFlow::Error(format!(
                "field access '.{field}' unsupported on {}",
                other.type_name()
            ))),
        }
    }

    #[inline(never)]
    fn eval_call_field_shortcut(
        &mut self,
        base: &Spanned<Expr>,
        field: &str,
        args: &[CallArg],
    ) -> Result<Value, ControlFlow> {
        if args.is_empty() {
            let bv = self.eval_expr_cf(base)?;
            return self.eval_field(bv, field);
        }
        let bv = self.eval_expr_cf(base)?;
        let arg0 = self.eval_expr_cf(&args[0].value)?;
        if matches!(bv, Value::List(_) | Value::Bytes(_) | Value::Matrix { .. }) {
            return stdlib::call_builtin(field, &[bv, arg0], &[], self).map_err(ControlFlow::Error);
        }
        let method = self.eval_field(bv, field)?;
        self.invoke_value(&method, vec![arg0], Vec::new(), Vec::new())
            .map_err(ControlFlow::Error)
    }

    fn extract_threshold_literal(expr: &Spanned<Expr>) -> Option<(i128, i128)> {
        if let Expr::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        } = &expr.node
        {
            // Left-associative parse of `t-of-n`: `(t - of) - n`.
            if let (
                Expr::Binary {
                    op: BinOp::Sub,
                    lhs: inner_l,
                    rhs: inner_r,
                },
                Expr::Int(n),
            ) = (&lhs.node, &rhs.node)
            {
                if let (Expr::Int(t), Expr::Ident(id)) = (&inner_l.node, &inner_r.node) {
                    if id == "of" {
                        return Some((*t, *n));
                    }
                }
            }
            // Defensive alternative for right-associative `t - (of - n)`.
            if let (
                Expr::Int(t),
                Expr::Binary {
                    op: BinOp::Sub,
                    lhs: inner_l,
                    rhs: inner_r,
                },
            ) = (&lhs.node, &rhs.node)
            {
                if let (Expr::Ident(id), Expr::Int(n)) = (&inner_l.node, &inner_r.node) {
                    if id == "of" {
                        return Some((*t, *n));
                    }
                }
            }
        }
        None
    }

    fn eval_threshold_exp_args(&mut self, args: &[CallArg]) -> Result<Vec<Value>, ControlFlow> {
        let mut out = Vec::with_capacity(args.len().max(1));
        if let Some(a0) = args.first() {
            out.push(self.eval_expr_cf(&a0.value)?);
        } else {
            out.push(crypto::ristretto255_namespace());
        }
        if args.len() >= 2 {
            if let Some((t, n)) = Self::extract_threshold_literal(&args[1].value) {
                out.push(Value::Str(format!("{t}-of-{n}")));
            } else {
                out.push(self.eval_expr_cf(&args[1].value)?);
            }
            for arg in &args[2..] {
                out.push(self.eval_expr_cf(&arg.value)?);
            }
        }
        Ok(out)
    }

    #[cold]
    #[inline(never)]
    fn try_eval_call_threshold_exp(
        &mut self,
        callee: &Spanned<Expr>,
        args: &[CallArg],
    ) -> Result<Option<Value>, ControlFlow> {
        let cv = self.eval_expr_cf(callee)?;
        if matches!(&cv, Value::BuiltinFn(n) if n == "ElGamal.ThresholdExp") {
            let vals = self.eval_threshold_exp_args(args)?;
            let out = crypto::call("ElGamal.ThresholdExp", &vals, &[], self)
                .unwrap()
                .map_err(ControlFlow::Error)?;
            return Ok(Some(out));
        }
        Ok(None)
    }

    #[cold]
    #[inline(never)]
    fn eval_call_threshold_exp(&mut self, args: &[CallArg]) -> Result<Value, ControlFlow> {
        let vals = self.eval_threshold_exp_args(args)?;
        crypto::call("ElGamal.ThresholdExp", &vals, &[], self)
            .unwrap()
            .map_err(ControlFlow::Error)
    }

    #[inline(never)]
    fn eval_call_prepare(
        &mut self,
        callee: &Spanned<Expr>,
        using: &[(String, Spanned<Expr>)],
        args: &[CallArg],
    ) -> Result<(Box<Value>, Vec<Value>, Vec<(String, Value)>, Vec<(String, Value)>), ControlFlow> {
        let callee_val = Box::new(self.eval_expr_cf(callee)?);
        let mut using_vals = Vec::with_capacity(using.len());
        for (k, vexpr) in using {
            using_vals.push((k.clone(), self.eval_expr_cf(vexpr)?));
        }
        let mut pos_args = Vec::with_capacity(args.len());
        let mut named_args = Vec::new();
        for a in args {
            let v = self.eval_expr_cf(&a.value)?;
            if let Some(n) = &a.name {
                named_args.push((n.clone(), v));
            } else {
                pos_args.push(v);
            }
        }
        Ok((callee_val, pos_args, named_args, using_vals))
    }

    #[inline(never)]
    fn eval_call(
        &mut self,
        callee: &Spanned<Expr>,
        using: &[(String, Spanned<Expr>)],
        args: &[CallArg],
    ) -> Result<Value, ControlFlow> {
        // Intercept method calls like `.len()`, `.to_hex()`, `.map(f)`, `.map2d(f)`, `.map_deep(f)`
        if let Expr::Field { base, field } = &callee.node {
            if using.is_empty()
                && ((args.is_empty() && matches!(field.as_str(), "len" | "to_hex"))
                    || (args.len() == 1
                        && args[0].name.is_none()
                        && matches!(field.as_str(), "map" | "map2d" | "map_deep")))
            {
                return self.eval_call_field_shortcut(base, field, args);
            }
            // Special handling for `ElGamal.ThresholdExp(G, 2-of-2)` where `2-of-2` is declarative threshold syntax
            if field == "ThresholdExp" {
                if let Some(v) = self.try_eval_call_threshold_exp(callee, args)? {
                    return Ok(v);
                }
            }
        }

        let (callee_val, pos_args, named_args, using_vals) =
            self.eval_call_prepare(callee, using, args)?;

        if matches!(callee_val.as_ref(), Value::BuiltinFn(n) if n == "ElGamal.ThresholdExp") {
            return self.eval_call_threshold_exp(args);
        }

        // Fast path for direct user function calls: avoids an extra `invoke_value` stack frame.
        if using_vals.is_empty() {
            if let Value::BuiltinFn(ref name) = *callee_val {
                if let Some(fname) = name.strip_prefix("fn:") {
                    return self
                        .exec_user_fn(fname, &pos_args, &named_args)
                        .map_err(ControlFlow::Error);
                }
            }
        }

        self.invoke_value(&callee_val, pos_args, named_args, using_vals)
            .map_err(ControlFlow::Error)
    }

    #[cold]
    #[inline(never)]
    fn invoke_closure(
        &mut self,
        params: &[Param],
        body: &LambdaBody,
        captured: &BTreeMap<String, Value>,
        pos_args: &[Value],
        named_args: &[(String, Value)],
    ) -> Result<Value, String> {
        if self.call_depth >= MAX_TREE_CALL_DEPTH {
            return Err(format!(
                "maximum recursion depth exceeded ({MAX_TREE_CALL_DEPTH})"
            ));
        }
        self.call_depth += 1;
        self.push_frame();
        for (k, v) in captured {
            self.define_local(k.clone(), v.clone());
        }
        if let Err(e) = self.bind_params(params, pos_args, named_args) {
            self.pop_frame();
            self.call_depth -= 1;
            return Err(e);
        }
        let res = match body {
            LambdaBody::Expr(e) => self.eval_expr_cf(e),
            LambdaBody::Block(stmts) => self.eval_block_cf(stmts),
        };
        self.pop_frame();
        self.call_depth -= 1;
        match res {
            Ok(v) | Err(ControlFlow::Return(v)) => Ok(v),
            Err(other) => Err(other.into_error_string()),
        }
    }

    #[cold]
    #[inline(never)]
    fn invoke_protocol_ref(
        &mut self,
        pname: &str,
        pos_args: Vec<Value>,
        named_args: Vec<(String, Value)>,
        using_vals: Vec<(String, Value)>,
    ) -> Result<Value, String> {
        let mut bound_params = BTreeMap::new();
        for (k, v) in &named_args {
            if !k.contains('.') {
                bound_params.insert(k.clone(), v.clone());
            }
        }
        let has_party_inputs = named_args.iter().any(|(k, _)| k.contains('.'));
        let mut bound_using = BTreeMap::new();
        for (k, v) in using_vals {
            bound_using.insert(k, v);
        }
        // If called only with `using` or protocol-level config params (no party inputs), return curried BoundProtocol
        if !has_party_inputs && (!bound_using.is_empty() || !bound_params.is_empty()) {
            return Ok(make_bound_protocol(pname, bound_params, bound_using));
        }
        let using_vec: Vec<(String, Value)> = bound_using.into_iter().collect();
        self.exec_protocol(pname, &bound_params, pos_args, named_args, using_vec)
            .map_err(|e| e.into_error_string())
    }

    #[cold]
    #[inline(never)]
    fn invoke_map_value(
        &mut self,
        m: &BTreeMap<String, Value>,
        pos_args: Vec<Value>,
        named_args: Vec<(String, Value)>,
        using_vals: Vec<(String, Value)>,
    ) -> Result<Value, String> {
        // CallableNamespace (e.g., Alpha26("HELLO"), Hex("DEADBEEF"), Utf8("abc"), Byte(x))
        if let Some(Value::Str(target)) = m.get("__call") {
            return stdlib::call_builtin(target, &pos_args, &named_args, self);
        }
        // Bound method on Value::Lattice (e.g., L.lll(delta = 0.99), L.cvp(t))
        if matches!(m.get("__type"), Some(Value::Str(t)) if t == "LatticeMethod") {
            let method = m
                .get("__method")
                .and_then(|v| v.as_str().ok())
                .ok_or("invalid LatticeMethod: missing __method")?;
            let Some(Value::Lattice(lat)) = m.get("__self") else {
                return Err("invalid LatticeMethod: missing __self Lattice".to_string());
            };
            return stdlib::lattice::call_method(lat, method, &pos_args, &named_args, self);
        }
        // First-class GF(2^n) field constructor: F(x)
        if matches!(m.get("__type"), Some(Value::Str(t)) if t == "GFField") {
            let arg = pos_args
                .first()
                .ok_or("GF field constructor expects 1 argument")?;
            let deg = m.get("deg").ok_or("GFField missing deg")?.as_i128()? as u8;
            let poly = m.get("poly").ok_or("GFField missing poly")?.as_i128()? as u64;
            return math::coerce_to_gf(arg, deg, poly);
        }
        // First-class Z(n) modular ring constructor: Zn(x)
        if matches!(m.get("__type"), Some(Value::Str(t)) if t == "ModRing") {
            let arg = pos_args
                .first()
                .ok_or("Z(n) ring constructor expects 1 argument")?;
            let modulus = value_to_bigint(m.get("modulus").ok_or("ModRing missing modulus")?)?;
            return math::coerce_to_mod_int(arg, &modulus);
        }
        // BoundProtocol (curried protocol call: `SimpleOT(G = ...)(using H = ...)(S.m0 = ...)`)
        if matches!(m.get("__type"), Some(Value::Str(t)) if t == "BoundProtocol") {
            let pname = m
                .get("__name")
                .and_then(|v| v.as_str().ok())
                .ok_or("invalid BoundProtocol")?
                .to_string();
            let mut bound_params = match m.get("params") {
                Some(Value::Map(pm)) => pm.clone(),
                _ => BTreeMap::new(),
            };
            let mut bound_using = match m.get("using") {
                Some(Value::Map(um)) => um.clone(),
                _ => BTreeMap::new(),
            };
            for (k, v) in using_vals {
                bound_using.insert(k, v);
            }
            let has_party_inputs = named_args.iter().any(|(k, _)| k.contains('.'));
            if !has_party_inputs {
                for (k, v) in &named_args {
                    bound_params.insert(k.clone(), v.clone());
                }
                if !bound_using.is_empty() && pos_args.is_empty() {
                    // Still waiting for party inputs call if protocol takes inputs
                    return Ok(make_bound_protocol(&pname, bound_params, bound_using));
                }
                if pos_args.is_empty() && !named_args.is_empty() {
                    return Ok(make_bound_protocol(&pname, bound_params, bound_using));
                }
            }
            let using_vec: Vec<(String, Value)> = bound_using.into_iter().collect();
            return self
                .exec_protocol(&pname, &bound_params, pos_args, named_args, using_vec)
                .map_err(|e| e.into_error_string());
        }
        // PRO-13: Executable Functionality declarations and instances
        if matches!(m.get("__type"), Some(Value::Str(t)) if t == "Functionality") {
            let fkey = m
                .get("__key")
                .or_else(|| m.get("__name"))
                .and_then(|v| v.as_str().ok())
                .ok_or("invalid Functionality: missing __key")?
                .to_string();
            let has_party_inputs = named_args.iter().any(|(k, _)| k.contains('.'));
            if has_party_inputs {
                return self.exec_functionality_call(&fkey, pos_args, named_args);
            }
            return self.init_functionality_instance(&fkey, &pos_args, &named_args);
        }
        if matches!(m.get("__type"), Some(Value::Str(t)) if t == "FunctionalityInstance") {
            let id = m
                .get("__id")
                .ok_or("invalid FunctionalityInstance: missing __id")?
                .as_i128()? as u64;
            let has_party_inputs = named_args.iter().any(|(k, _)| k.contains('.'));
            if has_party_inputs {
                return self.exec_functionality_instance_named_inputs(id, named_args);
            }
            if pos_args.len() == 2 {
                return self.exec_functionality_input(id, &pos_args, &named_args);
            }
            return Err(
                "functionality instance call expects `(Party.Input = val, ...)` or `(party, msg)`"
                    .to_string(),
            );
        }
        // DCL-09 / Slice 4: Functor scheme instantiation vs deferred value-parameterized schemes.
        if let Some(Value::Str(t)) = m.get(NAMESPACE_TYPE_KEY) {
            if t == NamespaceKind::Scheme.type_tag() {
                let sname = m
                    .get(NAMESPACE_NAME_KEY)
                    .and_then(|v| v.as_str().ok())
                    .unwrap_or("<scheme>")
                    .to_string();
                if m.get("__instantiated") == Some(&Value::Bool(true)) {
                    return Err(format!(
                        "scheme instance '{sname}' is already instantiated and cannot be called"
                    ));
                }
                let functor_key = m
                    .get("__functor_key")
                    .or_else(|| m.get(NAMESPACE_NAME_KEY))
                    .and_then(|v| v.as_str().ok())
                    .unwrap_or(&sname)
                    .to_string();
                if self.scheme_functors.contains_key(&functor_key) {
                    return self.instantiate_functor_scheme(
                        &functor_key,
                        &sname,
                        pos_args,
                        named_args,
                    );
                }
                return Err(format!(
                    "parameterized scheme instantiation is not yet supported: '{sname}(...)'"
                ));
            }
            if t == NamespaceKind::Module.type_tag() {
                let mname = m
                    .get(NAMESPACE_NAME_KEY)
                    .and_then(|v| v.as_str().ok())
                    .unwrap_or("<module>");
                return Err(format!(
                    "parameterized module instantiation is not yet supported: '{mname}(...)'"
                ));
            }
        }
        Err(format!("map value is not callable: {m:?}"))
    }

    #[inline(never)]
    pub fn invoke_value(
        &mut self,
        callee: &Value,
        pos_args: Vec<Value>,
        named_args: Vec<(String, Value)>,
        using_vals: Vec<(String, Value)>,
    ) -> Result<Value, String> {
        match callee {
            Value::Closure {
                params,
                body,
                captured,
            } => self.invoke_closure(params, body, captured, &pos_args, &named_args),
            Value::Inverse {
                target,
                wrt,
                remap,
                display,
            } => self.invoke_inverse_value(target, wrt, remap, display, pos_args, named_args),
            Value::ProtocolRef(pname) => {
                self.invoke_protocol_ref(pname, pos_args, named_args, using_vals)
            }
            Value::Map(m) => self.invoke_map_value(m, pos_args, named_args, using_vals),
            Value::BuiltinFn(name) => {
                if let Some(target) = name.strip_prefix("inv:") {
                    let raw = target
                        .strip_prefix("fn:")
                        .or_else(|| target.strip_prefix("sbox:"))
                        .unwrap_or(target);
                    let display = display_from_any_internal(raw);
                    return Err(format!(
                        "function inversion ({display}^-1) is not yet supported until Phase 11 Step 5"
                    ));
                }
                if let Some(fname) = name.strip_prefix("fn:") {
                    return self.exec_user_fn(fname, &pos_args, &named_args);
                }
                if let Some(sname) = name.strip_prefix("sbox:") {
                    return self.exec_sbox(sname, &pos_args);
                }
                if let Some(stname) = name.strip_prefix("struct:") {
                    return self.exec_struct_ctor(stname, &pos_args, &named_args);
                }
                if let Some(vpath) = name.strip_prefix("ctor:") {
                    let (ename, vname) = vpath.split_once('.').unwrap_or(("", vpath));
                    return Ok(make_enum_variant(ename, vname, pos_args));
                }
                if let Some(tname) = name.strip_prefix("tag:") {
                    return Ok(make_enum_variant("Msg", tname, pos_args));
                }
                if let Some(zname) = name.strip_prefix("zktx:") {
                    return self.exec_zk_tx(zname, &pos_args, &named_args);
                }
                if let Some(fkey) = name.strip_prefix("func_init:") {
                    return self.init_functionality_instance(fkey, &pos_args, &named_args);
                }
                if let Some(fkey) = name.strip_prefix("func_direct_input:") {
                    let id = self.get_or_create_default_func_instance(fkey)?;
                    return self.exec_functionality_input(id, &pos_args, &named_args);
                }
                if let Some(id_s) = name.strip_prefix("func_inst_input:") {
                    let id: u64 = id_s
                        .parse()
                        .map_err(|_| format!("invalid functionality instance id: {id_s}"))?;
                    return self.exec_functionality_input(id, &pos_args, &named_args);
                }
                if let Some(id_s) = name.strip_prefix("func_inst_state:") {
                    let id: u64 = id_s
                        .parse()
                        .map_err(|_| format!("invalid functionality instance id: {id_s}"))?;
                    let inst = self
                        .func_instances
                        .get(&id)
                        .ok_or_else(|| format!("unknown functionality instance {id}"))?;
                    return Ok(Value::Map(inst.state.clone()));
                }
                if let Some(id_s) = name.strip_prefix("func_inst_leakage:") {
                    let id: u64 = id_s
                        .parse()
                        .map_err(|_| format!("invalid functionality instance id: {id_s}"))?;
                    let inst = self
                        .func_instances
                        .get(&id)
                        .ok_or_else(|| format!("unknown functionality instance {id}"))?;
                    return Ok(Value::List(inst.leakage.clone()));
                }
                if let Some(id_s) = name.strip_prefix("func_inst_delivered:") {
                    let id: u64 = id_s
                        .parse()
                        .map_err(|_| format!("invalid functionality instance id: {id_s}"))?;
                    let inst = self
                        .func_instances
                        .get(&id)
                        .ok_or_else(|| format!("unknown functionality instance {id}"))?;
                    return Ok(Value::Map(collapse_delivered_map(&inst.delivered)));
                }
                if let Some(id_s) = name.strip_prefix("func_inst_snapshot:") {
                    let id: u64 = id_s
                        .parse()
                        .map_err(|_| format!("invalid functionality instance id: {id_s}"))?;
                    let inst = self
                        .func_instances
                        .get(&id)
                        .ok_or_else(|| format!("unknown functionality instance {id}"))?;
                    let mut snap = BTreeMap::new();
                    snap.insert("state".to_string(), Value::Map(inst.state.clone()));
                    snap.insert("leakage".to_string(), Value::List(inst.leakage.clone()));
                    snap.insert(
                        "delivered".to_string(),
                        Value::Map(collapse_delivered_map(&inst.delivered)),
                    );
                    return Ok(Value::Map(snap));
                }
                if !using_vals.is_empty() {
                    let mut umap = BTreeMap::new();
                    for (k, v) in using_vals {
                        umap.insert(k, v);
                    }
                    self.using_stack.push(umap);
                    let r = stdlib::call_builtin(name, &pos_args, &named_args, self);
                    self.using_stack.pop();
                    return r;
                }
                stdlib::call_builtin(name, &pos_args, &named_args, self)
            }
            other => Err(format!("value of type {} is not callable", other.type_name())),
        }
    }

    fn bind_params(
        &mut self,
        params: &[Param],
        pos_args: &[Value],
        named_args: &[(String, Value)],
    ) -> Result<(), String> {
        // CHK-02: Strict call binding — reject extra positional args, unknown named args,
        // duplicate args, and missing required args (params with explicit defaults stay optional).
        if pos_args.len() > params.len() {
            return Err(format!(
                "too many positional arguments: expected at most {}, got {}",
                params.len(),
                pos_args.len()
            ));
        }
        let mut seen_named: BTreeSet<&str> = BTreeSet::new();
        for (k, _) in named_args {
            if !params.iter().any(|p| p.name == *k) {
                return Err(format!("unknown named argument '{k}'"));
            }
            if !seen_named.insert(k.as_str()) {
                return Err(format!("duplicate named argument '{k}'"));
            }
        }
        for (i, p) in params.iter().enumerate() {
            let pos_v = pos_args.get(i);
            let named_v = named_args.iter().find(|(k, _)| k == &p.name).map(|(_, v)| v);
            if pos_v.is_some() && named_v.is_some() {
                return Err(format!("duplicate argument for parameter '{}'", p.name));
            }
            let raw = if let Some(v) = pos_v {
                v.clone()
            } else if let Some(v) = named_v {
                v.clone()
            } else if let Some(default_expr) = &p.default {
                self.eval_expr_cf(default_expr)
                    .map_err(|e| e.into_error_string())?
            } else {
                let required_count = params.iter().filter(|q| q.default.is_none()).count();
                return Err(format!(
                    "missing required argument '{}' (expected {} required argument(s), got {})",
                    p.name,
                    required_count,
                    pos_args.len() + named_args.len()
                ));
            };
            let coerced = coerce_for_type_expr(raw, p.ty.as_ref(), self)?;
            self.define_local(p.name.clone(), coerced);
        }
        Ok(())
    }

    #[inline(never)]
    pub(crate) fn exec_user_fn(
        &mut self,
        name: &str,
        pos_args: &[Value],
        named_args: &[(String, Value)],
    ) -> Result<Value, String> {
        // VM-compiled functions receive a full positional argument list. If omitted
        // trailing parameters all have defaults, use the tree-walker so defaults are
        // evaluated with the normal binding semantics.
        let omitted_defaults = self.fns.get(name).is_some_and(|def| {
            def.params.len() > pos_args.len()
                && def
                    .params
                    .iter()
                    .skip(pos_args.len())
                    .all(|p| p.default.is_some())
        });
        if self.vm_enabled && named_args.is_empty() && !omitted_defaults {
            let overridden = !self.using_stack.is_empty()
                && self.using_stack.iter().rev().any(|u| u.contains_key(name));
            if !overridden {
                if self.vm_dirty {
                    self.ensure_vm_compiled();
                }
                if let Some(&fn_id) = self.vm_fn_ids.get(name) {
                    let is_compiled = self
                        .vm_chunks
                        .get(fn_id)
                        .and_then(|c| c.as_ref())
                        .is_some();
                    if is_compiled {
                        return crate::vm::exec_vm(self, fn_id, pos_args);
                    }
                    if self.fns.contains_key(name) {
                        if self.opts.vm_strict {
                            return Err(format!(
                                "VM strict mode: function '{name}' cannot be compiled to VM bytecode (unsupported construct or closure/default environment); tree-walker fallback is disabled"
                            ));
                        }
                        if self.vm_fallback_reported.insert(name.to_string()) {
                            self.record_trace(
                                "vm_fallback",
                                format!(
                                    "function '{name}' fell back to AST tree-walker (VM bytecode compiler does not support its constructs)"
                                ),
                            );
                        }
                    }
                }
            }
        }
        // EVL-01: Guard tree-walker recursion depth against OS stack overflow.
        if self.call_depth >= MAX_TREE_CALL_DEPTH {
            return Err(format!(
                "maximum recursion depth exceeded ({MAX_TREE_CALL_DEPTH}) in '{name}'"
            ));
        }
        let def = Box::new(
            self.fns
                .get(name)
                .cloned()
                .ok_or_else(|| format!("undefined function: {name}"))?,
        );
        let has_yield = stmts_contain_yield(&def.body);
        let prev_yields = self.active_yields.take();
        if has_yield {
            self.active_yields = Some(Vec::new());
        }
        self.call_depth += 1;
        self.push_frame();
        if let Some(env) = &def.env {
            for (k, v) in env {
                self.define_local(k.clone(), v.clone());
            }
        }
        if let Err(e) = self.bind_params(&def.params, pos_args, named_args) {
            self.pop_frame();
            self.call_depth -= 1;
            self.active_yields = prev_yields;
            return Err(e);
        }
        let res = self.eval_block_cf(&def.body);
        self.pop_frame();
        self.call_depth -= 1;
        let collected = self.active_yields.take();
        self.active_yields = prev_yields;
        match res {
            Ok(v) | Err(ControlFlow::Return(v)) => {
                let out = if let Some(ys) = collected {
                    Value::List(ys)
                } else {
                    v
                };
                coerce_for_type_expr(out, def.ret.as_ref(), self)
            }
            Err(other) => Err(other.into_error_string()),
        }
    }

    fn exec_sbox(&mut self, name: &str, pos_args: &[Value]) -> Result<Value, String> {
        if self.call_depth >= MAX_TREE_CALL_DEPTH {
            return Err(format!(
                "maximum recursion depth exceeded ({MAX_TREE_CALL_DEPTH}) in sbox '{name}'"
            ));
        }
        let def = self
            .sboxes
            .get(name)
            .cloned()
            .ok_or_else(|| format!("undefined sbox: {name}"))?;
        if pos_args.len() != 1 {
            return Err(format!(
                "sbox {name} expects exactly 1 argument, got {}",
                pos_args.len()
            ));
        }
        let raw_x = &pos_args[0];
        let x = coerce_for_type_expr(raw_x.clone(), def.param.ty.as_ref(), self)?;
        if let Some(tbl) = &def.table {
            let idx = x.as_i128()? as usize;
            let val = tbl
                .get(idx)
                .copied()
                .ok_or_else(|| format!("sbox {name} index {idx} out of bounds"))?;
            return coerce_for_type_expr(Value::Int(val), def.ret.as_ref(), self);
        }
        self.call_depth += 1;
        self.push_frame();
        if let Some(env) = &def.env {
            for (k, v) in env {
                self.define_local(k.clone(), v.clone());
            }
        }
        self.define_local(def.param.name.clone(), x);
        for (bname, bexpr) in &def.where_binds {
            let bv = self
                .eval_expr_cf(bexpr)
                .map_err(|e| e.into_error_string())?;
            self.define_local(bname.clone(), bv);
        }
        let res = self.eval_block_cf(&def.body);
        self.pop_frame();
        self.call_depth -= 1;
        match res {
            Ok(v) | Err(ControlFlow::Return(v)) => {
                coerce_for_type_expr(v, def.ret.as_ref(), self)
            }
            Err(other) => Err(other.into_error_string()),
        }
    }

    fn exec_struct_ctor(
        &mut self,
        name: &str,
        pos_args: &[Value],
        named_args: &[(String, Value)],
    ) -> Result<Value, String> {
        let fields = self
            .structs
            .get(name)
            .cloned()
            .unwrap_or_default();
        let display_name = display_from_any_internal(name);
        let mut m = BTreeMap::new();
        m.insert("__type".to_string(), Value::Str("Struct".to_string()));
        m.insert("__name".to_string(), Value::Str(display_name.clone()));
        if name != display_name {
            m.insert("__struct_key".to_string(), Value::Str(name.to_string()));
        }
        if pos_args.len() == 1 && named_args.is_empty() {
            if let Value::Map(inner) = &pos_args[0] {
                for (k, v) in inner {
                    if !k.starts_with("__") {
                        m.insert(k.clone(), v.clone());
                    }
                }
                return Ok(Value::Map(m));
            }
        }
        for (i, fname) in fields.iter().enumerate() {
            if let Some(v) = pos_args.get(i) {
                m.insert(fname.clone(), v.clone());
            } else if let Some((_, v)) = named_args.iter().find(|(k, _)| k == fname) {
                m.insert(fname.clone(), v.clone());
            }
        }
        for (k, v) in named_args {
            m.entry(k.clone()).or_insert_with(|| v.clone());
        }
        Ok(Value::Map(m))
    }

    fn exec_zk_tx(
        &mut self,
        name: &str,
        pos_args: &[Value],
        named_args: &[(String, Value)],
    ) -> Result<Value, String> {
        let def = self
            .zk_txs
            .get(name)
            .cloned()
            .ok_or_else(|| format!("undefined zk_tx: {name}"))?;
        self.push_frame();
        if let Some(env) = &def.env {
            for (k, v) in env {
                self.define_local(k.clone(), v.clone());
            }
        }
        let all_params: Vec<Param> = def
            .public_params
            .iter()
            .chain(def.private_params.iter())
            .cloned()
            .collect();
        if let Err(e) = self.bind_params(&all_params, pos_args, named_args) {
            self.pop_frame();
            return Err(e);
        }
        let persisted_state = self.zk_tx_states.get(name).cloned();
        let eval_res = (|| -> Result<(bool, BTreeMap<String, Value>), String> {
            let mut advanced_state = persisted_state.unwrap_or_default();
            for (sname, sexpr) in &def.state {
                if let Some(v) = advanced_state.get(sname).cloned() {
                    self.define_local(sname.clone(), v);
                } else if self.lookup_var(sname).is_none() {
                    let v = self
                        .eval_expr_cf(sexpr)
                        .map_err(|e| e.into_error_string())?;
                    self.define_local(sname.clone(), v.clone());
                    advanced_state.insert(sname.clone(), v);
                }
            }
            for req in &def.requires {
                let Stmt::Expr(expr) = &req.node else {
                    return Err(format!(
                        "zk_tx `{name}` require constraint must be a Bool expression, not a statement"
                    ));
                };
                match self
                    .eval_expr_cf(expr)
                    .map_err(|e| e.into_error_string())?
                {
                    Value::Bool(true) => {}
                    Value::Bool(false) => return Ok((false, advanced_state)),
                    other => {
                        return Err(format!(
                            "zk_tx `{name}` require constraint must evaluate to Bool, got {} ({})",
                            other.to_display_string(),
                            other.type_name()
                        ));
                    }
                }
                // Persistent-state convention for nullifier-style guards:
                // `not (<elem> in <state_set>)` consumes `<elem>` into the set on success.
                if let Expr::Unary {
                    op: UnaryOp::Not,
                    expr: inner,
                } = &expr.node
                {
                    if let Expr::Binary {
                        op: BinOp::In,
                        lhs,
                        rhs,
                    } = &inner.node
                    {
                        if let Expr::Ident(set_name) = &rhs.node {
                            if def.state.iter().any(|(sn, _)| sn == set_name) {
                                if let Some(Value::Set(mut items)) =
                                    advanced_state.get(set_name).cloned()
                                {
                                    if let Ok(elem) = self.eval_expr_cf(lhs) {
                                        if !items.iter().any(|x| values_equal(x, &elem)) {
                                            items.push(elem);
                                        }
                                        let new_set = Value::Set(set_dedup(items));
                                        self.define_local(set_name.clone(), new_set.clone());
                                        advanced_state.insert(set_name.clone(), new_set);
                                    }
                                }
                            }
                        }
                    }
                }
            }
            Ok((true, advanced_state))
        })();
        self.pop_frame();
        match eval_res {
            Ok((ok, state)) => {
                if ok {
                    self.zk_tx_states.insert(name.to_string(), state);
                }
                Ok(Value::Bool(ok))
            }
            Err(e) => Err(e),
        }
    }

    #[inline(never)]
    fn exec_protocol(
        &mut self,
        name: &str,
        bound_params: &BTreeMap<String, Value>,
        pos_args: Vec<Value>,
        named_args: Vec<(String, Value)>,
        using_vals: Vec<(String, Value)>,
    ) -> Result<Value, ControlFlow> {
        let def = self
            .protocols
            .get(name)
            .cloned()
            .ok_or_else(|| ControlFlow::Error(format!("undefined protocol: {name}")))?;

        let mut named_args = named_args;
        if !self.opts.input_overrides.is_empty() || self.opts.gen_override.is_some() {
            let saved_overrides = std::mem::take(&mut self.opts.input_overrides);
            let saved_gen = self.opts.gen_override.take();
            let mut override_vals = BTreeMap::new();
            for (k, expr_src) in &saved_overrides {
                let v = self
                    .eval_override_expr(k, expr_src)
                    .map_err(ControlFlow::Error)?;
                override_vals.insert(k.clone(), v);
            }
            if let Some(ref gen_name) = saved_gen {
                let gen_callee = self.lookup_var(gen_name).ok_or_else(|| {
                    ControlFlow::Error(format!("gen_override function '{gen_name}' not found"))
                })?;
                let mut r_idx: i128 = 1;
                for (k, v) in named_args.iter_mut() {
                    if k.contains('.') && !override_vals.contains_key(k) {
                        let gv = self
                            .invoke_value(&gen_callee, vec![Value::Int(r_idx)], Vec::new(), Vec::new())
                            .map_err(ControlFlow::Error)?;
                        *v = gv;
                        r_idx += 1;
                    }
                }
            }
            for (k, v) in named_args.iter_mut() {
                if let Some(ov) = override_vals.remove(k) {
                    *v = ov;
                }
            }
            for (k, ov) in override_vals {
                named_args.push((k, ov));
            }
            self.opts.input_overrides = saved_overrides;
            self.opts.gen_override = saved_gen;
        }

        let prev_round = self.current_round;
        let prev_party = self.current_party.take();
        let prev_views = std::mem::take(&mut self.party_views);
        let prev_channel_queues = std::mem::take(&mut self.channel_queues);
        let prev_named_queues = std::mem::take(&mut self.named_channel_queues);
        let prev_channel_ids = std::mem::take(&mut self.channel_queue_ids);
        let prev_named_ids = std::mem::take(&mut self.named_channel_queue_ids);
        let prev_consumed = std::mem::take(&mut self.consumed_channel_msgs);

        // Build `using` override map from caller overrides first; protocol-declared
        // oracles are evaluated (with their ROM tag) after parameters are bound.
        let mut umap = BTreeMap::new();
        for (k, v) in using_vals {
            umap.insert(k, v);
        }
        self.using_stack.push(umap);
        self.push_frame();
        if let Some(env) = &def.env {
            for (k, v) in env {
                self.define_local(k.clone(), v.clone());
            }
        }

        // Bind protocol parameters strictly from positional, named, or default values.
        let mut param_named: Vec<(String, Value)> = Vec::new();
        for (k, v) in bound_params {
            param_named.push((k.clone(), v.clone()));
        }
        for (k, v) in &named_args {
            if !k.contains('.') && !param_named.iter().any(|(n, _)| n == k) {
                param_named.push((k.clone(), v.clone()));
            }
        }
        if let Err(e) = self.bind_params(&def.params, &pos_args, &param_named) {
            self.pop_frame();
            self.using_stack.pop();
            self.party_views = prev_views;
            self.channel_queues = prev_channel_queues;
            self.named_channel_queues = prev_named_queues;
            self.channel_queue_ids = prev_channel_ids;
            self.named_channel_queue_ids = prev_named_ids;
            self.consumed_channel_msgs = prev_consumed;
            self.current_round = prev_round;
            self.current_party = prev_party;
            return Err(ControlFlow::Error(e));
        }
        for p in &def.params {
            if let Some(v) = self.lookup_var(&p.name) {
                // If param is an EC group (like `G = Ristretto255`), bind `g = G.G` and `Z_q = G.Scalar`
                if let Some(curve) = crypto::is_curve_namespace(&v) {
                    self.define_local("g".to_string(), crypto::curve_generator(curve));
                    self.define_local(
                        "Z_q".to_string(),
                        stdlib::make_domain("Z_q", Some(crypto::ec_order_for_curve(curve))),
                    );
                }
            }
        }

        // Bind dotted party inputs (e.g., `P.sk = sk`, `S.InitSet = s_set`, `L.RoundUpdate = l_upd`)
        let mut round_arrays: BTreeMap<String, Vec<Value>> = BTreeMap::new();
        for (k, v) in &named_args {
            if let Some((party, var)) = k.split_once('.') {
                let pv = self
                    .party_views
                    .entry(party.to_string())
                    .or_insert_with(|| PartyView::new(party));
                pv.inputs.insert(var.to_string(), v.to_display_string());
                self.define_local(var.to_string(), v.clone());
                if var == "RoundUpdate" {
                    if let Value::List(xs) = v {
                        round_arrays.insert("X_r".to_string(), xs.clone());
                    }
                }
                if var == "msg" {
                    if let Value::List(xs) = v {
                        round_arrays.insert("msg_r".to_string(), xs.clone());
                    }
                }
            } else if !def.params.iter().any(|p| p.name == *k) {
                self.define_local(k.clone(), v.clone());
            }
        }

        // Evaluate protocol-declared oracles with their declared ROM/QROM tags.
        for (oname, oexpr) in &def.oracles {
            let already_overridden = self
                .using_stack
                .last()
                .is_some_and(|u| u.contains_key(oname));
            if already_overridden {
                continue;
            }
            let ov = self.eval_expr_cf(oexpr)?;
            let ov = match ov {
                Value::BuiltinFn(tag) if tag.starts_with("RO:") => Value::BuiltinFn(tag),
                Value::Str(tag) => Value::BuiltinFn(format!("RO:{tag}")),
                other => other,
            };
            if let Some(u) = self.using_stack.last_mut() {
                u.insert(oname.clone(), ov);
            }
        }

        // Legacy threshold-ElGamal fixtures declare `enc = ElGamal.ThresholdExp(...)`
        // but omit explicit `pk`/`sk_s`/`sk_l` party inputs; derive a consistent
        // shared key only for protocols that actually construct ThresholdExp.
        let uses_threshold_elgamal = format!("{:?}", def.body).contains("ThresholdExp");
        if uses_threshold_elgamal {
            let local_has = |scopes: &[BTreeMap<String, Value>], name: &str| {
                scopes.last().is_some_and(|frame| frame.contains_key(name))
            };
            if !local_has(&self.scopes, "sk_s") {
                self.define_local("sk_s".to_string(), Value::Int(1));
            }
            if !local_has(&self.scopes, "sk_l") {
                self.define_local("sk_l".to_string(), Value::Int(1));
            }
            if !local_has(&self.scopes, "pk") {
                let g = self
                    .lookup_var("g")
                    .unwrap_or_else(|| crypto::curve_generator("Ristretto255"));
                let sk_sum = match (self.lookup_var("sk_s"), self.lookup_var("sk_l")) {
                    (Some(a), Some(b)) => {
                        let va = crate::stdlib::value_to_bigint(&a).unwrap_or_else(|_| 1.into());
                        let vb = crate::stdlib::value_to_bigint(&b).unwrap_or_else(|_| 1.into());
                        va + vb
                    }
                    _ => 2.into(),
                };
                let pk = crypto::ec_scalar_mul(&g, &sk_sum).unwrap_or(g);
                self.define_local("pk".to_string(), pk);
            }
        }

        let mut party_outputs: BTreeMap<String, Vec<Value>> = BTreeMap::new();
        let exec_res = self.exec_proto_stmts(&def.body, &round_arrays, &mut party_outputs);

        let local_views = std::mem::replace(&mut self.party_views, prev_views);
        self.channel_queues = prev_channel_queues;
        self.named_channel_queues = prev_named_queues;
        self.channel_queue_ids = prev_channel_ids;
        self.named_channel_queue_ids = prev_named_ids;
        self.consumed_channel_msgs = prev_consumed;
        // Merge views into session party_views so caller can inspect them too!
        for (p, pv) in &local_views {
            self.party_views.insert(p.clone(), pv.clone());
        }
        self.pop_frame();
        self.using_stack.pop();
        self.current_round = prev_round;
        self.current_party = prev_party;

        if let Err(cf) = exec_res {
            match cf {
                ControlFlow::Abort(msg) => {
                    let mut res = BTreeMap::new();
                    res.insert("aborted".to_string(), Value::Str(msg));
                    let mut views_map = BTreeMap::new();
                    for (p, pv) in local_views {
                        views_map.insert(p, Value::PartyViewVal(pv));
                    }
                    res.insert("views".to_string(), Value::Map(views_map));
                    return Ok(Value::Map(res));
                }
                other => return Err(other),
            }
        }

        // Build result map exposing `res.<Party>.output` AND `res.views.<Party>`
        let mut res = BTreeMap::new();
        res.insert("aborted".to_string(), Value::Unit);
        let mut views_map = BTreeMap::new();
        for (party, pv) in local_views {
            let mut pmap = BTreeMap::new();
            let out_val = match party_outputs.get(&party) {
                Some(outs) if outs.len() == 1 => outs[0].clone(),
                Some(outs) => Value::List(outs.clone()),
                None => Value::Unit,
            };
            pmap.insert("output".to_string(), out_val);
            pmap.insert("view".to_string(), Value::PartyViewVal(pv.clone()));
            res.insert(party.clone(), Value::Map(pmap));
            views_map.insert(party, Value::PartyViewVal(pv));
        }
        res.insert("views".to_string(), Value::Map(views_map));
        for (party, outs) in &party_outputs {
            if !res.contains_key(party) {
                let mut pmap = BTreeMap::new();
                let out_val = match outs.len() {
                    0 => Value::Unit,
                    1 => outs[0].clone(),
                    _ => Value::List(outs.clone()),
                };
                pmap.insert("output".to_string(), out_val);
                res.insert(party.clone(), Value::Map(pmap));
            }
        }
        Ok(Value::Map(res))
    }

    fn exec_proto_stmts(
        &mut self,
        stmts: &[Spanned<ProtoStmt>],
        round_arrays: &BTreeMap<String, Vec<Value>>,
        party_outputs: &mut BTreeMap<String, Vec<Value>>,
    ) -> Result<(), ControlFlow> {
        for ps in stmts {
            match &ps.node {
                ProtoStmt::State(inits) => {
                    for (name, expr) in inits {
                        let v = self.eval_expr_cf(expr)?;
                        self.define_local(name.clone(), v);
                    }
                }
                ProtoStmt::ManualRound { round_num, body } => {
                    self.current_round = *round_num;
                    self.record_trace("round", format!("round {round_num}"));
                    self.deliver_pending_attack_deliveries()?;
                    self.exec_proto_stmts(body, round_arrays, party_outputs)?;
                }
                ProtoStmt::LoopRound { var, range, body } => {
                    let mut it = self.eval_iterable_lazy(range)?;
                    // When caller passed a shorter round array (e.g., 2 RoundUpdates for delta=4), cap to actual supplied rounds
                    let cap = round_arrays
                        .values()
                        .filter(|xs| !xs.is_empty())
                        .map(|xs| xs.len())
                        .min();
                    let mut idx = 0usize;
                    while let Some(item) = it.next_value() {
                        if cap.is_some_and(|c| idx >= c) {
                            break;
                        }
                        self.tick()?;
                        self.define_local(var.clone(), item.clone());
                        let rnum = item.as_i128().unwrap_or((idx + 1) as i128) as u64;
                        self.current_round = rnum;
                        for (alias, xs) in round_arrays {
                            if let Some(elem) = xs.get(idx) {
                                self.define_local(alias.clone(), elem.clone());
                            }
                        }
                        self.record_trace("round", format!("round {var}={rnum}"));
                        self.deliver_pending_attack_deliveries()?;
                        self.exec_proto_stmts(body, round_arrays, party_outputs)?;
                        idx += 1;
                    }
                }
                ProtoStmt::Phase { name, body } => {
                    self.record_trace("phase", name.clone());
                    self.exec_proto_stmts(body, round_arrays, party_outputs)?;
                }
                ProtoStmt::PartyBlock { party, body } => {
                    self.current_party = Some(party.clone());
                    self.party_views
                        .entry(party.clone())
                        .or_insert_with(|| PartyView::new(party));
                    for st in body {
                        match &st.node {
                            Stmt::Output(e) => {
                                let v = self.eval_expr_cf(e)?;
                                if let Some(pv) = self.party_views.get_mut(party) {
                                    pv.outputs.push(v.to_display_string());
                                }
                                party_outputs.entry(party.clone()).or_default().push(v.clone());
                                self.record_trace("output", v.to_display_string());
                            }
                            other => {
                                self.eval_stmt_cf(other)?;
                            }
                        }
                    }
                    // Capture state snapshot for party
                    let snap = self.scopes.last().map(|s| {
                        s.iter()
                            .filter(|(k, _)| !k.starts_with("__"))
                            .map(|(k, v)| (k.clone(), v.to_display_string()))
                            .collect::<BTreeMap<_, _>>()
                    });
                    if let (Some(snap), Some(pv)) = (snap, self.party_views.get_mut(party)) {
                        pv.state_snapshots.push((self.current_round, snap));
                    }
                    self.current_party = None;
                }
                ProtoStmt::SendArrow { from, to, msg } => {
                    let v = self.eval_expr_cf(msg)?;
                    self.intercept_and_deliver_message("msg", from, to, v)?;
                }
                ProtoStmt::OnHandler { .. } => {}
                ProtoStmt::Stmt(st) => {
                    if let Stmt::Output(e) = st {
                        let v = self.eval_expr_cf(e)?;
                        if let Some(party) = self.current_party.clone() {
                            if let Some(pv) = self.party_views.get_mut(&party) {
                                pv.outputs.push(v.to_display_string());
                            }
                        }
                        party_outputs
                            .entry(
                                self.current_party
                                    .clone()
                                    .unwrap_or_else(|| "_protocol".to_string()),
                            )
                            .or_default()
                            .push(v.clone());
                        self.record_trace("output", v.to_display_string());
                    } else {
                        self.eval_stmt_cf(st)?;
                    }
                }
            }
        }
        Ok(())
    }

    fn eval_override_expr(&mut self, key: &str, expr_src: &str) -> Result<Value, String> {
        let expr = proofoven_syntax::parse_expr(expr_src).map_err(|errs| {
            format!("invalid input override expression for '{key}': '{expr_src}': {errs:?}")
        })?;
        self.eval_expr(&expr)
    }

    fn eval_generator_for_bind(
        &mut self,
        index: Option<&Spanned<Expr>>,
        gen_expr: &Spanned<Expr>,
    ) -> Result<Value, String> {
        if let Some(idx) = index {
            if let Expr::Range { .. } = &idx.node {
                let mut it = self
                    .eval_iterable_lazy(idx)
                    .map_err(|e| e.into_error_string())?;
                let mut out = Vec::new();
                while let Some(r) = it.next_value() {
                    self.tick().map_err(|e| e.into_error_string())?;
                    self.push_scope();
                    self.define_local("r".to_string(), r);
                    let res = self.eval_expr(gen_expr);
                    self.pop_scope();
                    out.push(res?);
                }
                return Ok(Value::List(out));
            }
            let r = self.eval_expr(idx)?;
            self.push_scope();
            self.define_local("r".to_string(), r);
            let res = self.eval_expr(gen_expr);
            self.pop_scope();
            return res;
        }
        self.eval_expr(gen_expr)
    }

    fn eval_gen_override_for_bind(
        &mut self,
        gen_callee: &Value,
        index: Option<&Spanned<Expr>>,
        fallback_r: i128,
    ) -> Result<Value, String> {
        if let Some(idx) = index {
            if let Expr::Range { .. } = &idx.node {
                let mut it = self
                    .eval_iterable_lazy(idx)
                    .map_err(|e| e.into_error_string())?;
                let mut out = Vec::new();
                while let Some(r) = it.next_value() {
                    self.tick().map_err(|e| e.into_error_string())?;
                    out.push(self.invoke_value(gen_callee, vec![r], Vec::new(), Vec::new())?);
                }
                return Ok(Value::List(out));
            }
            let r = self.eval_expr(idx)?;
            return self.invoke_value(gen_callee, vec![r], Vec::new(), Vec::new());
        }
        self.invoke_value(gen_callee, vec![Value::Int(fallback_r)], Vec::new(), Vec::new())
    }

    fn randomize_like(&mut self, val: &Value) -> Value {
        self.randomize_like_with_width(val, None)
    }

    /// Draw a fresh random value of the same value shape/declared width as `val`.
    /// Used by `--random-inputs`; integer/EC-scalar inputs use their full type domain
    /// (never a 4-digit shrink), and `Expr::Bits` widths are preserved exactly.
    fn randomize_like_with_width(&mut self, val: &Value, width: Option<usize>) -> Value {
        if let Some(w) = width {
            match val {
                Value::Int(_) => {
                    let v = if w == 0 {
                        0u128
                    } else if w >= 128 {
                        self.random_u128()
                    } else {
                        let limit = 1u128 << w;
                        let mask = limit - 1;
                        self.random_u128() & mask
                    };
                    return Value::Int(v as i128);
                }
                Value::Bytes(_) => {
                    let nbytes = (w + 7) / 8;
                    let mut buf = vec![0u8; nbytes];
                    self.rng.fill_bytes(&mut buf);
                    let rem = w % 8;
                    if rem != 0 && !buf.is_empty() {
                        buf[0] &= (1u8 << rem) - 1;
                    }
                    return Value::Bytes(buf);
                }
                _ => {}
            }
        }
        if crypto::is_ec_point(val) {
            let curve = match val {
                Value::Map(m) => m
                    .get("curve")
                    .and_then(|v| v.as_str().ok())
                    .unwrap_or("P256")
                    .to_string(),
                _ => "P256".to_string(),
            };
            let order = crypto::ec_order_for_curve(&curve);
            if order > BigInt::from(1) {
                let mut k = dist::sample_bigint_below(&order, self);
                if k.is_zero() {
                    k = BigInt::from(1);
                }
                return crypto::ec_scalar_mul(val, &k).unwrap_or_else(|_| val.clone());
            }
            return val.clone();
        }
        match val {
            Value::Byte(_) => Value::Byte(self.rng.r#gen()),
            Value::Int(_) => {
                // `Int` is an unbounded integer type; sample its full positive i128 domain
                // rather than shrinking keys to 1..10000.
                let v = self.random_u128() & ((1u128 << 127) - 1);
                Value::Int(v as i128)
            }
            Value::BigInt(b) => {
                let bits = (b.bits() as usize).max(128).min(4096);
                let modulus = BigInt::from(1u8) << bits;
                Value::BigInt(dist::sample_bigint_below(&modulus, self))
            }
            Value::Bool(_) => Value::Bool(self.rng.gen_bool(0.5)),
            Value::Float(_) => Value::Float((self.rng.next_u64() as f64) / (u64::MAX as f64)),
            Value::Bytes(bs) => {
                let mut out = vec![0u8; bs.len()];
                self.rng.fill_bytes(&mut out);
                Value::Bytes(out)
            }
            Value::Str(st) => {
                let n = st.chars().count().max(1);
                let out: String = (0..n)
                    .map(|_| (b'a' + dist::sample_u32_below(26, self) as u8) as char)
                    .collect();
                Value::Str(out)
            }
            Value::GfElem { deg, poly, .. } => {
                let mask = if *deg >= 64 {
                    u64::MAX
                } else {
                    (1u64 << (*deg as u32)) - 1
                };
                Value::GfElem {
                    val: self.rng.next_u64() & mask,
                    deg: *deg,
                    poly: *poly,
                }
            }
            Value::ModInt { modulus, .. } => Value::ModInt {
                val: dist::sample_bigint_below(modulus, self),
                modulus: modulus.clone(),
            },
            Value::Set(xs) => {
                let target_len = xs.len();
                if target_len == 0 {
                    return Value::Set(Vec::new());
                }
                let mut out = Vec::with_capacity(target_len);
                let mut attempts = 0usize;
                let max_attempts = target_len.saturating_mul(256).saturating_add(256);
                while out.len() < target_len && attempts < max_attempts {
                    attempts += 1;
                    let cand = self.randomize_like(&xs[attempts % xs.len()]);
                    if !out.iter().any(|existing| values_equal(existing, &cand)) {
                        out.push(cand);
                    }
                }
                if out.is_empty() {
                    Value::Set(xs.clone())
                } else {
                    Value::Set(set_dedup(out))
                }
            }
            Value::List(xs) => Value::List(xs.iter().map(|x| self.randomize_like(x)).collect()),
            Value::Tuple(xs) => Value::Tuple(xs.iter().map(|x| self.randomize_like(x)).collect()),
            Value::Map(m) => {
                // User record maps: randomize payload fields while preserving internal tags.
                if m.contains_key("__type") {
                    return val.clone();
                }
                let out = m
                    .iter()
                    .map(|(k, v)| (k.clone(), self.randomize_like(v)))
                    .collect();
                Value::Map(out)
            }
            other => other.clone(),
        }
    }

    fn random_u128(&mut self) -> u128 {
        let hi = self.rng.next_u64() as u128;
        let lo = self.rng.next_u64() as u128;
        (hi << 64) | lo
    }

    pub fn run_scenario(&mut self, sc: &ScenarioDef) -> Result<Value, String> {
        let explicit_seed = self.opts.seed_explicit || self.opts.seed != EvalOptions::default().seed;
        let seed = if self.opts.random_inputs {
            match sc.seed {
                Some(sc_s) => sc_s ^ self.opts.seed.wrapping_mul(0x9E37_79B9_7F4A_7C15),
                None => self.opts.seed,
            }
        } else if explicit_seed {
            self.opts.seed
        } else {
            sc.seed.unwrap_or(self.opts.seed)
        };
        let mut s = self.fork_with_seed(seed);
        s.coin_pins.clear();
        s.active_attacks = sc.attacks.clone();
        s.pending_attack_deliveries.clear();
        let raw_overrides = std::mem::take(&mut s.opts.input_overrides);
        let gen_override = s.opts.gen_override.take();
        let random_inputs = s.opts.random_inputs;

        let mut override_vals = BTreeMap::new();
        for (k, expr_src) in &raw_overrides {
            let v = s.eval_override_expr(k, expr_src)?;
            override_vals.insert(k.clone(), v);
        }

        let gen_callee = match gen_override {
            Some(ref gen_name) => Some(
                s.lookup_var(gen_name)
                    .ok_or_else(|| format!("gen_override function '{gen_name}' not found"))?,
            ),
            None => None,
        };

        // Bind exact / random / generator inputs with CLI overrides applied.
        let mut party_inputs: Vec<(String, Value)> = Vec::new();
        let mut grouped: BTreeMap<String, BTreeMap<String, Value>> = BTreeMap::new();
        let mut party_env: BTreeMap<String, BTreeMap<String, Value>> = BTreeMap::new();
        for (bind_idx, bind) in sc.inputs.iter().enumerate() {
            let key = bind.node.target.join(".");
            if let InputBindKind::Coins { label, round, value } = &bind.node.kind {
                let val = s.eval_expr(value)?;
                let party = bind.node.target.first().cloned().unwrap_or_default();
                let rd = match round {
                    Some(r) => s
                        .eval_expr(r)?
                        .as_i128()
                        .map_err(|e| format!("invalid coins round for {key}: {e}"))?
                        .max(0) as u64,
                    None => s.current_round,
                };
                s.coin_pins
                    .entry((party.clone(), rd))
                    .or_default()
                    .push_back(val.clone());
                s.coin_pins
                    .entry((format!("{party}:{label}"), rd))
                    .or_default()
                    .push_back(val);
                continue;
            }
            let leaf = bind.node.target.last().cloned().unwrap_or_default();
            let party = bind.node.target.first().cloned();
            if let Some(ov) = override_vals.remove(&key) {
                if bind.node.target.len() >= 2 {
                    party_env
                        .entry(bind.node.target[0].clone())
                        .or_default()
                        .insert(leaf, ov.clone());
                }
                party_inputs.push((key, ov));
                continue;
            }

            let is_range = matches!(
                bind.node.index.as_ref().map(|i| &i.node),
                Some(Expr::Range { .. })
            );
            let indices: Option<Vec<Value>> = match &bind.node.index {
                Some(idx_expr) => {
                    let iv = s.eval_expr(idx_expr)?;
                    if dist::is_range_value(&iv) {
                        let (start, end, inc, _rev) = dist::range_bounds(&iv)?;
                        let count = dist::range_len(start, end, inc);
                        if count > dist::MAX_RANGE_MATERIALIZE as u128 {
                            return Err(format!(
                                "range length {count} exceeds materialization limit ({})",
                                dist::MAX_RANGE_MATERIALIZE
                            ));
                        }
                        let mut it = s
                            .eval_iterable_lazy(idx_expr)
                            .map_err(|e| e.into_error_string())?;
                        let mut out = Vec::with_capacity(count as usize);
                        while let Some(v) = it.next_value() {
                            s.tick().map_err(|e| e.into_error_string())?;
                            out.push(v);
                        }
                        Some(out)
                    } else {
                        Some(vec![iv])
                    }
                }
                None => None,
            };

            let mut values: Vec<Value> = Vec::new();
            if let Some(ref gfn) = gen_callee {
                let gv =
                    s.eval_gen_override_for_bind(gfn, bind.node.index.as_ref(), bind_idx as i128 + 1)?;
                if is_range {
                    match gv {
                        Value::List(xs) => values = xs,
                        other => {
                            let n = indices.as_ref().map(|v| v.len()).unwrap_or(1);
                            values = vec![other; n];
                        }
                    }
                } else {
                    values.push(gv);
                }
            } else {
                match &bind.node.kind {
                    InputBindKind::Exact(e) => {
                        let bits_width = match &e.node {
                            Expr::Bits { width: Some(w), .. } => Some(*w),
                            _ => None,
                        };
                        if is_range {
                            for idxv in indices.as_ref().unwrap() {
                                s.push_scope();
                                s.define_local("r".to_string(), idxv.clone());
                                let ev = s.eval_expr(e);
                                s.pop_scope();
                                let ev = ev?;
                                values.push(if random_inputs {
                                    s.randomize_like_with_width(&ev, bits_width)
                                } else {
                                    ev
                                });
                            }
                        } else {
                            let exact_val = if let Some(idxv) = indices.as_ref().and_then(|v| v.first()) {
                                s.push_scope();
                                s.define_local("r".to_string(), idxv.clone());
                                let ev = s.eval_expr(e);
                                s.pop_scope();
                                ev?
                            } else {
                                s.eval_expr(e)?
                            };
                            values.push(if random_inputs {
                                s.randomize_like_with_width(&exact_val, bits_width)
                            } else {
                                exact_val
                            });
                        }
                    }
                    InputBindKind::Random { dist: d, constraint } => {
                        let count = if is_range {
                            indices.as_ref().map(|v| v.len()).unwrap_or(1)
                        } else {
                            1
                        };
                        for idx_i in 0..count {
                            let idxv = indices.as_ref().and_then(|v| v.get(idx_i)).cloned();
                            let mut attempts = 0usize;
                            loop {
                                attempts += 1;
                                if attempts > 10_000 {
                                    return Err(format!(
                                        "scenario '{}': rejection sampling timed out for {key}",
                                        sc.name
                                    ));
                                }
                                let cand =
                                    s.eval_sample(d).map_err(|e| e.into_error_string())?;
                                let ok = match constraint {
                                    Some(c) => {
                                        s.push_scope();
                                        let mut pv_maps = party_env.clone();
                                        if let Some(ref p) = party {
                                            if bind.node.target.len() >= 2 {
                                                pv_maps
                                                    .entry(p.clone())
                                                    .or_default()
                                                    .insert(leaf.clone(), cand.clone());
                                            }
                                        }
                                        for (p, map) in &pv_maps {
                                            s.define_local(p.clone(), Value::Map(map.clone()));
                                        }
                                        s.define_local(leaf.clone(), cand.clone());
                                        if let Some(ref idxv) = idxv {
                                            s.define_local("r".to_string(), idxv.clone());
                                        }
                                        let res = s.eval_expr(c);
                                        s.pop_scope();
                                        let cv = res.map_err(|e| {
                                            format!(
                                                "scenario '{}' `where` constraint for {key} failed: {e}",
                                                sc.name
                                            )
                                        })?;
                                        cv.as_bool().map_err(|_| {
                                            format!(
                                                "scenario '{}' `where` constraint for {key} must evaluate to Bool",
                                                sc.name
                                            )
                                        })?
                                    }
                                    None => true,
                                };
                                if ok {
                                    values.push(cand);
                                    break;
                                }
                            }
                        }
                    }
                    InputBindKind::Generator(g) => {
                        if is_range {
                            let gv = s.eval_generator_for_bind(bind.node.index.as_ref(), g)?;
                            match gv {
                                Value::List(xs) => values = xs,
                                other => values.push(other),
                            }
                        } else if bind.node.index.is_some() {
                            values.push(s.eval_generator_for_bind(bind.node.index.as_ref(), g)?);
                        } else {
                            values.push(s.eval_generator_for_bind(None, g)?);
                        }
                    }
                    InputBindKind::Coins { .. } => unreachable!(),
                }
            }

            if let Some(_idx_expr) = &bind.node.index {
                if is_range {
                    if leaf == "RoundUpdate" || leaf == "msg" {
                        let val = Value::List(values);
                        if let Some(ref p) = party {
                            if bind.node.target.len() >= 2 {
                                party_env
                                    .entry(p.clone())
                                    .or_default()
                                    .insert(leaf.clone(), val.clone());
                            }
                        }
                        party_inputs.push((key, val));
                    } else {
                        let map = grouped.entry(key.clone()).or_default();
                        let idxs = indices.unwrap_or_default();
                        for (i, idxv) in idxs.into_iter().enumerate() {
                            if let Some(v) = values.get(i) {
                                let ik = match &idxv {
                                    Value::Int(n) => n.to_string(),
                                    Value::Str(st) => st.clone(),
                                    other => other.to_display_string(),
                                };
                                map.insert(ik, v.clone());
                            }
                        }
                        if let (Some(p), Some(v)) = (&party, values.last()) {
                            if bind.node.target.len() >= 2 {
                                // Keep the individual candidate available to later constraints.
                                let mut pv_maps = party_env.clone();
                                pv_maps.entry(p.clone()).or_default().insert(leaf.clone(), v.clone());
                                party_env = pv_maps;
                            }
                        }
                    }
                } else {
                    let idxv = indices.and_then(|v| v.into_iter().next());
                    let val = values.into_iter().next().unwrap_or(Value::Unit);
                    let ik = idxv
                        .map(|v| match v {
                            Value::Int(n) => n.to_string(),
                            Value::Str(st) => st,
                            other => other.to_display_string(),
                        })
                        .unwrap_or_else(|| "0".to_string());
                    grouped.entry(key.clone()).or_default().insert(ik, val.clone());
                    if let (Some(p), true) = (&party, bind.node.target.len() >= 2) {
                        party_env
                            .entry(p.clone())
                            .or_default()
                            .insert(leaf.clone(), val);
                    }
                }
            } else {
                let val = values.into_iter().next().unwrap_or(Value::Unit);
                if let (Some(p), true) = (&party, bind.node.target.len() >= 2) {
                    party_env
                        .entry(p.clone())
                        .or_default()
                        .insert(leaf.clone(), val.clone());
                }
                party_inputs.push((key, val));
            }
        }
        for (key, map) in grouped {
            let leaf = key.rsplit('.').next().unwrap_or("");
            let val = if leaf == "RoundUpdate" || leaf == "msg" {
                let mut numeric: Option<Vec<(i128, Value)>> = Some(Vec::new());
                for (k, v) in &map {
                    if let Ok(n) = k.parse::<i128>() {
                        if let Some(vec) = numeric.as_mut() {
                            vec.push((n, v.clone()));
                        }
                    } else {
                        numeric = None;
                        break;
                    }
                }
                if let Some(mut vec) = numeric {
                    vec.sort_by_key(|(n, _)| *n);
                    Value::List(vec.into_iter().map(|(_, v)| v).collect())
                } else {
                    Value::Map(map)
                }
            } else {
                Value::Map(map)
            };
            if let Some((party, leaf)) = key.split_once('.') {
                party_env
                    .entry(party.to_string())
                    .or_default()
                    .insert(leaf.to_string(), val.clone());
            }
            party_inputs.push((key, val));
        }
        for (k, ov) in override_vals {
            party_inputs.push((k, ov));
        }
        let target_val = match &sc.target.node {
            Expr::Call { callee, using, args } if args.is_empty() => {
                let cv = s.eval_expr(callee)?;
                if let Value::ProtocolRef(pname) = cv {
                    let mut bound_using = BTreeMap::new();
                    for (k, vexpr) in using {
                        bound_using.insert(k.clone(), s.eval_expr(vexpr)?);
                    }
                    make_bound_protocol(&pname, BTreeMap::new(), bound_using)
                } else {
                    s.eval_expr(&sc.target)?
                }
            }
            _ => s.eval_expr(&sc.target)?,
        };
        let res = s.invoke_value(&target_val, Vec::new(), party_inputs, Vec::new())?;
        for st in &sc.steps {
            s.eval_stmt_cf(&st.node)
                .map_err(|e| format!("scenario '{}' step failed: {}", sc.name, e.into_error_string()))?;
        }
        for exp in &sc.expects {
            match &exp.node {
                Expr::Ident(name) if name == "no_abort" => {
                    if let Value::Map(m) = &res {
                        if let Some(Value::Str(msg)) = m.get("aborted") {
                            return Err(format!(
                                "scenario '{}' expect `no_abort` failed: aborted with `{msg}`",
                                sc.name
                            ));
                        }
                    }
                }
                Expr::Ident(name) if name == "no_nonce_reuse" => {
                    let mut seen: BTreeMap<String, String> = BTreeMap::new();
                    for (party, pv) in &s.party_views {
                        for (_label, coin) in &pv.coins {
                            if coin.is_empty() {
                                continue;
                            }
                            if let Some(prev_party) = seen.insert(coin.clone(), party.clone()) {
                                return Err(format!(
                                    "scenario '{}' expect `no_nonce_reuse` failed: coin `{coin}` reused by {prev_party} and {party}",
                                    sc.name
                                ));
                            }
                        }
                    }
                }
                Expr::Call { callee, args, .. }
                    if matches!(&callee.node, Expr::Ident(n) if n == "abort_on_replay") =>
                {
                    let party = args
                        .iter()
                        .find(|a| a.name.is_none())
                        .and_then(|a| match &a.value.node {
                            Expr::Ident(p) => Some(p.clone()),
                            Expr::Str(p) => Some(p.clone()),
                            _ => None,
                        })
                        .or_else(|| {
                            args.iter().find_map(|a| match (&a.name, &a.value.node) {
                                (Some(n), Expr::Ident(p)) if n == "party" => Some(p.clone()),
                                _ => None,
                            })
                        })
                        .ok_or_else(|| {
                            format!(
                                "scenario '{}': abort_on_replay expects a party name",
                                sc.name
                            )
                        })?;
                    let round = args
                        .iter()
                        .find(|a| a.name.as_deref() == Some("round"))
                        .map(|a| s.eval_expr(&a.value))
                        .transpose()?
                        .and_then(|v| v.as_i128().ok())
                        .map(|r| r as u64);
                    let aborted_party = s
                        .party_views
                        .get(&party)
                        .and_then(|pv| pv.aborted.clone());
                    let aborted_round = s.trace.iter().rev().find_map(|ev| {
                        if ev.kind == "abort"
                            && ev.party.as_deref() == Some(party.as_str())
                            && round.is_none_or(|r| ev.round == r)
                        {
                            Some(ev.round)
                        } else {
                            None
                        }
                    });
                    let matched = if round.is_some() {
                        aborted_round.is_some()
                    } else {
                        aborted_party.is_some() || aborted_round.is_some()
                    };
                    if !matched {
                        let want = round.map(|r| format!(" at round {r}")).unwrap_or_default();
                        return Err(format!(
                            "scenario '{}' expect `abort_on_replay({party}{want})` failed: no abort recorded",
                            sc.name
                        ));
                    }
                }
                _ => {
                    let value = s
                        .eval_expr(exp)
                        .map_err(|e| format!("scenario '{}' expect failed: {e}", sc.name))?;
                    match value {
                        Value::Bool(true) => {}
                        Value::Bool(false) => {
                            return Err(format!(
                                "scenario '{}' expect predicate evaluated to false",
                                sc.name
                            ));
                        }
                        other => {
                            return Err(format!(
                                "scenario '{}' expect predicate must evaluate to Bool, got {} ({})",
                                sc.name,
                                other.to_display_string(),
                                other.type_name()
                            ));
                        }
                    }
                }
            }
        }
        self.op_count += s.op_count;
        self.party_views.extend(s.party_views);
        self.trace.extend(s.trace);
        Ok(res)
    }

    // -----------------------------------------------------------------------
    // PRO-09: Scenario attack interception / corruption execution
    // -----------------------------------------------------------------------

    fn attack_party_arg(&self, expr: &Spanned<Expr>) -> Option<String> {
        match &expr.node {
            Expr::Ident(s) | Expr::Str(s) => Some(s.clone()),
            _ => None,
        }
    }

    fn attack_round_arg(&mut self, expr: &Spanned<Expr>) -> Result<Option<u64>, ControlFlow> {
        if let Expr::Int(n) = expr.node {
            return Ok(Some(n.max(0) as u64));
        }
        match self.eval_expr_cf(expr) {
            Ok(v) => Ok(v.as_i128().ok().map(|n| n.max(0) as u64)),
            Err(_) => Ok(None),
        }
    }

    fn matching_attack_handler(
        &mut self,
        trigger: &str,
        from: &str,
        to: &str,
        round: u64,
    ) -> Result<Option<(String, Option<String>, Vec<proofoven_syntax::AttackAction>)>, ControlFlow> {
        let attacks = self.active_attacks.clone();
        for atk in &attacks {
            for h in &atk.node.handlers {
                if h.trigger != trigger {
                    continue;
                }
                let mut matches = true;
                for arg in &h.args {
                    match arg.name.as_deref() {
                        Some("from") => {
                            if let Some(want) = self.attack_party_arg(&arg.value) {
                                if want != from {
                                    matches = false;
                                    break;
                                }
                            }
                        }
                        Some("to") => {
                            if let Some(want) = self.attack_party_arg(&arg.value) {
                                if want != to {
                                    matches = false;
                                    break;
                                }
                            }
                        }
                        Some("round") => {
                            if let Some(want) = self.attack_round_arg(&arg.value)? {
                                if want != round {
                                    matches = false;
                                    break;
                                }
                            }
                        }
                        _ => {}
                    }
                }
                if matches {
                    return Ok(Some((atk.node.name.clone(), h.capture.clone(), h.body.clone())));
                }
            }
        }
        Ok(None)
    }

    fn deliver_protocol_message(
        &mut self,
        msg: &AttackMessage,
        trace_kind: &str,
    ) -> Result<(), ControlFlow> {
        self.push_channel_msg(&msg.from, &msg.to, msg.value.clone());
        let from_pv = self
            .party_views
            .entry(msg.from.clone())
            .or_insert_with(|| PartyView::new(msg.from.clone()));
        from_pv
            .sent
            .push((self.current_round, msg.to.clone(), msg.value.to_display_string()));
        let to_pv = self
            .party_views
            .entry(msg.to.clone())
            .or_insert_with(|| PartyView::new(msg.to.clone()));
        to_pv
            .received
            .push((self.current_round, msg.from.clone(), msg.value.to_display_string()));
        self.record_trace(
            trace_kind,
            format!("{} -> {}: {}", msg.from, msg.to, msg.value),
        );
        Ok(())
    }

    fn deliver_pending_attack_deliveries(&mut self) -> Result<(), ControlFlow> {
        let round = self.current_round;
        let Some(msgs) = self.pending_attack_deliveries.remove(&round) else {
            return Ok(());
        };
        for msg in msgs {
            self.record_trace(
                "attack_inject",
                format!(
                    "injected replay from {} to {} at round {}",
                    msg.from, msg.to, round
                ),
            );
            self.deliver_protocol_message(&msg, "inject")?;
        }
        Ok(())
    }

    fn intercept_and_deliver_message(
        &mut self,
        trigger: &str,
        from: &str,
        to: &str,
        value: Value,
    ) -> Result<(), ControlFlow> {
        let orig = AttackMessage {
            from: from.to_string(),
            to: to.to_string(),
            value: value.clone(),
        };
        let Some((attack_name, capture, actions)) =
            self.matching_attack_handler(trigger, from, to, self.current_round)?
        else {
            return self.deliver_protocol_message(&orig, "send");
        };
        self.record_trace(
            "attack_intercept",
            format!(
                "attack `{attack_name}` intercepted {from} -> {to}: {value}"
            ),
        );
        self.push_scope();
        if let Some(cap) = capture.as_ref() {
            self.define_local(cap.clone(), value.clone());
        }
        let mut deliveries: Vec<AttackMessage> = Vec::new();
        let mut action_err: Option<ControlFlow> = None;
        for action in &actions {
            let res: Result<(), ControlFlow> = match action {
                proofoven_syntax::AttackAction::Forward { value: expr } => {
                    self.eval_expr_cf(expr).map(|v| {
                        deliveries.push(AttackMessage {
                            from: orig.from.clone(),
                            to: orig.to.clone(),
                            value: v,
                        });
                    })
                }
                proofoven_syntax::AttackAction::Drop { value: expr } => {
                    let drop_val = self.eval_expr_cf(expr).ok();
                    deliveries.retain(|m| {
                        if m.from != orig.from || m.to != orig.to {
                            return true;
                        }
                        match &drop_val {
                            Some(dv) => {
                                !values_equal(&m.value, dv)
                                    && !values_equal(&m.value, &orig.value)
                            }
                            None => !values_equal(&m.value, &orig.value),
                        }
                    });
                    Ok(())
                }
                proofoven_syntax::AttackAction::Inject { value: expr, args } => {
                    (|| -> Result<(), ControlFlow> {
                        let injected_val = self.eval_expr_cf(expr)?;
                        let mut target_to: Option<String> = None;
                        let mut target_round: u64 = self.current_round;
                        let mut target_from: Option<String> = None;
                        for arg in args {
                            match arg.name.as_deref() {
                                Some("to") | Some("into") => {
                                    if let Some(p) = self.attack_party_arg(&arg.value) {
                                        target_to = Some(p);
                                    } else if let Ok(v) = self.eval_expr_cf(&arg.value) {
                                        target_to = Some(v.to_display_string());
                                    }
                                }
                                Some("round") => {
                                    if let Some(r) = self.attack_round_arg(&arg.value)? {
                                        target_round = r;
                                    }
                                }
                                Some("from") => {
                                    target_from = self.attack_party_arg(&arg.value);
                                }
                                None => {
                                    if let Some(p) = self.attack_party_arg(&arg.value) {
                                        target_to.get_or_insert(p);
                                    }
                                }
                                _ => {}
                            }
                        }
                        let Some(to_party) = target_to else {
                            return Err(ControlFlow::Error(format!(
                                "attack `{attack_name}` inject missing target `to = <party>`"
                            )));
                        };
                        let msg = AttackMessage {
                            from: target_from.unwrap_or_else(|| orig.from.clone()),
                            to: to_party,
                            value: injected_val,
                        };
                        if target_round <= self.current_round {
                            deliveries.push(msg);
                        } else {
                            self.pending_attack_deliveries
                                .entry(target_round)
                                .or_default()
                                .push(msg);
                        }
                        Ok(())
                    })()
                }
                proofoven_syntax::AttackAction::Stmt(st) => {
                    self.eval_stmt_cf(&st.node).map(|_| ())
                }
            };
            if let Err(e) = res {
                action_err = Some(e);
                break;
            }
        }
        self.pop_scope();
        if let Some(e) = action_err {
            return Err(e);
        }
        for msg in deliveries {
            self.deliver_protocol_message(&msg, "send")?;
        }
        Ok(())
    }

    // -----------------------------------------------------------------------
    // PRO-15: Explicit FIFO channel queues for send / recv
    // -----------------------------------------------------------------------

    fn push_channel_msg(&mut self, from: &str, to: &str, val: Value) {
        let msg_id = self.next_channel_msg_id;
        self.next_channel_msg_id += 1;
        self.channel_queues
            .entry((from.to_string(), to.to_string()))
            .or_default()
            .push_back(val.clone());
        self.channel_queue_ids
            .entry((from.to_string(), to.to_string()))
            .or_default()
            .push_back(msg_id);
        self.named_channel_queues
            .entry(to.to_string())
            .or_default()
            .push_back(val);
        self.named_channel_queue_ids
            .entry(to.to_string())
            .or_default()
            .push_back(msg_id);
    }

    fn pop_channel_pair(&mut self, from: &str, to: &str) -> Option<Value> {
        let key = (from.to_string(), to.to_string());
        let vals = self.channel_queues.get_mut(&key)?;
        let ids = self.channel_queue_ids.get_mut(&key)?;
        while let (Some(v), Some(id)) = (vals.pop_front(), ids.pop_front()) {
            if self.consumed_channel_msgs.insert(id) {
                return Some(v);
            }
        }
        None
    }

    fn pop_named_channel(&mut self, channel: &str) -> Option<Value> {
        let vals = self.named_channel_queues.get_mut(channel)?;
        let ids = self.named_channel_queue_ids.get_mut(channel)?;
        while let (Some(v), Some(id)) = (vals.pop_front(), ids.pop_front()) {
            if self.consumed_channel_msgs.insert(id) {
                return Some(v);
            }
        }
        None
    }

    fn try_recv_from_channel_name(&mut self, name: &str) -> Option<Value> {
        if let Some(cur_party) = self.current_party.clone() {
            if let Some(v) = self.pop_channel_pair(name, &cur_party) {
                return Some(v);
            }
        }
        self.pop_named_channel(name)
    }

    fn try_recv_from_channel(&mut self, source: &Spanned<Expr>) -> Option<Value> {
        match &source.node {
            Expr::Ident(name) => self.try_recv_from_channel_name(name),
            Expr::Str(name) => self.try_recv_from_channel_name(name),
            Expr::Tuple(elems) if elems.is_empty() => {
                let cur_party = self.current_party.clone()?;
                self.pop_named_channel(&cur_party)
            }
            Expr::Tuple(elems) if elems.len() == 2 => {
                let from = match &elems[0].node {
                    Expr::Ident(s) | Expr::Str(s) => s.as_str(),
                    _ => return None,
                };
                let to = match &elems[1].node {
                    Expr::Ident(s) | Expr::Str(s) => s.as_str(),
                    _ => return None,
                };
                self.pop_channel_pair(from, to)
            }
            _ => None,
        }
    }

    // -----------------------------------------------------------------------
    // PRO-13: Executable TopDecl::Functionality runtime
    // -----------------------------------------------------------------------

    fn register_func_deliver_tags(&mut self, stmts: &[Spanned<Stmt>]) {
        for st in stmts {
            match &st.node {
                Stmt::Deliver { msg, .. } => {
                    if let Expr::Call { callee, .. } = &msg.node {
                        if let Expr::Ident(cname) = &callee.node {
                            if self.lookup_var(cname).is_none() {
                                self.define_local(
                                    cname.clone(),
                                    Value::BuiltinFn(format!("tag:{cname}")),
                                );
                            }
                        }
                    }
                }
                Stmt::If {
                    then_branch,
                    else_branch,
                    ..
                } => {
                    self.register_func_deliver_tags(then_branch);
                    if let Some(eb) = else_branch {
                        self.register_func_deliver_tags(eb);
                    }
                }
                Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                    self.register_func_deliver_tags(body);
                }
                Stmt::Match { arms, .. } => {
                    for (_, arm_body) in arms {
                        self.register_func_deliver_tags(arm_body);
                    }
                }
                _ => {}
            }
        }
    }

    fn create_functionality_instance_id(
        &mut self,
        fkey: &str,
        pos_args: &[Value],
        named_args: &[(String, Value)],
    ) -> Result<u64, String> {
        let def = self
            .functionalities
            .get(fkey)
            .cloned()
            .ok_or_else(|| format!("undefined functionality: {fkey}"))?;

        self.push_frame();
        if let Some(env) = &def.env {
            for (k, v) in env {
                self.define_local(k.clone(), v.clone());
            }
        }

        let init_res = (|| -> Result<FunctionalityInstance, String> {
            let mut param_map = BTreeMap::new();
            for (i, p) in def.params.iter().enumerate() {
                let val_opt = if let Some(v) = pos_args.get(i) {
                    Some(v.clone())
                } else if let Some((_, v)) = named_args.iter().find(|(k, _)| k == &p.name) {
                    Some(v.clone())
                } else if let Some(d) = &p.default {
                    Some(self.eval_expr_cf(d).map_err(|e| e.into_error_string())?)
                } else if p.is_secparam {
                    Some(Value::Int(128))
                } else {
                    None
                };
                if let Some(v) = val_opt {
                    let coerced = coerce_for_type_expr(v, p.ty.as_ref(), self)?;
                    self.define_local(p.name.clone(), coerced.clone());
                    param_map.insert(p.name.clone(), coerced);
                }
            }
            for (k, v) in named_args {
                if !k.contains('.') && !param_map.contains_key(k) {
                    self.define_local(k.clone(), v.clone());
                    param_map.insert(k.clone(), v.clone());
                }
            }

            let mut state_map = BTreeMap::new();
            for (sname, sexpr) in &def.state {
                let v = self
                    .eval_expr_cf(sexpr)
                    .map_err(|e| e.into_error_string())?;
                self.define_local(sname.clone(), v.clone());
                state_map.insert(sname.clone(), v);
            }
            for ps in &def.body {
                if let ProtoStmt::State(inits) = &ps.node {
                    for (sname, sexpr) in inits {
                        let v = self
                            .eval_expr_cf(sexpr)
                            .map_err(|e| e.into_error_string())?;
                        self.define_local(sname.clone(), v.clone());
                        state_map.insert(sname.clone(), v);
                    }
                }
            }

            Ok(FunctionalityInstance {
                def_key: fkey.to_string(),
                state: state_map,
                leakage: Vec::new(),
                delivered: BTreeMap::new(),
                params: param_map,
            })
        })();

        self.pop_frame();
        let inst = init_res?;
        let id = self.next_func_instance_id;
        self.next_func_instance_id += 1;
        self.func_instances.insert(id, inst);
        Ok(id)
    }

    fn init_functionality_instance(
        &mut self,
        fkey: &str,
        pos_args: &[Value],
        named_args: &[(String, Value)],
    ) -> Result<Value, String> {
        let display_name = self
            .functionalities
            .get(fkey)
            .map(|d| d.display_name.clone())
            .ok_or_else(|| format!("undefined functionality: {fkey}"))?;
        let id = self.create_functionality_instance_id(fkey, pos_args, named_args)?;
        Ok(make_functionality_instance_value(&display_name, fkey, id))
    }

    fn get_or_create_default_func_instance(&mut self, fkey: &str) -> Result<u64, String> {
        if let Some(&id) = self.default_func_instances.get(fkey) {
            if self.func_instances.contains_key(&id) {
                return Ok(id);
            }
        }
        let id = self.create_functionality_instance_id(fkey, &[], &[])?;
        self.default_func_instances.insert(fkey.to_string(), id);
        Ok(id)
    }

    fn exec_functionality_input(
        &mut self,
        inst_id: u64,
        pos_args: &[Value],
        named_args: &[(String, Value)],
    ) -> Result<Value, String> {
        let party = if let Some(v) = pos_args.first() {
            match v {
                Value::Str(s) => s.clone(),
                other => other.to_display_string(),
            }
        } else if let Some((_, v)) = named_args.iter().find(|(k, _)| k == "party") {
            match v {
                Value::Str(s) => s.clone(),
                other => other.to_display_string(),
            }
        } else {
            return Err("functionality.input(party, msg) expects 2 arguments".to_string());
        };
        let msg = if let Some(v) = pos_args.get(1) {
            v.clone()
        } else if let Some((_, v)) = named_args.iter().find(|(k, _)| k == "msg") {
            v.clone()
        } else {
            return Err("functionality.input(party, msg) expects 2 arguments".to_string());
        };

        let (step_matched, step_delivered, step_leakage, state_snap, all_delivered, all_leakage) =
            self.dispatch_functionality_input(inst_id, &party, msg)?;

        let mut step_out_vals: Vec<Value> = Vec::new();
        for outs in step_delivered.values() {
            step_out_vals.extend(outs.iter().cloned());
        }
        let step_output = match step_out_vals.len() {
            0 => Value::Unit,
            1 => step_out_vals.into_iter().next().unwrap(),
            _ => Value::List(step_out_vals),
        };

        let mut res = BTreeMap::new();
        res.insert("matched".to_string(), Value::Bool(step_matched));
        res.insert("output".to_string(), step_output);
        res.insert(
            "delivered".to_string(),
            Value::Map(collapse_delivered_map(&step_delivered)),
        );
        res.insert(
            "all_delivered".to_string(),
            Value::Map(collapse_delivered_map(&all_delivered)),
        );
        res.insert("leakage".to_string(), Value::List(step_leakage));
        res.insert("leakage_log".to_string(), Value::List(all_leakage));
        res.insert("state".to_string(), Value::Map(state_snap));
        Ok(Value::Map(res))
    }

    fn dispatch_functionality_input(
        &mut self,
        inst_id: u64,
        party: &str,
        msg: Value,
    ) -> Result<
        (
            bool,
            BTreeMap<String, Vec<Value>>,
            Vec<Value>,
            BTreeMap<String, Value>,
            BTreeMap<String, Vec<Value>>,
            Vec<Value>,
        ),
        String,
    > {
        let mut inst = self
            .func_instances
            .get(&inst_id)
            .cloned()
            .ok_or_else(|| format!("unknown functionality instance {inst_id}"))?;
        let def = self
            .functionalities
            .get(&inst.def_key)
            .cloned()
            .ok_or_else(|| format!("undefined functionality: {}", inst.def_key))?;

        let state_keys: Vec<String> = inst.state.keys().cloned().collect();
        let mut matched = false;
        let mut step_delivered: BTreeMap<String, Vec<Value>> = BTreeMap::new();
        let mut step_leakage: Vec<Value> = Vec::new();

        for ps in &def.body {
            let ProtoStmt::OnHandler {
                trigger,
                args,
                guard,
                body,
            } = &ps.node
            else {
                continue;
            };
            if trigger != "input" && trigger != "recv" {
                continue;
            }
            let mut bindings = BTreeMap::new();
            if args.is_empty() {
                continue;
            }
            // Match party specifier (`args[0]`)
            let party_ok = match &args[0].node {
                Expr::Ident(p) if p == "_" => true,
                Expr::Ident(p) if p == party => true,
                Expr::Str(p) if p == party => true,
                Expr::Ident(p)
                    if !def.parties.iter().any(|dp| dp == p)
                        && p.chars().next().is_some_and(|c| c.is_lowercase()) =>
                {
                    bindings.insert(p.clone(), Value::Str(party.to_string()));
                    true
                }
                _ => false,
            };
            if !party_ok {
                continue;
            }
            // Match message pattern (`args[1]`, if present)
            if let Some(pat_expr) = args.get(1) {
                if !match_func_pattern(&pat_expr.node, &msg, &mut bindings) {
                    continue;
                }
            }

            // Evaluate guard and body in an isolated frame containing env + params + state + bindings
            self.push_frame();
            if let Some(env) = &def.env {
                for (k, v) in env {
                    self.define_local(k.clone(), v.clone());
                }
            }
            for (k, v) in &inst.params {
                self.define_local(k.clone(), v.clone());
            }
            for (k, v) in &inst.state {
                self.define_local(k.clone(), v.clone());
            }
            for (k, v) in &bindings {
                self.define_local(k.clone(), v.clone());
            }

            if let Some(g) = guard {
                let g_res = self
                    .eval_expr_cf(g)
                    .and_then(|v| v.as_bool().map_err(ControlFlow::Error));
                match g_res {
                    Ok(true) => {}
                    Ok(false) => {
                        self.pop_frame();
                        continue;
                    }
                    Err(cf) => {
                        self.pop_frame();
                        return Err(cf.into_error_string());
                    }
                }
            }

            let prev_leak = self.active_func_leakage.replace(Vec::new());
            let prev_deliv = self.active_func_delivered.replace(BTreeMap::new());
            let prev_party = self.current_party.replace(party.to_string());

            let exec_res = self.eval_block_cf(body);

            self.current_party = prev_party;
            let got_leak = self
                .active_func_leakage
                .take()
                .unwrap_or_default();
            let got_deliv = self
                .active_func_delivered
                .take()
                .unwrap_or_default();
            self.active_func_leakage = prev_leak;
            self.active_func_delivered = prev_deliv;

            // Sync updated state variables back before popping frame
            if exec_res.is_ok() {
                if let Some(frame) = self.scopes.last() {
                    for sk in &state_keys {
                        if let Some(val) = frame.get(sk) {
                            inst.state.insert(sk.clone(), val.clone());
                        }
                    }
                }
            }
            self.pop_frame();

            if let Err(cf) = exec_res {
                return Err(cf.into_error_string());
            }

            matched = true;
            step_leakage = got_leak;
            step_delivered = got_deliv;
            inst.leakage.extend(step_leakage.iter().cloned());
            for (q, outs) in &step_delivered {
                inst.delivered
                    .entry(q.clone())
                    .or_default()
                    .extend(outs.iter().cloned());
            }
            break;
        }

        let state_snap = inst.state.clone();
        let all_delivered = inst.delivered.clone();
        let all_leakage = inst.leakage.clone();
        self.func_instances.insert(inst_id, inst);
        Ok((
            matched,
            step_delivered,
            step_leakage,
            state_snap,
            all_delivered,
            all_leakage,
        ))
    }

    fn exec_functionality_call(
        &mut self,
        fkey: &str,
        pos_args: Vec<Value>,
        named_args: Vec<(String, Value)>,
    ) -> Result<Value, String> {
        let config_named: Vec<(String, Value)> = named_args
            .iter()
            .filter(|(k, _)| !k.contains('.'))
            .cloned()
            .collect();
        let id = self.create_functionality_instance_id(fkey, &pos_args, &config_named)?;
        self.exec_functionality_instance_named_inputs(id, named_args)
    }

    fn exec_functionality_instance_named_inputs(
        &mut self,
        inst_id: u64,
        named_args: Vec<(String, Value)>,
    ) -> Result<Value, String> {
        let inst_meta = self
            .func_instances
            .get(&inst_id)
            .cloned()
            .ok_or_else(|| format!("unknown functionality instance {inst_id}"))?;
        let def = self
            .functionalities
            .get(&inst_meta.def_key)
            .cloned()
            .ok_or_else(|| format!("undefined functionality: {}", inst_meta.def_key))?;

        let prev_views = std::mem::take(&mut self.party_views);
        for p in &def.parties {
            self.party_views
                .entry(p.clone())
                .or_insert_with(|| PartyView::new(p));
        }

        let dispatch_res = (|| -> Result<(), String> {
            for (k, v) in &named_args {
                let Some((party, input_name)) = k.split_once('.') else {
                    continue;
                };
                let pv = self
                    .party_views
                    .entry(party.to_string())
                    .or_insert_with(|| PartyView::new(party));
                pv.inputs.insert(input_name.to_string(), v.to_display_string());

                let ctor_arity = find_handler_ctor_arity(&def.body, party, input_name);
                let is_round_batch = input_name == "RoundUpdate" && matches!(v, Value::List(_));

                if is_round_batch {
                    if let Value::List(items) = v {
                        for elem in items {
                            let msg = build_func_input_msg(input_name, elem.clone(), ctor_arity);
                            self.dispatch_functionality_input(inst_id, party, msg)?;
                        }
                    }
                } else {
                    let msg = build_func_input_msg(input_name, v.clone(), ctor_arity);
                    self.dispatch_functionality_input(inst_id, party, msg)?;
                }
            }
            Ok(())
        })();

        let local_views = std::mem::replace(&mut self.party_views, prev_views);
        for (p, pv) in &local_views {
            self.party_views.insert(p.clone(), pv.clone());
        }
        dispatch_res?;

        let final_inst = self
            .func_instances
            .get(&inst_id)
            .cloned()
            .ok_or_else(|| format!("unknown functionality instance {inst_id}"))?;

        let collapsed_delivered = collapse_delivered_map(&final_inst.delivered);
        let mut res = BTreeMap::new();
        res.insert("aborted".to_string(), Value::Unit);
        let mut views_map = BTreeMap::new();
        let mut all_parties: BTreeSet<String> = def.parties.iter().cloned().collect();
        for p in local_views.keys() {
            all_parties.insert(p.clone());
        }
        for p in final_inst.delivered.keys() {
            all_parties.insert(p.clone());
        }
        for party in all_parties {
            let pv = local_views
                .get(&party)
                .cloned()
                .unwrap_or_else(|| PartyView::new(&party));
            let mut pmap = BTreeMap::new();
            let out_val = collapsed_delivered
                .get(&party)
                .cloned()
                .unwrap_or(Value::Unit);
            pmap.insert("output".to_string(), out_val);
            pmap.insert("view".to_string(), Value::PartyViewVal(pv.clone()));
            res.insert(party.clone(), Value::Map(pmap));
            views_map.insert(party, Value::PartyViewVal(pv));
        }
        res.insert("views".to_string(), Value::Map(views_map));
        res.insert("delivered".to_string(), Value::Map(collapsed_delivered));
        res.insert("leakage".to_string(), Value::List(final_inst.leakage));
        res.insert("state".to_string(), Value::Map(final_inst.state));
        Ok(Value::Map(res))
    }

    // -----------------------------------------------------------------------
    // Slice 4: Generic Functor Scheme Instantiation (e.g. HybridPKE(K, D))
    // -----------------------------------------------------------------------

    fn instantiate_functor_scheme(
        &mut self,
        functor_key: &str,
        display_name: &str,
        pos_args: Vec<Value>,
        named_args: Vec<(String, Value)>,
    ) -> Result<Value, String> {
        let (params, body) = self
            .scheme_functors
            .get(functor_key)
            .cloned()
            .ok_or_else(|| format!("unknown functor scheme: {display_name}"))?;
        let parent_siblings = self
            .scheme_functor_siblings
            .get(functor_key)
            .cloned()
            .unwrap_or_default();

        let total_args = pos_args.len() + named_args.len();
        if total_args != params.len() {
            return Err(format!(
                "functor scheme '{display_name}' expects {} scheme argument(s), got {total_args}",
                params.len()
            ));
        }

        let mut seen_named: BTreeSet<&str> = BTreeSet::new();
        for (k, _) in &named_args {
            if !params.iter().any(|p| p.name == *k) {
                return Err(format!(
                    "functor scheme '{display_name}': unknown named argument '{k}'"
                ));
            }
            if !seen_named.insert(k.as_str()) {
                return Err(format!(
                    "functor scheme '{display_name}': duplicate named argument '{k}'"
                ));
            }
        }

        let mut bound_args: Vec<(String, Value)> = Vec::with_capacity(params.len());
        for (i, p) in params.iter().enumerate() {
            let pos_v = pos_args.get(i);
            let named_v = named_args.iter().find(|(k, _)| k == &p.name).map(|(_, v)| v);
            if pos_v.is_some() && named_v.is_some() {
                return Err(format!(
                    "functor scheme '{display_name}': duplicate argument for parameter '{}'",
                    p.name
                ));
            }
            let arg_val = pos_v
                .or(named_v)
                .cloned()
                .ok_or_else(|| {
                    format!(
                        "functor scheme '{display_name}': missing argument for parameter '{}'",
                        p.name
                    )
                })?;
            if !matches!(arg_val, Value::Map(_)) {
                return Err(format!(
                    "functor scheme '{display_name}' parameter '{}' expects a scheme or primitive namespace, got {}",
                    p.name,
                    arg_val.type_name()
                ));
            }
            bound_args.push((p.name.clone(), arg_val));
        }

        let inst_id = self.next_functor_inst_id;
        self.next_functor_inst_id += 1;
        let inst_ns_name = format!("{display_name}__inst_{inst_id}");
        let inst_ctx = NamespaceCtx {
            module_path: Vec::new(),
            scheme: Some(inst_ns_name.clone()),
        };
        let inst_siblings =
            collect_namespace_siblings(&inst_ctx, &params, &body, &parent_siblings);

        // Temporarily switch to root scope (`scopes[0]`) so all mangled parameter bindings,
        // constants, and methods persist in root scope for both AST and VM execution even when
        // instantiation happens inside a function or test frame.
        let saved_scopes = self.scopes.split_off(1);
        let saved_frame_bases = std::mem::replace(&mut self.frame_bases, vec![0]);

        let inst_result = (|| -> Result<Value, String> {
            let mut ns_builders: BTreeMap<String, NamespaceBuilder> = BTreeMap::new();
            ns_builders.insert(inst_ns_name.clone(), NamespaceBuilder::scheme(display_name));

            for (pname, pval) in bound_args {
                let pkey = inst_ctx.key_for(&pname);
                self.define_local(pkey, pval.clone());
                if let Some(b) = ns_builders.get_mut(&inst_ns_name) {
                    b.insert_const(&pname, pval);
                }
            }

            self.register_decls_in_ctx(
                &body,
                &inst_ctx,
                &inst_siblings,
                Some(&inst_ns_name),
                &mut ns_builders,
            );
            self.sync_namespace_builder(&inst_ns_name, &ns_builders);

            for item in &body {
                self.eval_top_decl_in_ctx(
                    &item.node,
                    &inst_ctx,
                    &inst_siblings,
                    Some(&inst_ns_name),
                    &mut ns_builders,
                )
                .map_err(|cf| cf.into_error_string())?;
            }
            self.sync_namespace_builder(&inst_ns_name, &ns_builders);

            let mut snap = ns_builders
                .remove(&inst_ns_name)
                .map(NamespaceBuilder::build)
                .unwrap_or_default();
            snap.insert("__instantiated".to_string(), Value::Bool(true));
            Ok(Value::Map(snap))
        })();

        self.scopes.extend(saved_scopes);
        self.frame_bases = saved_frame_bases;
        inst_result
    }
}

fn is_scheme_kind_type_eval(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named { path, args } if args.is_empty() && path.len() == 1 => {
            proofoven_syntax::keywords::is_scheme_kind(&path[0])
                || matches!(path[0].as_str(), "Aead" | "AEAD")
        }
        _ => false,
    }
}

fn is_functor_scheme_params_eval(params: &[Param]) -> bool {
    !params.is_empty()
        && params
            .iter()
            .all(|p| !p.is_secparam && p.ty.as_ref().is_some_and(is_scheme_kind_type_eval))
}

fn make_functionality_value(name: &str, key: &str, parties: &[String]) -> Value {
    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("Functionality".to_string()));
    m.insert("__name".to_string(), Value::Str(name.to_string()));
    m.insert("__key".to_string(), Value::Str(key.to_string()));
    m.insert(
        "init".to_string(),
        Value::BuiltinFn(format!("func_init:{key}")),
    );
    m.insert(
        "input".to_string(),
        Value::BuiltinFn(format!("func_direct_input:{key}")),
    );
    m.insert(
        "parties".to_string(),
        Value::List(parties.iter().map(|p| Value::Str(p.clone())).collect()),
    );
    Value::Map(m)
}

fn make_functionality_instance_value(name: &str, key: &str, id: u64) -> Value {
    let mut m = BTreeMap::new();
    m.insert(
        "__type".to_string(),
        Value::Str("FunctionalityInstance".to_string()),
    );
    m.insert("__name".to_string(), Value::Str(name.to_string()));
    m.insert("__key".to_string(), Value::Str(key.to_string()));
    m.insert("__id".to_string(), Value::Int(id as i128));
    m.insert(
        "input".to_string(),
        Value::BuiltinFn(format!("func_inst_input:{id}")),
    );
    m.insert(
        "state".to_string(),
        Value::BuiltinFn(format!("func_inst_state:{id}")),
    );
    m.insert(
        "leakage".to_string(),
        Value::BuiltinFn(format!("func_inst_leakage:{id}")),
    );
    m.insert(
        "leakage_log".to_string(),
        Value::BuiltinFn(format!("func_inst_leakage:{id}")),
    );
    m.insert(
        "delivered".to_string(),
        Value::BuiltinFn(format!("func_inst_delivered:{id}")),
    );
    m.insert(
        "snapshot".to_string(),
        Value::BuiltinFn(format!("func_inst_snapshot:{id}")),
    );
    Value::Map(m)
}

fn collapse_delivered_map(delivered: &BTreeMap<String, Vec<Value>>) -> BTreeMap<String, Value> {
    let mut out = BTreeMap::new();
    for (party, vals) in delivered {
        let v = match vals.len() {
            0 => Value::Unit,
            1 => vals[0].clone(),
            _ => Value::List(vals.clone()),
        };
        out.insert(party.clone(), v);
    }
    out
}

fn match_func_pattern(pat: &Expr, val: &Value, bindings: &mut BTreeMap<String, Value>) -> bool {
    match pat {
        Expr::Call { callee, args, .. } => {
            let Expr::Ident(cname) = &callee.node else {
                return false;
            };
            let Value::Map(m) = val else {
                return false;
            };
            let is_var = matches!(m.get("__type"), Some(Value::Str(t)) if t == "Variant");
            let name_ok = matches!(m.get("__name"), Some(Value::Str(n)) if n == cname);
            if !is_var || !name_ok {
                return false;
            }
            let Some(Value::List(vargs)) = m.get("args") else {
                return false;
            };
            if vargs.len() != args.len() {
                return false;
            }
            for (pa, va) in args.iter().zip(vargs.iter()) {
                if !match_func_pattern(&pa.value.node, va, bindings) {
                    return false;
                }
            }
            true
        }
        Expr::Tuple(pats) => {
            let elems = match val {
                Value::Tuple(xs) | Value::List(xs) => xs,
                _ => return false,
            };
            if elems.len() != pats.len() {
                return false;
            }
            for (p, v) in pats.iter().zip(elems.iter()) {
                if !match_func_pattern(&p.node, v, bindings) {
                    return false;
                }
            }
            true
        }
        Expr::Ident(name) => {
            if name == "_" {
                return true;
            }
            if let Value::Map(m) = val {
                if matches!(m.get("__type"), Some(Value::Str(t)) if t == "Variant")
                    && matches!(m.get("__name"), Some(Value::Str(n)) if n == name)
                    && matches!(m.get("args"), Some(Value::List(xs)) if xs.is_empty())
                {
                    return true;
                }
            }
            bindings.insert(name.clone(), val.clone());
            true
        }
        Expr::Int(n) => matches!(val, Value::Int(v) if v == n),
        Expr::Str(s) => matches!(val, Value::Str(v) if v == s),
        Expr::Bool(b) => matches!(val, Value::Bool(v) if v == b),
        _ => false,
    }
}

fn find_handler_ctor_arity(
    body: &[Spanned<ProtoStmt>],
    party: &str,
    ctor_name: &str,
) -> Option<usize> {
    for ps in body {
        if let ProtoStmt::OnHandler { trigger, args, .. } = &ps.node {
            if trigger != "input" && trigger != "recv" {
                continue;
            }
            let party_matches = match args.first().map(|a| &a.node) {
                Some(Expr::Ident(p)) => p == party || p == "_",
                Some(Expr::Str(p)) => p == party,
                _ => false,
            };
            if !party_matches {
                continue;
            }
            if let Some(pat) = args.get(1) {
                match &pat.node {
                    Expr::Call {
                        callee,
                        args: pargs,
                        ..
                    } => {
                        if matches!(&callee.node, Expr::Ident(c) if c == ctor_name) {
                            return Some(pargs.len());
                        }
                    }
                    Expr::Ident(c) if c == ctor_name => {
                        return Some(0);
                    }
                    _ => {}
                }
            }
        }
    }
    None
}

fn build_func_input_msg(input_name: &str, val: Value, ctor_arity: Option<usize>) -> Value {
    match ctor_arity {
        Some(0) => make_enum_variant("Msg", input_name, Vec::new()),
        Some(1) => make_enum_variant("Msg", input_name, vec![val]),
        Some(n) => match val {
            Value::Tuple(xs) if xs.len() == n => make_enum_variant("Msg", input_name, xs),
            other => make_enum_variant("Msg", input_name, vec![other]),
        },
        None => val,
    }
}

fn collect_func_pattern_vars(expr: &Expr, out: &mut HashSet<String>) {
    match expr {
        Expr::Call { args, .. } => {
            for a in args {
                collect_func_pattern_vars(&a.value.node, out);
            }
        }
        Expr::Tuple(xs) => {
            for x in xs {
                collect_func_pattern_vars(&x.node, out);
            }
        }
        Expr::Ident(name) if name != "_" => {
            out.insert(name.clone());
        }
        _ => {}
    }
}

fn rewrite_func_proto_stmts(
    stmts: &mut [Spanned<ProtoStmt>],
    siblings: &BTreeMap<String, String>,
    shadowed: &mut HashSet<String>,
) {
    for ps in stmts {
        match &mut ps.node {
            ProtoStmt::State(inits) => {
                for (name, expr) in inits {
                    rewrite_expr(expr, siblings, shadowed);
                    shadowed.insert(name.clone());
                }
            }
            ProtoStmt::OnHandler {
                args, guard, body, ..
            } => {
                let mut inner = shadowed.clone();
                for a in args.iter().skip(1) {
                    collect_func_pattern_vars(&a.node, &mut inner);
                }
                if let Some(g) = guard {
                    rewrite_expr(g, siblings, &inner);
                }
                rewrite_stmts(body, siblings, &mut inner);
            }
            _ => {
                let mut single = [ps.clone()];
                rewrite_proto_stmts(&mut single, siblings, shadowed);
                *ps = single.into_iter().next().unwrap();
            }
        }
    }
}

#[derive(Debug, Clone, Default)]
struct NamespaceCtx {
    module_path: Vec<String>,
    scheme: Option<String>,
}

impl NamespaceCtx {
    fn is_top_level(&self) -> bool {
        self.module_path.is_empty() && self.scheme.is_none()
    }

    fn key_for(&self, member: &str) -> String {
        if self.is_top_level() {
            member.to_string()
        } else {
            QualifiedName::new(self.module_path.clone(), self.scheme.clone(), member)
                .internal_name()
        }
    }

    fn enter_module(&self, name: &str) -> Self {
        let mut path = self.module_path.clone();
        if let Some(s) = &self.scheme {
            path.push(s.clone());
        }
        path.push(name.to_string());
        Self {
            module_path: path,
            scheme: None,
        }
    }

    fn enter_scheme(&self, name: &str) -> Self {
        let mut path = self.module_path.clone();
        if let Some(s) = &self.scheme {
            path.push(s.clone());
        }
        Self {
            module_path: path,
            scheme: Some(name.to_string()),
        }
    }
}

fn collect_namespace_siblings(
    ctx: &NamespaceCtx,
    params: &[Param],
    body: &[Spanned<TopDecl>],
    parent_siblings: &BTreeMap<String, String>,
) -> BTreeMap<String, String> {
    let mut siblings = parent_siblings.clone();
    for p in params {
        siblings.insert(p.name.clone(), ctx.key_for(&p.name));
    }
    for item in body {
        let member_name = match &item.node {
            TopDecl::Fn { name, .. }
            | TopDecl::Protocol { name, .. }
            | TopDecl::Functionality { name, .. }
            | TopDecl::SBox { name, .. }
            | TopDecl::Struct { name, .. }
            | TopDecl::Enum { name, .. }
            | TopDecl::ZkTx { name, .. }
            | TopDecl::Stub { name, .. }
            | TopDecl::Const { name, .. }
            | TopDecl::SecParam { name, .. }
            | TopDecl::TypeAlias { name, .. }
            | TopDecl::Algebra { name, .. }
            | TopDecl::SchemeAlias { name, .. }
            | TopDecl::Module { name, .. }
            | TopDecl::Scheme { name, .. } => Some(name.as_str()),
            _ => None,
        };
        if let Some(name) = member_name {
            siblings.insert(name.to_string(), ctx.key_for(name));
        }
    }
    siblings
}

fn format_type_expr(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::Named { path, args } => {
            let base = path
                .iter()
                .map(|seg| display_from_any_internal(seg))
                .collect::<Vec<_>>()
                .join(".");
            if args.is_empty() {
                base
            } else {
                format!("{base}(...)")
            }
        }
        TypeExpr::Bits(Some(_)) => "Bits(...)".to_string(),
        TypeExpr::Bits(None) => "Bits(*)".to_string(),
        TypeExpr::Word(_) => "Word(...)".to_string(),
        TypeExpr::Array { elem, len } => {
            let e = format_type_expr(elem);
            if len.is_some() {
                format!("{e}[...]")
            } else {
                format!("{e}[*]")
            }
        }
        TypeExpr::Tuple(xs) => {
            let inner: Vec<String> = xs.iter().map(format_type_expr).collect();
            format!("({})", inner.join(", "))
        }
        TypeExpr::Fn { params, ret } => {
            let ps: Vec<String> = params.iter().map(format_type_expr).collect();
            format!("({}) -> {}", ps.join(", "), format_type_expr(ret))
        }
        TypeExpr::Circuit { input, output } => {
            format!("Circuit({} -> {})", format_type_expr(input), format_type_expr(output))
        }
        TypeExpr::Share { inner, .. } => format!("Share({})", format_type_expr(inner)),
    }
}

fn rewrite_type_expr(ty: &mut TypeExpr, siblings: &BTreeMap<String, String>) {
    let empty = HashSet::new();
    match ty {
        TypeExpr::Named { path, args } => {
            if path.len() == 1 {
                if let Some(mangled) = siblings.get(&path[0]) {
                    path[0] = mangled.clone();
                } else if let Some(prefix) = path[0]
                    .strip_prefix("Z_")
                    .map(|s| ("Z_", s))
                    .or_else(|| path[0].strip_prefix("F_").map(|s| ("F_", s)))
                {
                    if let Some(mangled) = siblings.get(prefix.1) {
                        path[0] = format!("{}{}", prefix.0, mangled);
                    }
                }
            }
            for arg in args {
                rewrite_type_arg(arg, siblings);
            }
        }
        TypeExpr::Bits(Some(e)) => rewrite_expr(e, siblings, &empty),
        TypeExpr::Bits(None) => {}
        TypeExpr::Word(e) => rewrite_expr(e, siblings, &empty),
        TypeExpr::Array { elem, len } => {
            rewrite_type_expr(elem, siblings);
            if let Some(l) = len {
                rewrite_expr(l, siblings, &empty);
            }
        }
        TypeExpr::Tuple(xs) => {
            for x in xs {
                rewrite_type_expr(x, siblings);
            }
        }
        TypeExpr::Fn { params, ret } => {
            for p in params {
                rewrite_type_expr(p, siblings);
            }
            rewrite_type_expr(ret, siblings);
        }
        TypeExpr::Circuit { input, output } => {
            rewrite_type_expr(input, siblings);
            rewrite_type_expr(output, siblings);
        }
        TypeExpr::Share { inner, threshold } => {
            rewrite_type_expr(inner, siblings);
            rewrite_expr(threshold, siblings, &empty);
        }
    }
}

fn rewrite_type_arg(arg: &mut TypeArg, siblings: &BTreeMap<String, String>) {
    let empty = HashSet::new();
    match arg {
        TypeArg::Type(t) => rewrite_type_expr(t, siblings),
        TypeArg::Expr(e) => rewrite_expr(e, siblings, &empty),
        TypeArg::Named { value, .. } => rewrite_type_arg(value, siblings),
        TypeArg::Star => {}
    }
}

fn rewrite_param(
    param: &mut Param,
    siblings: &BTreeMap<String, String>,
    shadowed: &mut HashSet<String>,
) {
    if let Some(ty) = param.ty.as_mut() {
        rewrite_type_expr(ty, siblings);
    }
    if let Some(def) = param.default.as_mut() {
        rewrite_expr(def, siblings, shadowed);
    }
    shadowed.insert(param.name.clone());
}

fn rewrite_params(
    params: &mut [Param],
    siblings: &BTreeMap<String, String>,
    shadowed: &mut HashSet<String>,
) {
    for p in params {
        rewrite_param(p, siblings, shadowed);
    }
}

fn collect_pattern_bindings(pat: &Pattern, out: &mut HashSet<String>) {
    match pat {
        Pattern::Ident(n) => {
            if n != "_" {
                out.insert(n.clone());
            }
        }
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            for p in ps {
                collect_pattern_bindings(p, out);
            }
        }
        Pattern::Wildcard
        | Pattern::Index { .. }
        | Pattern::Field { .. }
        | Pattern::Literal(_) => {}
    }
}

fn rewrite_pattern_exprs(
    pat: &mut Pattern,
    siblings: &BTreeMap<String, String>,
    shadowed: &HashSet<String>,
) {
    match pat {
        Pattern::Index { base, index } => {
            if !shadowed.contains(base.as_str()) {
                if let Some(mangled) = siblings.get(base.as_str()) {
                    *base = mangled.clone();
                }
            }
            rewrite_expr(index, siblings, shadowed);
        }
        Pattern::Field { base, .. } => {
            if !shadowed.contains(base.as_str()) {
                if let Some(mangled) = siblings.get(base.as_str()) {
                    *base = mangled.clone();
                }
            }
        }
        Pattern::Literal(e) => rewrite_expr(e, siblings, shadowed),
        Pattern::Tuple(ps) | Pattern::Constructor { args: ps, .. } => {
            for p in ps {
                rewrite_pattern_exprs(p, siblings, shadowed);
            }
        }
        Pattern::Ident(_) | Pattern::Wildcard => {}
    }
}

fn rewrite_stmts(
    stmts: &mut [Spanned<Stmt>],
    siblings: &BTreeMap<String, String>,
    shadowed: &mut HashSet<String>,
) {
    for st in stmts {
        rewrite_stmt(st, siblings, shadowed);
    }
}

fn rewrite_stmt(
    stmt: &mut Spanned<Stmt>,
    siblings: &BTreeMap<String, String>,
    shadowed: &mut HashSet<String>,
) {
    match &mut stmt.node {
        Stmt::Assign { pattern, ty, value } => {
            rewrite_expr(value, siblings, shadowed);
            if let Some(t) = ty.as_mut() {
                rewrite_type_expr(t, siblings);
            }
            rewrite_pattern_exprs(pattern, siblings, shadowed);
            collect_pattern_bindings(pattern, shadowed);
        }
        Stmt::Sample { pattern, dist } => {
            rewrite_expr(dist, siblings, shadowed);
            rewrite_pattern_exprs(pattern, siblings, shadowed);
            collect_pattern_bindings(pattern, shadowed);
        }
        Stmt::Recv {
            pattern, source, ..
        } => {
            rewrite_expr(source, siblings, shadowed);
            rewrite_pattern_exprs(pattern, siblings, shadowed);
            collect_pattern_bindings(pattern, shadowed);
        }
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            rewrite_expr(cond, siblings, shadowed);
        }
        Stmt::Print(xs) | Stmt::Log(xs) => {
            for x in xs {
                rewrite_expr(x, siblings, shadowed);
            }
        }
        Stmt::Output(e)
        | Stmt::Deliver { msg: e, .. }
        | Stmt::Send { msg: e, .. }
        | Stmt::Yield(e)
        | Stmt::StepRound { round: e }
        | Stmt::Expr(e) => {
            rewrite_expr(e, siblings, shadowed);
        }
        Stmt::Leak(args) | Stmt::Plot { args } => {
            for a in args {
                rewrite_expr(&mut a.value, siblings, shadowed);
            }
        }
        Stmt::Return(opt) | Stmt::Break(opt) => {
            if let Some(e) = opt {
                rewrite_expr(e, siblings, shadowed);
            }
        }
        Stmt::Abort(_) | Stmt::Continue => {}
        Stmt::For { var, iter, body } => {
            rewrite_expr(iter, siblings, shadowed);
            let mut inner = shadowed.clone();
            collect_pattern_bindings(var, &mut inner);
            rewrite_stmts(body, siblings, &mut inner);
        }
        Stmt::While {
            cond,
            expected_iters,
            body,
        } => {
            rewrite_expr(cond, siblings, shadowed);
            if let Some(ei) = expected_iters {
                rewrite_expr(ei, siblings, shadowed);
            }
            let mut inner = shadowed.clone();
            rewrite_stmts(body, siblings, &mut inner);
        }
        Stmt::Loop { body } => {
            let mut inner = shadowed.clone();
            rewrite_stmts(body, siblings, &mut inner);
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
        } => {
            rewrite_expr(cond, siblings, shadowed);
            let mut then_shadowed = shadowed.clone();
            rewrite_stmts(then_branch, siblings, &mut then_shadowed);
            if let Some(eb) = else_branch {
                let mut else_shadowed = shadowed.clone();
                rewrite_stmts(eb, siblings, &mut else_shadowed);
                for name in then_shadowed.intersection(&else_shadowed) {
                    shadowed.insert(name.clone());
                }
            }
        }
        Stmt::Match { scrutinee, arms } => {
            rewrite_expr(scrutinee, siblings, shadowed);
            for (pat, arm_body) in arms {
                rewrite_pattern_exprs(pat, siblings, shadowed);
                let mut inner = shadowed.clone();
                collect_pattern_bindings(pat, &mut inner);
                rewrite_stmts(arm_body, siblings, &mut inner);
            }
        }
        Stmt::Time { expr, iters, .. } => {
            rewrite_expr(expr, siblings, shadowed);
            if let Some(it) = iters {
                rewrite_expr(it, siblings, shadowed);
            }
        }
        Stmt::BigO { target, vary } => {
            rewrite_expr(target, siblings, shadowed);
            for (_, e) in vary {
                rewrite_expr(e, siblings, shadowed);
            }
        }
    }
}

fn rewrite_expr(
    expr: &mut Spanned<Expr>,
    siblings: &BTreeMap<String, String>,
    shadowed: &HashSet<String>,
) {
    match &mut expr.node {
        Expr::Ident(name) => {
            if !shadowed.contains(name.as_str()) {
                if let Some(mangled) = siblings.get(name.as_str()) {
                    *name = mangled.clone();
                } else if let Some((prefix, suffix)) = name
                    .strip_prefix("Z_")
                    .map(|s| ("Z_", s))
                    .or_else(|| name.strip_prefix("F_").map(|s| ("F_", s)))
                {
                    if !suffix.is_empty() && !shadowed.contains(suffix) {
                        if let Some(mangled) = siblings.get(suffix) {
                            *name = format!("{prefix}{mangled}");
                        }
                    }
                }
            }
        }
        Expr::Unary { expr: inner, .. }
        | Expr::InlineSample(inner)
        | Expr::Card(inner)
        | Expr::Prob(inner) => {
            rewrite_expr(inner, siblings, shadowed);
        }
        Expr::Binary { lhs, rhs, .. } => {
            rewrite_expr(lhs, siblings, shadowed);
            rewrite_expr(rhs, siblings, shadowed);
        }
        Expr::Call {
            callee,
            using,
            args,
        } => {
            rewrite_expr(callee, siblings, shadowed);
            for (_, v) in using {
                rewrite_expr(v, siblings, shadowed);
            }
            for a in args {
                rewrite_expr(&mut a.value, siblings, shadowed);
            }
        }
        Expr::Field { base, .. } => {
            rewrite_expr(base, siblings, shadowed);
        }
        Expr::Index { base, index } => {
            rewrite_expr(base, siblings, shadowed);
            rewrite_expr(index, siblings, shadowed);
        }
        Expr::Slice { base, start, end } => {
            rewrite_expr(base, siblings, shadowed);
            if let Some(s) = start {
                rewrite_expr(s, siblings, shadowed);
            }
            if let Some(e) = end {
                rewrite_expr(e, siblings, shadowed);
            }
        }
        Expr::Range { start, end, .. } => {
            rewrite_expr(start, siblings, shadowed);
            rewrite_expr(end, siblings, shadowed);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                rewrite_expr(x, siblings, shadowed);
            }
        }
        Expr::Map(pairs) => {
            for (k, v) in pairs {
                rewrite_expr(k, siblings, shadowed);
                rewrite_expr(v, siblings, shadowed);
            }
        }
        Expr::ListComp {
            elem,
            var,
            iter,
            filter,
        }
        | Expr::SetComp {
            elem,
            var,
            iter,
            filter,
        } => {
            rewrite_expr(iter, siblings, shadowed);
            let mut inner = shadowed.clone();
            collect_pattern_bindings(var, &mut inner);
            rewrite_expr(elem, siblings, &inner);
            if let Some(f) = filter {
                rewrite_expr(f, siblings, &inner);
            }
        }
        Expr::Lambda { params, body } => {
            let mut inner = shadowed.clone();
            rewrite_params(params, siblings, &mut inner);
            match body {
                LambdaBody::Expr(e) => rewrite_expr(e, siblings, &inner),
                LambdaBody::Block(stmts) => rewrite_stmts(stmts, siblings, &mut inner),
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            rewrite_expr(cond, siblings, shadowed);
            rewrite_expr(then_expr, siblings, shadowed);
            rewrite_expr(else_expr, siblings, shadowed);
        }
        Expr::Realizes { proto, func } => {
            rewrite_expr(proto, siblings, shadowed);
            rewrite_expr(func, siblings, shadowed);
        }
        Expr::Indiff {
            construction,
            ideal,
            simulator,
        } => {
            rewrite_expr(construction, siblings, shadowed);
            rewrite_expr(ideal, siblings, shadowed);
            if let Some(sim) = simulator {
                rewrite_expr(sim, siblings, shadowed);
            }
        }
        Expr::Int(_)
        | Expr::BigInt(_)
        | Expr::Float(_)
        | Expr::Bool(_)
        | Expr::Str(_)
        | Expr::Bits { .. }
        | Expr::HexBytes(_) => {}
    }
}

fn rewrite_proto_stmts(
    stmts: &mut [Spanned<ProtoStmt>],
    siblings: &BTreeMap<String, String>,
    shadowed: &mut HashSet<String>,
) {
    for ps in stmts {
        match &mut ps.node {
            ProtoStmt::State(inits) => {
                for (name, expr) in inits {
                    rewrite_expr(expr, siblings, shadowed);
                    shadowed.insert(name.clone());
                }
            }
            ProtoStmt::ManualRound { body, .. } | ProtoStmt::Phase { body, .. } => {
                rewrite_proto_stmts(body, siblings, shadowed);
            }
            ProtoStmt::LoopRound { var, range, body } => {
                rewrite_expr(range, siblings, shadowed);
                let mut inner = shadowed.clone();
                inner.insert(var.clone());
                rewrite_proto_stmts(body, siblings, &mut inner);
            }
            ProtoStmt::PartyBlock { body, .. } => {
                rewrite_stmts(body, siblings, shadowed);
            }
            ProtoStmt::SendArrow { msg, .. } => {
                rewrite_expr(msg, siblings, shadowed);
            }
            ProtoStmt::OnHandler {
                args, guard, body, ..
            } => {
                for a in args {
                    rewrite_expr(a, siblings, shadowed);
                }
                if let Some(g) = guard {
                    rewrite_expr(g, siblings, shadowed);
                }
                let mut inner = shadowed.clone();
                rewrite_stmts(body, siblings, &mut inner);
            }
            ProtoStmt::Stmt(st) => {
                let mut sp = Spanned::new(st.clone(), ps.span);
                rewrite_stmt(&mut sp, siblings, shadowed);
                *st = sp.node;
            }
        }
    }
}

fn rewrite_input_binds(
    inputs: &mut [Spanned<InputBind>],
    siblings: &BTreeMap<String, String>,
    shadowed: &HashSet<String>,
) {
    for bind in inputs {
        if let Some(idx) = bind.node.index.as_mut() {
            rewrite_expr(idx, siblings, shadowed);
        }
        match &mut bind.node.kind {
            InputBindKind::Exact(e) | InputBindKind::Generator(e) => {
                rewrite_expr(e, siblings, shadowed);
            }
            InputBindKind::Coins { value: e, round, .. } => {
                rewrite_expr(e, siblings, shadowed);
                if let Some(r) = round {
                    rewrite_expr(r, siblings, shadowed);
                }
            }
            InputBindKind::Random { dist, constraint } => {
                rewrite_expr(dist, siblings, shadowed);
                if let Some(c) = constraint {
                    let mut inner = shadowed.clone();
                    if let Some(leaf) = bind.node.target.last() {
                        inner.insert(leaf.clone());
                    }
                    rewrite_expr(c, siblings, &inner);
                }
            }
        }
    }
}

fn prefix_module_defs(
    child: &EvalSession,
    import_mangle: &ImportMangle,
    raw_exports: &mut BTreeMap<String, Value>,
) -> ImportedDefs {
    let mut fn_map = BTreeMap::new();
    let mut sbox_map = BTreeMap::new();
    let mut proto_map = BTreeMap::new();
    let mut zktx_map = BTreeMap::new();
    let mut struct_map = BTreeMap::new();
    let mut stub_map = BTreeMap::new();
    let mut type_alias_map = BTreeMap::new();

    for k in child.fns.keys() {
        if !is_import_mangled(k) {
            fn_map.insert(k.clone(), import_mangle.mangle(k));
        }
    }
    for k in child.sboxes.keys() {
        if !is_import_mangled(k) {
            sbox_map.insert(k.clone(), import_mangle.mangle(k));
        }
    }
    for k in child.protocols.keys() {
        if !is_import_mangled(k) {
            proto_map.insert(k.clone(), import_mangle.mangle(k));
        }
    }
    for k in child.zk_txs.keys() {
        if !is_import_mangled(k) {
            zktx_map.insert(k.clone(), import_mangle.mangle(k));
        }
    }
    for k in child.structs.keys() {
        if !is_import_mangled(k) {
            struct_map.insert(k.clone(), import_mangle.mangle(k));
        }
    }
    for k in child.stubs.keys() {
        if !is_import_mangled(k) {
            stub_map.insert(k.clone(), import_mangle.mangle(k));
        }
    }
    for k in child.type_aliases.keys() {
        if !is_import_mangled(k) {
            type_alias_map.insert(k.clone(), import_mangle.mangle(k));
        }
    }

    // Snapshot module-level bindings (including qualified `__q__...` namespace internals)
    // so imported functions/schemes/modules can resolve their sibling consts/fns/params/imports.
    let mut child_env = raw_exports.clone();
    for (k, v) in &child.scopes[0] {
        if QualifiedName::parse_internal(k).is_some() {
            child_env.insert(k.clone(), v.clone());
        }
    }
    for v in child_env.values_mut() {
        rewrite_def_refs(
            v,
            &fn_map,
            &sbox_map,
            &proto_map,
            &zktx_map,
            &struct_map,
            &stub_map,
        );
    }
    for v in raw_exports.values_mut() {
        rewrite_def_refs(
            v,
            &fn_map,
            &sbox_map,
            &proto_map,
            &zktx_map,
            &struct_map,
            &stub_map,
        );
    }

    let mut defs = ImportedDefs::default();
    for (k, v) in &child.inverse_pairs {
        let nk = fn_map.get(k).cloned().unwrap_or_else(|| k.clone());
        let nv = fn_map.get(v).cloned().unwrap_or_else(|| v.clone());
        defs.inverse_pairs.insert(nk, nv);
    }
    for (k, v) in &child.scheme_inverse_redirects {
        let nk = fn_map.get(k).cloned().unwrap_or_else(|| k.clone());
        let nv = SchemeInverseRedirect {
            target_key: fn_map
                .get(&v.target_key)
                .cloned()
                .unwrap_or_else(|| v.target_key.clone()),
            remap: v.remap.clone(),
            display: v.display.clone(),
        };
        defs.scheme_inverse_redirects.insert(nk, nv);
    }
    for (k, v) in &child.scheme_inverse_blocked {
        let nk = fn_map.get(k).cloned().unwrap_or_else(|| k.clone());
        defs.scheme_inverse_blocked.insert(nk, v.clone());
    }
    for (k, v) in &child.fns {
        if let Some(new_k) = fn_map.get(k) {
            let mut d = v.clone();
            if !type_alias_map.is_empty() {
                for p in &mut d.params {
                    if let Some(t) = p.ty.as_mut() {
                        rewrite_type_expr(t, &type_alias_map);
                    }
                }
                if let Some(r) = d.ret.as_mut() {
                    rewrite_type_expr(r, &type_alias_map);
                }
            }
            d.env = Some(child_env.clone());
            defs.fns.insert(new_k.clone(), d);
        } else {
            defs.fns.insert(k.clone(), v.clone());
        }
    }
    for (k, v) in &child.sboxes {
        if let Some(new_k) = sbox_map.get(k) {
            let mut d = v.clone();
            if !type_alias_map.is_empty() {
                if let Some(t) = d.param.ty.as_mut() {
                    rewrite_type_expr(t, &type_alias_map);
                }
                if let Some(r) = d.ret.as_mut() {
                    rewrite_type_expr(r, &type_alias_map);
                }
            }
            d.env = Some(child_env.clone());
            defs.sboxes.insert(new_k.clone(), d);
        } else {
            defs.sboxes.insert(k.clone(), v.clone());
        }
    }
    for (k, v) in &child.protocols {
        if let Some(new_k) = proto_map.get(k) {
            let mut d = v.clone();
            d.name = new_k.clone();
            d.env = Some(child_env.clone());
            defs.protocols.insert(new_k.clone(), d);
        } else {
            defs.protocols.insert(k.clone(), v.clone());
        }
    }
    for (k, v) in &child.zk_txs {
        if let Some(new_k) = zktx_map.get(k) {
            let mut d = v.clone();
            d.name = new_k.clone();
            d.env = Some(child_env.clone());
            defs.zk_txs.insert(new_k.clone(), d);
        } else {
            defs.zk_txs.insert(k.clone(), v.clone());
        }
    }
    for (k, v) in &child.enums {
        defs.enums.insert(k.clone(), v.clone());
    }
    for (k, v) in &child.structs {
        if let Some(new_k) = struct_map.get(k) {
            defs.structs.insert(new_k.clone(), v.clone());
        } else {
            defs.structs.insert(k.clone(), v.clone());
        }
    }
    for (k, v) in &child.type_aliases {
        let mut rw_ty = v.clone();
        if !type_alias_map.is_empty() {
            rewrite_type_expr(&mut rw_ty, &type_alias_map);
        }
        if let Some(new_k) = type_alias_map.get(k) {
            defs.type_aliases.insert(new_k.clone(), rw_ty);
        } else {
            defs.type_aliases.insert(k.clone(), rw_ty);
        }
    }
    for (k, v) in &child.stubs {
        if let Some(new_k) = stub_map.get(k) {
            defs.stubs.insert(new_k.clone(), v.clone());
        } else {
            defs.stubs.insert(k.clone(), v.clone());
        }
    }
    for (k, v) in &child.stub_output_bytes {
        if let Some(new_k) = stub_map.get(k) {
            defs.stub_output_bytes.insert(new_k.clone(), *v);
        } else {
            defs.stub_output_bytes.insert(k.clone(), *v);
        }
    }
    defs
}

fn rewrite_def_refs(
    val: &mut Value,
    fn_map: &BTreeMap<String, String>,
    sbox_map: &BTreeMap<String, String>,
    proto_map: &BTreeMap<String, String>,
    zktx_map: &BTreeMap<String, String>,
    struct_map: &BTreeMap<String, String>,
    stub_map: &BTreeMap<String, String>,
) {
    match val {
        Value::BuiltinFn(tag) => {
            if let Some(inner) = tag.strip_prefix("inv:") {
                let mut tmp = Value::BuiltinFn(inner.to_string());
                rewrite_def_refs(
                    &mut tmp, fn_map, sbox_map, proto_map, zktx_map, struct_map, stub_map,
                );
                if let Value::BuiltinFn(new_inner) = tmp {
                    *tag = format!("inv:{new_inner}");
                }
            } else if let Some(n) = tag.strip_prefix("fn:") {
                if let Some(new_n) = fn_map.get(n) {
                    *tag = format!("fn:{new_n}");
                }
            } else if let Some(n) = tag.strip_prefix("sbox:") {
                if let Some(new_n) = sbox_map.get(n) {
                    *tag = format!("sbox:{new_n}");
                }
            } else if let Some(n) = tag.strip_prefix("zktx:") {
                if let Some(new_n) = zktx_map.get(n) {
                    *tag = format!("zktx:{new_n}");
                }
            } else if let Some(n) = tag.strip_prefix("struct:") {
                if let Some(new_n) = struct_map.get(n) {
                    *tag = format!("struct:{new_n}");
                }
            } else if let Some(n) = tag.strip_prefix("RO:") {
                if let Some(new_n) = stub_map.get(n) {
                    *tag = format!("RO:{new_n}");
                }
            }
        }
        Value::Inverse { target, display, .. } => {
            rewrite_def_refs(
                target, fn_map, sbox_map, proto_map, zktx_map, struct_map, stub_map,
            );
            if let Value::BuiltinFn(tag) = target.as_ref() {
                let raw = tag
                    .strip_prefix("fn:")
                    .or_else(|| tag.strip_prefix("sbox:"))
                    .unwrap_or(tag.as_str());
                *display = format!("{}^-1", display_from_any_internal(raw));
            }
        }
        Value::ProtocolRef(name) => {
            if let Some(new_n) = proto_map.get(name.as_str()) {
                *name = new_n.clone();
            }
        }
        Value::List(xs) | Value::Tuple(xs) | Value::Set(xs) => {
            for x in xs {
                rewrite_def_refs(
                    x, fn_map, sbox_map, proto_map, zktx_map, struct_map, stub_map,
                );
            }
        }
        Value::Map(m) => {
            for v in m.values_mut() {
                rewrite_def_refs(
                    v, fn_map, sbox_map, proto_map, zktx_map, struct_map, stub_map,
                );
            }
        }
        Value::Closure { captured, .. } => {
            for v in captured.values_mut() {
                rewrite_def_refs(
                    v, fn_map, sbox_map, proto_map, zktx_map, struct_map, stub_map,
                );
            }
        }
        _ => {}
    }
}

fn is_secret_key(key: &str) -> bool {
    let lower = key.to_ascii_lowercase();
    let leaf = lower.rsplit('.').next().unwrap_or(&lower);
    if matches!(
        leaf,
        "pk" | "pubkey" | "pub_key" | "public" | "public_key"
    ) || leaf.starts_with("pk_")
        || leaf.starts_with("pub_")
        || leaf.starts_with("public")
    {
        return false;
    }
    matches!(
        leaf,
        "sk" | "key" | "secret" | "nonce" | "k" | "r" | "wit" | "witness" | "seed" | "coins"
    ) || leaf.starts_with("priv")
        || leaf.contains("sk")
        || leaf.contains("secret")
        || leaf.contains("nonce")
        || leaf.contains("key")
}

fn redact_party_view(pv: &mut PartyView) {
    for (k, v) in pv.inputs.iter_mut() {
        if is_secret_key(k) {
            *v = "<REDACTED>".to_string();
        }
    }
    for (_label, v) in pv.coins.iter_mut() {
        *v = "<REDACTED>".to_string();
    }
    for (_round, snap) in pv.state_snapshots.iter_mut() {
        for (k, v) in snap.iter_mut() {
            if is_secret_key(k) {
                *v = "<REDACTED>".to_string();
            }
        }
    }
}

fn redact_value(val: &mut Value) {
    match val {
        Value::PartyViewVal(pv) => redact_party_view(pv),
        Value::Map(m) => {
            for v in m.values_mut() {
                redact_value(v);
            }
        }
        Value::List(xs) | Value::Tuple(xs) | Value::Set(xs) => {
            for x in xs {
                redact_value(x);
            }
        }
        _ => {}
    }
}

fn redact_detail_string(detail: &str) -> String {
    let bytes = detail.as_bytes();
    let mut out = String::with_capacity(detail.len());
    let mut i = 0;
    while i < bytes.len() {
        let ch = detail[i..].chars().next().unwrap();
        if ch.is_ascii_alphabetic() || ch == '_' {
            let start = i;
            i += ch.len_utf8();
            while i < bytes.len() {
                let c = detail[i..].chars().next().unwrap();
                if c.is_ascii_alphanumeric() || c == '_' || c == '.' {
                    i += c.len_utf8();
                } else {
                    break;
                }
            }
            let ident = &detail[start..i];
            let mut j = i;
            while j < bytes.len() && bytes[j] == b' ' {
                j += 1;
            }
            if j < bytes.len() && (bytes[j] == b'=' || bytes[j] == b':') && is_secret_key(ident) {
                // Avoid rewriting '==' comparisons
                if bytes[j] == b'=' && j + 1 < bytes.len() && bytes[j + 1] == b'=' {
                    out.push_str(ident);
                    continue;
                }
                let sep = bytes[j] as char;
                out.push_str(ident);
                out.push_str(&detail[i..j]);
                out.push(sep);
                j += 1;
                let ws_start = j;
                while j < bytes.len() && bytes[j] == b' ' {
                    j += 1;
                }
                out.push_str(&detail[ws_start..j]);
                // Skip value until delimiter (respecting quotes)
                if j < bytes.len() && bytes[j] == b'"' {
                    j += 1;
                    while j < bytes.len() && bytes[j] != b'"' {
                        if bytes[j] == b'\\' && j + 1 < bytes.len() {
                            j += 2;
                        } else {
                            j += 1;
                        }
                    }
                    if j < bytes.len() {
                        j += 1;
                    }
                } else {
                    while j < bytes.len() {
                        let c = detail[j..].chars().next().unwrap();
                        if matches!(c, ',' | ')' | '}' | ']' | ';') || c.is_whitespace() {
                            break;
                        }
                        j += c.len_utf8();
                    }
                }
                out.push_str("<REDACTED>");
                i = j;
                continue;
            }
            out.push_str(ident);
        } else {
            out.push(ch);
            i += ch.len_utf8();
        }
    }
    out
}

fn redact_report(report: &mut EvalReport) {
    for pv in report.party_views.values_mut() {
        redact_party_view(pv);
    }
    for ev in report.trace.iter_mut() {
        if matches!(ev.kind.as_str(), "coin" | "coins") {
            ev.detail = "<REDACTED>".to_string();
        } else {
            ev.detail = redact_detail_string(&ev.detail);
        }
    }
    redact_value(&mut report.last_value);
}

fn make_enum_variant(enum_name: &str, variant_name: &str, args: Vec<Value>) -> Value {
    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("Variant".to_string()));
    m.insert("__enum".to_string(), Value::Str(enum_name.to_string()));
    m.insert("__name".to_string(), Value::Str(variant_name.to_string()));
    m.insert("args".to_string(), Value::List(args));
    Value::Map(m)
}

fn is_enum_variant(v: &Value) -> bool {
    matches!(v, Value::Map(m) if matches!(m.get("__type"), Some(Value::Str(t)) if t == "Variant"))
}

fn make_bound_protocol(
    name: &str,
    params: BTreeMap<String, Value>,
    using: BTreeMap<String, Value>,
) -> Value {
    let mut m = BTreeMap::new();
    m.insert("__type".to_string(), Value::Str("BoundProtocol".to_string()));
    m.insert("__name".to_string(), Value::Str(name.to_string()));
    m.insert("params".to_string(), Value::Map(params));
    m.insert("using".to_string(), Value::Map(using));
    Value::Map(m)
}

fn is_sample_descriptor(v: &Value) -> bool {
    matches!(
        v,
        Value::Map(m) if matches!(
            m.get("__type"),
            Some(Value::Str(t)) if matches!(
                t.as_str(),
                "Dist"
                    | "ModRing"
                    | "GFField"
                    | "Domain"
                    | "BitsDomain"
                    | "ArrayDomain"
                    | "SetDomain"
                    | "Range"
            )
        )
    )
}

fn resolve_type_alias<'a>(
    ty: &'a proofoven_syntax::TypeExpr,
    type_aliases: &'a BTreeMap<String, proofoven_syntax::TypeExpr>,
    depth: usize,
) -> &'a proofoven_syntax::TypeExpr {
    if depth >= 16 {
        return ty;
    }
    if let proofoven_syntax::TypeExpr::Named { path, args } = ty {
        if args.is_empty() && path.len() == 1 {
            if let Some(target) = type_aliases.get(&path[0]) {
                return resolve_type_alias(target, type_aliases, depth + 1);
            }
        }
    }
    ty
}

pub(crate) fn is_scalar_byte_type_with_aliases(
    ty: Option<&proofoven_syntax::TypeExpr>,
    type_aliases: &BTreeMap<String, proofoven_syntax::TypeExpr>,
) -> bool {
    let Some(t) = ty else {
        return false;
    };
    let resolved = resolve_type_alias(t, type_aliases, 0);
    match resolved {
        proofoven_syntax::TypeExpr::Named { path, args } => {
            args.is_empty() && path.last().map(|s| s.as_str()) == Some("Byte")
        }
        proofoven_syntax::TypeExpr::Bits(Some(width_expr)) => {
            matches!(width_expr.node, Expr::Int(8))
        }
        _ => false,
    }
}

pub(crate) fn is_bits8_type_with_aliases(
    ty: Option<&proofoven_syntax::TypeExpr>,
    type_aliases: &BTreeMap<String, proofoven_syntax::TypeExpr>,
) -> bool {
    let Some(t) = ty else {
        return false;
    };
    matches!(
        resolve_type_alias(t, type_aliases, 0),
        proofoven_syntax::TypeExpr::Bits(Some(width_expr)) if matches!(width_expr.node, Expr::Int(8))
    )
}

pub(crate) fn type_needs_non_byte_coercion(
    ty: Option<&proofoven_syntax::TypeExpr>,
    type_aliases: &BTreeMap<String, proofoven_syntax::TypeExpr>,
) -> bool {
    let Some(t) = ty else {
        return false;
    };
    if is_scalar_byte_type_with_aliases(Some(t), type_aliases) {
        return false;
    }
    let resolved = resolve_type_alias(t, type_aliases, 0);
    match resolved {
        proofoven_syntax::TypeExpr::Named { path, args } => {
            let last = path.last().map(|s| s.as_str()).unwrap_or("");
            if args.is_empty() {
                last.starts_with("Z_") || last.starts_with("F_")
            } else {
                last == "Z" && args.len() == 1
            }
        }
        proofoven_syntax::TypeExpr::Bits(Some(_)) => true,
        proofoven_syntax::TypeExpr::Word(_) => true,
        proofoven_syntax::TypeExpr::Array { elem, .. } => {
            is_scalar_byte_type_with_aliases(Some(elem), type_aliases)
                || type_needs_non_byte_coercion(Some(elem), type_aliases)
        }
        proofoven_syntax::TypeExpr::Tuple(elems) => elems.iter().any(|e| {
            is_scalar_byte_type_with_aliases(Some(e), type_aliases)
                || type_needs_non_byte_coercion(Some(e), type_aliases)
        }),
        _ => false,
    }
}

pub(crate) fn coerce_for_type_expr(
    val: Value,
    ty: Option<&proofoven_syntax::TypeExpr>,
    session: &mut EvalSession,
) -> Result<Value, String> {
    let Some(raw_ty) = ty else {
        return Ok(val);
    };
    // Clone the resolved alias target so we can borrow `session` mutably if needed.
    let resolved = resolve_type_alias(raw_ty, &session.type_aliases, 0).clone();
    match &resolved {
        proofoven_syntax::TypeExpr::Named { path, args } => {
            let last = path.last().map(|s| s.as_str()).unwrap_or("");
            if args.is_empty() && last == "Byte" {
                return Ok(Value::Byte(val.as_u8()?));
            }
            if args.is_empty() && (last.starts_with("Z_") || last.starts_with("F_")) {
                if matches!(val, Value::Bool(_)) {
                    return Err(format!("cannot coerce Bool to {last}"));
                }
                let modulus = if let Some(Value::Map(m)) = session.resolve_dynamic_mod_ring(last) {
                    m.get("modulus").and_then(|v| value_to_bigint(v).ok())
                } else if let Some(Value::Map(m)) = session.lookup_var(last) {
                    m.get("modulus").and_then(|v| value_to_bigint(v).ok())
                } else {
                    None
                };
                if let Some(m) = modulus {
                    return math::coerce_to_mod_int(&val, &m);
                }
                return Ok(val);
            }
            if last == "Z" && args.len() == 1 {
                if matches!(val, Value::Bool(_)) {
                    return Err("cannot coerce Bool to Z(n)".to_string());
                }
                if let proofoven_syntax::TypeArg::Expr(mod_expr) = &args[0] {
                    let mv = session
                        .eval_expr_cf(mod_expr)
                        .map_err(|e| e.into_error_string())?;
                    let m = value_to_bigint(&mv)?;
                    return math::coerce_to_mod_int(&val, &m);
                }
            }
            Ok(val)
        }
        proofoven_syntax::TypeExpr::Bits(Some(width_expr)) => {
            let wv = session
                .eval_expr_cf(width_expr)
                .map_err(|e| e.into_error_string())?;
            if wv.as_i128().ok() == Some(8) {
                return Ok(Value::Byte(val.as_u8_wrapping()?));
            }
            Ok(val)
        }
        proofoven_syntax::TypeExpr::Word(width_expr) => {
            if matches!(val, Value::Bool(_)) {
                return Err("cannot coerce Bool to Word(w)".to_string());
            }
            let wv = session
                .eval_expr_cf(width_expr)
                .map_err(|e| e.into_error_string())?;
            let w_i = wv.as_i128()?;
            if w_i <= 0 || w_i > 65_536 {
                return Err(format!("invalid Word width: {w_i}"));
            }
            let w = w_i as usize;
            let b = value_to_bigint(&val)?;
            let modulus = BigInt::from(1u8) << w;
            Ok(bigint_to_value(math::mod_norm(&b, &modulus)))
        }
        proofoven_syntax::TypeExpr::Array { elem, .. } => {
            let byte_elem = is_scalar_byte_type_with_aliases(Some(elem), &session.type_aliases);
            if !byte_elem
                && !type_needs_non_byte_coercion(Some(elem), &session.type_aliases)
            {
                return Ok(val);
            }
            match val {
                Value::List(xs) if byte_elem => {
                    // Normalize Byte[n] values to the canonical Value::Bytes representation.
                    let mut out = Vec::with_capacity(xs.len());
                    for x in xs {
                        out.push(x.as_u8()?);
                    }
                    Ok(Value::Bytes(out))
                }
                Value::List(xs) => {
                    let mut out = Vec::with_capacity(xs.len());
                    for x in xs {
                        out.push(coerce_for_type_expr(x, Some(elem), session)?);
                    }
                    Ok(Value::List(out))
                }
                // Preserve Value::Bytes for Byte[*] / Byte[n]
                other => Ok(other),
            }
        }
        proofoven_syntax::TypeExpr::Tuple(elem_tys) => match val {
            Value::Tuple(xs) if xs.len() == elem_tys.len() => {
                let mut out = Vec::with_capacity(xs.len());
                for (x, et) in xs.into_iter().zip(elem_tys.iter()) {
                    out.push(coerce_for_type_expr(x, Some(et), session)?);
                }
                Ok(Value::Tuple(out))
            }
            other => Ok(other),
        },
        _ => Ok(val),
    }
}

pub(crate) enum LhsStep<'a> {
    Index(&'a Spanned<Expr>),
    Field(&'a str),
}

enum EvalLhsStep {
    Index(Value),
    Field(String),
}

fn collect_lhs_chain<'a>(expr: &'a Expr, out: &mut Vec<LhsStep<'a>>) -> Option<String> {
    match expr {
        Expr::Ident(name) => Some(name.clone()),
        Expr::Index { base, index } => {
            let root = collect_lhs_chain(&base.node, out)?;
            out.push(LhsStep::Index(index));
            Some(root)
        }
        Expr::Field { base, field } => {
            let root = collect_lhs_chain(&base.node, out)?;
            out.push(LhsStep::Field(field.as_str()));
            Some(root)
        }
        _ => None,
    }
}

pub(crate) fn extract_nested_lhs_path<'a>(
    pattern: &Pattern,
    value: &'a Spanned<Expr>,
) -> Option<(String, Vec<LhsStep<'a>>)> {
    let is_nested = match pattern {
        Pattern::Index { base, .. } | Pattern::Field { base, .. } => {
            base.contains("[]") || base.contains('.')
        }
        _ => false,
    };
    if !is_nested {
        return None;
    }
    let Expr::Binary { lhs, .. } = &value.node else {
        return None;
    };
    let mut steps = Vec::new();
    let root = collect_lhs_chain(&lhs.node, &mut steps)?;
    if steps.len() >= 2 {
        Some((root, steps))
    } else {
        None
    }
}

pub(crate) fn assign_map_field(
    m: &mut BTreeMap<String, Value>,
    field: &str,
    val: Value,
    structs: &BTreeMap<String, Vec<String>>,
) -> Result<(), String> {
    if matches!(m.get("__type"), Some(Value::Str(t)) if t == "Struct") {
        let sname = m
            .get("__name")
            .and_then(|v| v.as_str().ok())
            .unwrap_or("<struct>");
        let struct_key = m
            .get("__struct_key")
            .and_then(|v| v.as_str().ok())
            .unwrap_or(sname);
        let allowed = if let Some(declared) = structs.get(struct_key) {
            declared.iter().any(|d| d == field)
        } else {
            !field.starts_with("__") && m.contains_key(field)
        };
        if !allowed {
            return Err(format!("struct '{sname}' has no field '{field}'"));
        }
    }
    m.insert(field.to_string(), val);
    Ok(())
}

fn assign_nested_path(
    target: &mut Value,
    steps: &[EvalLhsStep],
    val: Value,
    structs: &BTreeMap<String, Vec<String>>,
) -> Result<(), String> {
    let (first, rest) = steps.split_first().ok_or("empty assignment path")?;
    if rest.is_empty() {
        match first {
            EvalLhsStep::Index(iv) => {
                if let Value::Map(m) = target {
                    let k = match iv {
                        Value::Str(s) => s.clone(),
                        other => other.to_display_string(),
                    };
                    m.insert(k, val);
                    return Ok(());
                }
                let idx = iv.as_i128()?;
                match target {
                    Value::List(xs) => {
                        let i = if idx < 0 {
                            (xs.len() as i128 + idx) as usize
                        } else {
                            idx as usize
                        };
                        if i < xs.len() {
                            xs[i] = val;
                            Ok(())
                        } else if i == xs.len() {
                            xs.push(val);
                            Ok(())
                        } else {
                            Err(format!("list index {idx} out of bounds (len {})", xs.len()))
                        }
                    }
                    Value::Bytes(bs) => {
                        let i = if idx < 0 {
                            (bs.len() as i128 + idx) as usize
                        } else {
                            idx as usize
                        };
                        let b = val.as_u8()?;
                        if i < bs.len() {
                            bs[i] = b;
                            Ok(())
                        } else if i == bs.len() {
                            bs.push(b);
                            Ok(())
                        } else {
                            Err(format!("bytes index {idx} out of bounds"))
                        }
                    }
                    other => Err(format!("cannot index-assign into {}", other.type_name())),
                }
            }
            EvalLhsStep::Field(field) => match target {
                Value::Map(m) => assign_map_field(m, field, val, structs),
                other => Err(format!("cannot field-assign on {}", other.type_name())),
            },
        }
    } else {
        match first {
            EvalLhsStep::Index(iv) => match target {
                Value::List(xs) => {
                    let len = xs.len();
                    let idx = iv.as_i128()?;
                    let i = if idx < 0 {
                        (len as i128 + idx) as usize
                    } else {
                        idx as usize
                    };
                    let elem = xs
                        .get_mut(i)
                        .ok_or_else(|| format!("list index {idx} out of bounds (len {len})"))?;
                    assign_nested_path(elem, rest, val, structs)
                }
                Value::Matrix {
                    field,
                    rows,
                    cols,
                    data,
                } => {
                    let r_idx = iv.as_i128()?;
                    let r = if r_idx < 0 {
                        (*rows as i128 + r_idx) as usize
                    } else {
                        r_idx as usize
                    };
                    if r >= *rows {
                        return Err(format!("matrix row index {r_idx} out of bounds"));
                    }
                    if rest.len() == 1 {
                        if let EvalLhsStep::Index(cv) = &rest[0] {
                            let c_idx = cv.as_i128()?;
                            let c = if c_idx < 0 {
                                (*cols as i128 + c_idx) as usize
                            } else {
                                c_idx as usize
                            };
                            if c >= *cols {
                                return Err(format!("matrix col index {c_idx} out of bounds"));
                            }
                            let cell = match field {
                                Some(fd) => math::coerce_into_field_desc(fd, &val).unwrap_or(val),
                                None => val,
                            };
                            data[r * *cols + c] = cell;
                            return Ok(());
                        }
                    }
                    Err("unsupported nested assignment on Matrix".to_string())
                }
                Value::Map(m) => {
                    let k = match iv {
                        Value::Str(s) => s.clone(),
                        other => other.to_display_string(),
                    };
                    let elem = m
                        .get_mut(&k)
                        .ok_or_else(|| format!("map key '{k}' not found"))?;
                    assign_nested_path(elem, rest, val, structs)
                }
                other => Err(format!("cannot index into {}", other.type_name())),
            },
            EvalLhsStep::Field(field) => match target {
                Value::Map(m) => {
                    let elem = m
                        .get_mut(field)
                        .ok_or_else(|| format!("field '{field}' not found on map"))?;
                    assign_nested_path(elem, rest, val, structs)
                }
                other => Err(format!("cannot access field '{field}' on {}", other.type_name())),
            },
        }
    }
}

pub(crate) fn eval_unary_neg(v: Value) -> Result<Value, ControlFlow> {
    if crypto::is_ec_point(&v) {
        return crypto::ec_neg(&v).map_err(ControlFlow::Error);
    }
    match v {
        Value::Int(n) => match n.checked_neg() {
            Some(neg) => Ok(Value::Int(neg)),
            None => Ok(bigint_to_value(-BigInt::from(n))),
        },
        Value::Byte(b) => Ok(Value::Int(-(b as i128))),
        Value::BigInt(b) => Ok(bigint_to_value(-b)),
        Value::Float(x) => Ok(Value::Float(-x)),
        Value::GfElem { .. } => Ok(v), // characteristic 2: -a == a
        Value::ModInt { val, modulus } => Ok(Value::ModInt {
            val: math::mod_norm(&(-val), &modulus),
            modulus,
        }),
        Value::Matrix {
            field,
            rows,
            cols,
            data,
        } => {
            let mut out = Vec::with_capacity(data.len());
            for cell in data {
                out.push(eval_unary_neg(cell)?);
            }
            Ok(Value::Matrix {
                field,
                rows,
                cols,
                data: out,
            })
        }
        other => Err(ControlFlow::Error(format!(
            "unary '-' unsupported for {}",
            other.type_name()
        ))),
    }
}

pub(crate) fn eval_unary_bitnot(v: Value) -> Result<Value, ControlFlow> {
    match v {
        Value::Int(n) => Ok(Value::Int(!n)),
        Value::Byte(b) => Ok(Value::Byte(!b)),
        Value::GfElem { val, deg, poly } => Ok(Value::GfElem {
            val: (!val) & math::gf_mask(deg),
            deg,
            poly,
        }),
        Value::BigInt(b) => Ok(bigint_to_value(!b)),
        Value::Bytes(bs) => Ok(Value::Bytes(bs.into_iter().map(|b| !b).collect())),
        other => Err(ControlFlow::Error(format!(
            "unary '~' unsupported for {}",
            other.type_name()
        ))),
    }
}

fn expr_is_int_literal(expr: &Expr) -> bool {
    matches!(expr, Expr::Int(_) | Expr::BigInt(_))
}

pub(crate) fn is_comparison_literal_expr(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Int(_) | Expr::BigInt(_) | Expr::Bits { .. }
    )
}

/// `Hex(...)`, `hex"..."`, `SHA256(...)`, etc. produce `Bytes`, not `Bits(n)`; the literal
/// comparison exception only applies to `Bits(n)` values, so keep those pairs on the
/// fallible equality path (which reports `cannot compare Bytes and Int`).
fn expr_is_definitely_bytes(expr: &Expr) -> bool {
    match expr {
        Expr::HexBytes(_) => true,
        Expr::Call { callee, .. } => {
            let name = match &callee.node {
                Expr::Ident(n) => Some(n.as_str()),
                Expr::Field { base, .. } => match &base.node {
                    Expr::Ident(n) => Some(n.as_str()),
                    _ => None,
                },
                _ => None,
            };
            matches!(
                name,
                Some(
                    "Hex"
                        | "Utf8"
                        | "bytes"
                        | "to_bytes_be"
                        | "to_bytes_le"
                        | "xor_bytes"
                        | "pad_pkcs7"
                        | "unpad_pkcs7"
                        | "pad_10star"
                        | "transcript_encode"
                        | "SHA256"
                        | "SHA3_256"
                        | "HMAC_SHA256"
                        | "BLAKE3"
                        | "from_bits"
                        | "__bit_slice"
                )
            )
        }
        _ => false,
    }
}

/// True when a comparison involves a literal operand that may use the CHK-07 literal
/// exception (a `Bits(n)` value compared with an `Int` literal, or a bitvector literal).
pub(crate) fn comparison_allows_literal(lhs: &Expr, rhs: &Expr) -> bool {
    let lhs_int = expr_is_int_literal(lhs);
    let rhs_int = expr_is_int_literal(rhs);
    let lhs_lit = is_comparison_literal_expr(lhs);
    let rhs_lit = is_comparison_literal_expr(rhs);
    (lhs_lit && !(lhs_int && expr_is_definitely_bytes(rhs)))
        || (rhs_lit && !(rhs_int && expr_is_definitely_bytes(lhs)))
}

fn bytes_to_bigint_value(bs: &[u8]) -> Value {
    bigint_to_value(BigInt::from_bytes_be(Sign::Plus, bs))
}

/// Ordering comparison where one operand is a compile-time literal (CHK-07): a `Bits(n)` runtime
/// value (`Bytes`) may be ordered against an integer literal as an unsigned big-endian integer.
pub(crate) fn eval_bin_cmp_with_literal(
    op: BinOp,
    lv: &Value,
    rv: &Value,
) -> Result<Value, ControlFlow> {
    match (lv, rv) {
        (Value::Bytes(bs), Value::Int(_) | Value::BigInt(_)) => {
            let l = bytes_to_bigint_value(bs);
            eval_bin_cmp(op, &l, rv)
        }
        (Value::Int(_) | Value::BigInt(_), Value::Bytes(bs)) => {
            let r = bytes_to_bigint_value(bs);
            eval_bin_cmp(op, lv, &r)
        }
        _ => eval_bin_cmp(op, lv, rv),
    }
}

fn eval_eq_expr(
    op: BinOp,
    lv: &Value,
    rv: &Value,
    lhs: &Expr,
    rhs: &Expr,
) -> Result<Value, ControlFlow> {
    let literal = comparison_allows_literal(lhs, rhs);
    let eq = if literal {
        values_equal_with_literal(lv, rv)
    } else {
        try_values_equal(lv, rv)
    }
    .map_err(ControlFlow::Error)?;
    Ok(Value::Bool(if matches!(op, BinOp::Eq) { eq } else { !eq }))
}

fn eval_order_expr(
    op: BinOp,
    lv: &Value,
    rv: &Value,
    lhs: &Expr,
    rhs: &Expr,
) -> Result<Value, ControlFlow> {
    if comparison_allows_literal(lhs, rhs) {
        eval_bin_cmp_with_literal(op, lv, rv)
    } else {
        eval_bin_cmp(op, lv, rv)
    }
}

pub(crate) fn compare_values(a: &Value, b: &Value) -> Result<std::cmp::Ordering, String> {
    match (a, b) {
        (Value::Int(x), Value::Int(y)) => Ok(x.cmp(y)),
        (Value::Byte(x), Value::Byte(y)) => Ok(x.cmp(y)),
        (Value::Byte(x), Value::Int(y)) => Ok((*x as i128).cmp(y)),
        (Value::Int(x), Value::Byte(y)) => Ok(x.cmp(&(*y as i128))),
        (Value::BigInt(x), Value::BigInt(y)) => Ok(x.cmp(y)),
        (Value::Int(x), Value::BigInt(y)) => Ok(BigInt::from(*x).cmp(y)),
        (Value::BigInt(x), Value::Int(y)) => Ok(x.cmp(&BigInt::from(*y))),
        (Value::Byte(x), Value::BigInt(y)) => Ok(BigInt::from(*x).cmp(y)),
        (Value::BigInt(x), Value::Byte(y)) => Ok(x.cmp(&BigInt::from(*y))),
        (Value::Bytes(_), Value::Float(_)) | (Value::Float(_), Value::Bytes(_)) => {
            Err(incomparable_values_error(a, b))
        }
        (Value::Float(_), _) | (_, Value::Float(_)) => {
            let fx = value_to_f64(a)?;
            let fy = value_to_f64(b)?;
            fx.partial_cmp(&fy)
                .ok_or_else(|| "cannot compare NaN".to_string())
        }
        (Value::GfElem { val: x, .. }, Value::GfElem { val: y, .. }) => Ok(x.cmp(y)),
        (Value::GfElem { .. }, Value::Bool(_)) | (Value::Bool(_), Value::GfElem { .. }) => {
            Err(incomparable_values_error(a, b))
        }
        (Value::GfElem { val, .. }, _) => Ok(BigInt::from(*val).cmp(&value_to_bigint(b)?)),
        (_, Value::GfElem { val, .. }) => Ok(value_to_bigint(a)?.cmp(&BigInt::from(*val))),
        (Value::ModInt { val: x, .. }, Value::ModInt { val: y, .. }) => Ok(x.cmp(y)),
        (Value::ModInt { .. }, Value::Bool(_)) | (Value::Bool(_), Value::ModInt { .. }) => {
            Err(incomparable_values_error(a, b))
        }
        (Value::ModInt { val, .. }, _) => Ok(val.cmp(&value_to_bigint(b)?)),
        (_, Value::ModInt { val, .. }) => Ok(value_to_bigint(a)?.cmp(val)),
        (Value::Str(x), Value::Str(y)) => Ok(x.cmp(y)),
        (Value::Bytes(x), Value::Bytes(y)) => Ok(x.cmp(y)),
        _ => Err(incomparable_values_error(a, b)),
    }
}

fn rot_bytes_left(bs: &[u8], shift: usize) -> Vec<u8> {
    if bs.is_empty() {
        return Vec::new();
    }
    let total_bits = bs.len() * 8;
    let s = shift % total_bits;
    if s == 0 {
        return bs.to_vec();
    }
    let mask = (BigInt::from(1u8) << total_bits) - 1;
    let v = BigInt::from_bytes_be(Sign::Plus, bs);
    let r = ((&v << s) | (&v >> (total_bits - s))) & mask;
    bigint_to_be_bytes_fixed(&r, bs.len())
}

fn rot_bytes_right(bs: &[u8], shift: usize) -> Vec<u8> {
    if bs.is_empty() {
        return Vec::new();
    }
    let total_bits = bs.len() * 8;
    let s = shift % total_bits;
    rot_bytes_left(bs, (total_bits - s) % total_bits)
}

fn is_static_global_binding(v: &Value) -> bool {
    match v {
        Value::BuiltinFn(_) => true,
        Value::Map(m) => matches!(
            m.get("__type"),
            Some(Value::Str(t)) if t == "Namespace" || t == "Domain"
        ),
        _ => false,
    }
}

fn collect_lambda_free_vars(body: &LambdaBody, params: &[Param], out: &mut BTreeSet<String>) {
    let mut bound = BTreeSet::new();
    for p in params {
        bound.insert(p.name.clone());
    }
    match body {
        LambdaBody::Expr(e) => collect_expr_idents(&e.node, &bound, out),
        LambdaBody::Block(stmts) => {
            for st in stmts {
                collect_stmt_idents(&st.node, &bound, out);
            }
        }
    }
}

fn collect_stmt_idents(stmt: &Stmt, bound: &BTreeSet<String>, out: &mut BTreeSet<String>) {
    match stmt {
        Stmt::Assign { value, pattern, .. } => {
            collect_expr_idents(&value.node, bound, out);
            if let Pattern::Index { base, index } = pattern {
                if !bound.contains(base) {
                    out.insert(base.clone());
                }
                collect_expr_idents(&index.node, bound, out);
            } else if let Pattern::Field { base, .. } = pattern {
                if !bound.contains(base) {
                    out.insert(base.clone());
                }
            }
        }
        Stmt::Sample { dist, .. } => collect_expr_idents(&dist.node, bound, out),
        Stmt::Recv { source, .. } => collect_expr_idents(&source.node, bound, out),
        Stmt::Verify { cond, .. } | Stmt::Assert { cond, .. } => {
            collect_expr_idents(&cond.node, bound, out)
        }
        Stmt::Print(es) | Stmt::Log(es) => {
            for e in es {
                collect_expr_idents(&e.node, bound, out);
            }
        }
        Stmt::Output(e) | Stmt::Deliver { msg: e, .. } | Stmt::Send { msg: e, .. } | Stmt::Yield(e) | Stmt::Expr(e) | Stmt::StepRound { round: e } => {
            collect_expr_idents(&e.node, bound, out)
        }
        Stmt::Return(Some(e)) | Stmt::Break(Some(e)) => collect_expr_idents(&e.node, bound, out),
        Stmt::Leak(args) => {
            for a in args {
                collect_expr_idents(&a.value.node, bound, out);
            }
        }
        Stmt::For { iter, body, .. } => {
            collect_expr_idents(&iter.node, bound, out);
            for st in body {
                collect_stmt_idents(&st.node, bound, out);
            }
        }
        Stmt::While { cond, body, .. } => {
            collect_expr_idents(&cond.node, bound, out);
            for st in body {
                collect_stmt_idents(&st.node, bound, out);
            }
        }
        Stmt::Loop { body } => {
            for st in body {
                collect_stmt_idents(&st.node, bound, out);
            }
        }
        Stmt::If { cond, then_branch, else_branch } => {
            collect_expr_idents(&cond.node, bound, out);
            for st in then_branch {
                collect_stmt_idents(&st.node, bound, out);
            }
            if let Some(eb) = else_branch {
                for st in eb {
                    collect_stmt_idents(&st.node, bound, out);
                }
            }
        }
        Stmt::Match { scrutinee, arms } => {
            collect_expr_idents(&scrutinee.node, bound, out);
            for (_, body) in arms {
                for st in body {
                    collect_stmt_idents(&st.node, bound, out);
                }
            }
        }
        _ => {}
    }
}

fn collect_expr_idents(expr: &Expr, bound: &BTreeSet<String>, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Ident(n) => {
            if !bound.contains(n) {
                out.insert(n.clone());
            }
        }
        Expr::Unary { expr, .. } | Expr::InlineSample(expr) | Expr::Card(expr) | Expr::Prob(expr) => {
            collect_expr_idents(&expr.node, bound, out);
        }
        Expr::Binary { lhs, rhs, .. } => {
            collect_expr_idents(&lhs.node, bound, out);
            collect_expr_idents(&rhs.node, bound, out);
        }
        Expr::Call { callee, using, args } => {
            collect_expr_idents(&callee.node, bound, out);
            for (_, v) in using {
                collect_expr_idents(&v.node, bound, out);
            }
            for a in args {
                collect_expr_idents(&a.value.node, bound, out);
            }
        }
        Expr::Field { base, .. } => collect_expr_idents(&base.node, bound, out),
        Expr::Index { base, index } => {
            collect_expr_idents(&base.node, bound, out);
            collect_expr_idents(&index.node, bound, out);
        }
        Expr::Slice { base, start, end } => {
            collect_expr_idents(&base.node, bound, out);
            if let Some(s) = start {
                collect_expr_idents(&s.node, bound, out);
            }
            if let Some(e) = end {
                collect_expr_idents(&e.node, bound, out);
            }
        }
        Expr::Range { start, end, .. } => {
            collect_expr_idents(&start.node, bound, out);
            collect_expr_idents(&end.node, bound, out);
        }
        Expr::Tuple(xs) | Expr::List(xs) | Expr::Set(xs) => {
            for x in xs {
                collect_expr_idents(&x.node, bound, out);
            }
        }
        Expr::Map(pairs) => {
            for (k, v) in pairs {
                collect_expr_idents(&k.node, bound, out);
                collect_expr_idents(&v.node, bound, out);
            }
        }
        Expr::ListComp { elem, iter, filter, .. } | Expr::SetComp { elem, iter, filter, .. } => {
            collect_expr_idents(&elem.node, bound, out);
            collect_expr_idents(&iter.node, bound, out);
            if let Some(f) = filter {
                collect_expr_idents(&f.node, bound, out);
            }
        }
        Expr::Lambda { params, body } => {
            let mut inner = bound.clone();
            for p in params {
                inner.insert(p.name.clone());
            }
            match body {
                LambdaBody::Expr(e) => collect_expr_idents(&e.node, &inner, out),
                LambdaBody::Block(stmts) => {
                    for st in stmts {
                        collect_stmt_idents(&st.node, &inner, out);
                    }
                }
            }
        }
        Expr::IfExpr { cond, then_expr, else_expr } => {
            collect_expr_idents(&cond.node, bound, out);
            collect_expr_idents(&then_expr.node, bound, out);
            collect_expr_idents(&else_expr.node, bound, out);
        }
        Expr::Realizes { proto, func } => {
            collect_expr_idents(&proto.node, bound, out);
            collect_expr_idents(&func.node, bound, out);
        }
        Expr::Indiff { construction, ideal, simulator } => {
            collect_expr_idents(&construction.node, bound, out);
            collect_expr_idents(&ideal.node, bound, out);
            if let Some(sim) = simulator {
                collect_expr_idents(&sim.node, bound, out);
            }
        }
        _ => {}
    }
}

fn stmts_contain_yield(stmts: &[Spanned<Stmt>]) -> bool {
    for st in stmts {
        match &st.node {
            Stmt::Yield(_) => return true,
            Stmt::For { body, .. } | Stmt::While { body, .. } | Stmt::Loop { body } => {
                if stmts_contain_yield(body) {
                    return true;
                }
            }
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                if stmts_contain_yield(then_branch)
                    || else_branch
                        .as_ref()
                        .is_some_and(|eb| stmts_contain_yield(eb))
                {
                    return true;
                }
            }
            Stmt::Match { arms, .. } => {
                if arms.iter().any(|(_, b)| stmts_contain_yield(b)) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

#[inline(never)]
fn flip_cmp_op(op: BinOp) -> BinOp {
    match op {
        BinOp::Lt => BinOp::Gt,
        BinOp::Le => BinOp::Ge,
        BinOp::Gt => BinOp::Lt,
        BinOp::Ge => BinOp::Le,
        other => other,
    }
}

fn compare_stat_to_number(
    op: BinOp,
    interval: &dist::StatisticalInterval,
    rhs: f64,
) -> Result<bool, ControlFlow> {
    let (est, lo, hi) = (interval.estimate, interval.lower, interval.upper);
    let inconclusive = || {
        Err(ControlFlow::Inconclusive(format!(
            "insufficient samples to decide at {:.0}% confidence: {} {} {}; estimate {:.6}, CI [{:.6}, {:.6}]{}",
            interval.confidence * 100.0,
            interval.kind,
            match op {
                BinOp::Lt => "<",
                BinOp::Le => "<=",
                BinOp::Gt => ">",
                BinOp::Ge => ">=",
                BinOp::Eq => "==",
                BinOp::Ne => "!=",
                _ => "?",
            },
            rhs,
            est,
            lo,
            hi,
            if interval.sufficient {
                ""
            } else {
                " (insufficient samples)"
            }
        )))
    };
    match op {
        BinOp::Lt => {
            if hi < rhs {
                Ok(true)
            } else if lo >= rhs {
                Ok(false)
            } else {
                inconclusive()
            }
        }
        BinOp::Le => {
            if hi <= rhs {
                Ok(true)
            } else if lo > rhs {
                Ok(false)
            } else {
                inconclusive()
            }
        }
        BinOp::Gt => {
            if lo > rhs {
                Ok(true)
            } else if hi <= rhs {
                Ok(false)
            } else {
                inconclusive()
            }
        }
        BinOp::Ge => {
            if lo >= rhs {
                Ok(true)
            } else if hi < rhs {
                Ok(false)
            } else {
                inconclusive()
            }
        }
        BinOp::Eq => Ok((est - rhs).abs() <= 1e-12),
        BinOp::Ne => Ok((est - rhs).abs() > 1e-12),
        _ => unreachable!(),
    }
}

pub(crate) fn eval_bin_cmp(op: BinOp, lv: &Value, rv: &Value) -> Result<Value, ControlFlow> {
    if let Some(li) = dist::statistical_interval(lv) {
        if let Some(ri) = dist::statistical_interval(rv) {
            return Ok(Value::Bool(match op {
                BinOp::Eq => (li.estimate - ri.estimate).abs() <= 1e-12,
                BinOp::Ne => (li.estimate - ri.estimate).abs() > 1e-12,
                _ => return compare_stat_to_number(op, &li, ri.estimate).map(Value::Bool),
            }));
        }
        let rhs = value_to_f64(rv).map_err(ControlFlow::Error)?;
        return compare_stat_to_number(op, &li, rhs).map(Value::Bool);
    }
    if let Some(ri) = dist::statistical_interval(rv) {
        let lhs = value_to_f64(lv).map_err(ControlFlow::Error)?;
        return compare_stat_to_number(flip_cmp_op(op), &ri, lhs).map(Value::Bool);
    }
    if let (Value::Set(a), Value::Set(b)) = (lv, rv) {
        let ok = match op {
            BinOp::Le => set_is_subset(a, b),
            BinOp::Lt => set_is_proper_subset(a, b),
            BinOp::Ge => set_is_subset(b, a),
            BinOp::Gt => set_is_proper_subset(b, a),
            _ => unreachable!(),
        };
        return Ok(Value::Bool(ok));
    }
    let ord = compare_values(lv, rv).map_err(ControlFlow::Error)?;
    let ok = match op {
        BinOp::Lt => ord.is_lt(),
        BinOp::Le => ord.is_le(),
        BinOp::Gt => ord.is_gt(),
        BinOp::Ge => ord.is_ge(),
        _ => unreachable!(),
    };
    Ok(Value::Bool(ok))
}

fn coerce_gf_pair(lv: &Value, rv: &Value) -> Result<(u64, u64, u8, u64), ControlFlow> {
    match (lv, rv) {
        (
            Value::GfElem {
                val: a,
                deg: d1,
                poly: p1,
            },
            Value::GfElem {
                val: b,
                deg: d2,
                poly: p2,
            },
        ) => {
            if d1 != d2 || p1 != p2 {
                return Err(ControlFlow::Error(format!(
                    "incompatible GF fields: GF(2^{d1}, 0x{p1:x}) vs GF(2^{d2}, 0x{p2:x})"
                )));
            }
            Ok((*a, *b, *d1, *p1))
        }
        (Value::GfElem { val: a, deg, poly }, other) => {
            let Value::GfElem { val: b, .. } =
                math::coerce_to_gf(other, *deg, *poly).map_err(ControlFlow::Error)?
            else {
                unreachable!()
            };
            Ok((*a, b, *deg, *poly))
        }
        (other, Value::GfElem { val: b, deg, poly }) => {
            let Value::GfElem { val: a, .. } =
                math::coerce_to_gf(other, *deg, *poly).map_err(ControlFlow::Error)?
            else {
                unreachable!()
            };
            Ok((a, *b, *deg, *poly))
        }
        _ => unreachable!(),
    }
}

fn coerce_mod_pair(lv: &Value, rv: &Value) -> Result<(BigInt, BigInt, BigInt), ControlFlow> {
    match (lv, rv) {
        (
            Value::ModInt {
                val: a,
                modulus: m1,
            },
            Value::ModInt {
                val: b,
                modulus: m2,
            },
        ) => {
            if m1 != m2 {
                return Err(ControlFlow::Error(format!(
                    "incompatible Z(n) moduli: Z({m1}) vs Z({m2})"
                )));
            }
            Ok((a.clone(), b.clone(), m1.clone()))
        }
        (Value::ModInt { val: a, modulus }, other) => {
            let b = math::mod_norm(&value_to_bigint(other).map_err(ControlFlow::Error)?, modulus);
            Ok((a.clone(), b, modulus.clone()))
        }
        (other, Value::ModInt { val: b, modulus }) => {
            let a = math::mod_norm(&value_to_bigint(other).map_err(ControlFlow::Error)?, modulus);
            Ok((a, b.clone(), modulus.clone()))
        }
        _ => unreachable!(),
    }
}

fn zero_for_field(field: &Option<Box<Value>>, sample: Option<&Value>) -> Value {
    if let Some(fd) = field {
        if let Some((deg, poly)) = math::extract_gf_desc(fd) {
            return Value::GfElem { val: 0, deg, poly };
        }
        if let Some(modulus) = math::extract_mod_ring_desc(fd) {
            return Value::ModInt {
                val: BigInt::zero(),
                modulus,
            };
        }
    }
    match sample {
        Some(Value::GfElem { deg, poly, .. }) => Value::GfElem {
            val: 0,
            deg: *deg,
            poly: *poly,
        },
        Some(Value::ModInt { modulus, .. }) => Value::ModInt {
            val: BigInt::zero(),
            modulus: modulus.clone(),
        },
        _ => Value::Int(0),
    }
}

#[inline]
fn reject_bool_arith(op: &str, lv: &Value, rv: &Value) -> Result<(), ControlFlow> {
    if matches!(lv, Value::Bool(_)) || matches!(rv, Value::Bool(_)) {
        return Err(ControlFlow::Error(format!(
            "operator '{op}' unsupported for {} and {}",
            lv.type_name(),
            rv.type_name()
        )));
    }
    Ok(())
}

#[inline(never)]
pub(crate) fn eval_bin_add(lv: &Value, rv: &Value) -> Result<Value, ControlFlow> {
    reject_bool_arith("+", lv, rv)?;
    if crypto::is_ec_point(lv) && crypto::is_ec_point(rv) {
        return crypto::ec_add(lv, rv).map_err(ControlFlow::Error);
    }
    if let (
        Value::Matrix {
            field: f1,
            rows: r1,
            cols: c1,
            data: d1,
        },
        Value::Matrix {
            field: f2,
            rows: r2,
            cols: c2,
            data: d2,
        },
    ) = (lv, rv)
    {
        if r1 != r2 || c1 != c2 {
            return Err(ControlFlow::Error(format!(
                "matrix add shape mismatch: {r1}x{c1} + {r2}x{c2}"
            )));
        }
        let mut data = Vec::with_capacity(d1.len());
        for (x, y) in d1.iter().zip(d2.iter()) {
            data.push(eval_bin_add(x, y)?);
        }
        return Ok(Value::Matrix {
            field: f1.clone().or_else(|| f2.clone()),
            rows: *r1,
            cols: *c1,
            data,
        });
    }
    if matches!(lv, Value::GfElem { .. }) || matches!(rv, Value::GfElem { .. }) {
        let (a, b, deg, poly) = coerce_gf_pair(lv, rv)?;
        return Ok(Value::GfElem {
            val: (a ^ b) & math::gf_mask(deg),
            deg,
            poly,
        });
    }
    if matches!(lv, Value::ModInt { .. }) || matches!(rv, Value::ModInt { .. }) {
        let (a, b, m) = coerce_mod_pair(lv, rv)?;
        return Ok(Value::ModInt {
            val: math::mod_norm(&(a + b), &m),
            modulus: m,
        });
    }
    match (lv, rv) {
        (Value::Int(a), Value::Int(b)) => match a.checked_add(*b) {
            Some(s) => Ok(Value::Int(s)),
            None => Ok(bigint_to_value(BigInt::from(*a) + BigInt::from(*b))),
        },
        (Value::Byte(a), Value::Byte(b)) => Ok(Value::Int((*a as i128) + (*b as i128))),
        (Value::Byte(a), Value::Int(b)) => match (*a as i128).checked_add(*b) {
            Some(s) => Ok(Value::Int(s)),
            None => Ok(bigint_to_value(BigInt::from(*a) + BigInt::from(*b))),
        },
        (Value::Int(a), Value::Byte(b)) => match a.checked_add(*b as i128) {
            Some(s) => Ok(Value::Int(s)),
            None => Ok(bigint_to_value(BigInt::from(*a) + BigInt::from(*b))),
        },
        (Value::Float(_), _) | (_, Value::Float(_)) => Ok(Value::Float(
            value_to_f64(lv).map_err(ControlFlow::Error)?
                + value_to_f64(rv).map_err(ControlFlow::Error)?,
        )),
        (Value::Str(a), Value::Str(b)) => Ok(Value::Str(format!("{a}{b}"))),
        (Value::List(a), Value::List(b)) => {
            let mut out = a.clone();
            out.extend_from_slice(b);
            Ok(Value::List(out))
        }
        _ => Ok(bigint_to_value(
            value_to_bigint(lv).map_err(ControlFlow::Error)?
                + value_to_bigint(rv).map_err(ControlFlow::Error)?,
        )),
    }
}

#[inline(never)]
pub(crate) fn eval_bin_sub(lv: &Value, rv: &Value) -> Result<Value, ControlFlow> {
    reject_bool_arith("-", lv, rv)?;
    if let (Value::Set(a), Value::Set(b)) = (lv, rv) {
        return Ok(Value::Set(set_diff_values(a, b)));
    }
    if crypto::is_ec_point(lv) && crypto::is_ec_point(rv) {
        let neg = crypto::ec_neg(rv).map_err(ControlFlow::Error)?;
        return crypto::ec_add(lv, &neg).map_err(ControlFlow::Error);
    }
    if let (
        Value::Matrix {
            field: f1,
            rows: r1,
            cols: c1,
            data: d1,
        },
        Value::Matrix {
            field: f2,
            rows: r2,
            cols: c2,
            data: d2,
        },
    ) = (lv, rv)
    {
        if r1 != r2 || c1 != c2 {
            return Err(ControlFlow::Error(format!(
                "matrix sub shape mismatch: {r1}x{c1} - {r2}x{c2}"
            )));
        }
        let mut data = Vec::with_capacity(d1.len());
        for (x, y) in d1.iter().zip(d2.iter()) {
            data.push(eval_bin_sub(x, y)?);
        }
        return Ok(Value::Matrix {
            field: f1.clone().or_else(|| f2.clone()),
            rows: *r1,
            cols: *c1,
            data,
        });
    }
    if matches!(lv, Value::GfElem { .. }) || matches!(rv, Value::GfElem { .. }) {
        let (a, b, deg, poly) = coerce_gf_pair(lv, rv)?;
        return Ok(Value::GfElem {
            val: (a ^ b) & math::gf_mask(deg),
            deg,
            poly,
        });
    }
    if matches!(lv, Value::ModInt { .. }) || matches!(rv, Value::ModInt { .. }) {
        let (a, b, m) = coerce_mod_pair(lv, rv)?;
        return Ok(Value::ModInt {
            val: math::mod_norm(&(a - b), &m),
            modulus: m,
        });
    }
    match (lv, rv) {
        (Value::Int(a), Value::Int(b)) => match a.checked_sub(*b) {
            Some(s) => Ok(Value::Int(s)),
            None => Ok(bigint_to_value(BigInt::from(*a) - BigInt::from(*b))),
        },
        (Value::Byte(a), Value::Byte(b)) => Ok(Value::Int((*a as i128) - (*b as i128))),
        (Value::Byte(a), Value::Int(b)) => match (*a as i128).checked_sub(*b) {
            Some(s) => Ok(Value::Int(s)),
            None => Ok(bigint_to_value(BigInt::from(*a) - BigInt::from(*b))),
        },
        (Value::Int(a), Value::Byte(b)) => match a.checked_sub(*b as i128) {
            Some(s) => Ok(Value::Int(s)),
            None => Ok(bigint_to_value(BigInt::from(*a) - BigInt::from(*b))),
        },
        (Value::Float(_), _) | (_, Value::Float(_)) => Ok(Value::Float(
            value_to_f64(lv).map_err(ControlFlow::Error)?
                - value_to_f64(rv).map_err(ControlFlow::Error)?,
        )),
        _ => Ok(bigint_to_value(
            value_to_bigint(lv).map_err(ControlFlow::Error)?
                - value_to_bigint(rv).map_err(ControlFlow::Error)?,
        )),
    }
}

#[inline(never)]
pub(crate) fn eval_bin_mul(lv: &Value, rv: &Value) -> Result<Value, ControlFlow> {
    reject_bool_arith("*", lv, rv)?;
    if crypto::is_ec_point(lv) && crypto::is_ec_point(rv) {
        return crypto::ec_add(lv, rv).map_err(ControlFlow::Error);
    }
    if crypto::is_ec_point(lv) {
        let s = value_to_bigint(rv).map_err(ControlFlow::Error)?;
        return crypto::ec_scalar_mul(lv, &s).map_err(ControlFlow::Error);
    }
    if crypto::is_ec_point(rv) {
        let s = value_to_bigint(lv).map_err(ControlFlow::Error)?;
        return crypto::ec_scalar_mul(rv, &s).map_err(ControlFlow::Error);
    }
    // Matrix * Matrix
    if let (
        Value::Matrix {
            field: f1,
            rows: r1,
            cols: c1,
            data: d1,
        },
        Value::Matrix {
            field: f2,
            rows: r2,
            cols: c2,
            data: d2,
        },
    ) = (lv, rv)
    {
        if *c1 != *r2 {
            return Err(ControlFlow::Error(format!(
                "matrix mul shape mismatch: {r1}x{c1} * {r2}x{c2}"
            )));
        }
        let res_field = f1.clone().or_else(|| f2.clone());
        let mut out = Vec::with_capacity(r1 * c2);
        for r in 0..*r1 {
            for c in 0..*c2 {
                if *c1 == 0 {
                    out.push(zero_for_field(&res_field, d1.first()));
                } else {
                    let mut acc = eval_bin_mul(&d1[r * *c1], &d2[c])?;
                    for k in 1..*c1 {
                        let prod = eval_bin_mul(&d1[r * *c1 + k], &d2[k * *c2 + c])?;
                        acc = eval_bin_add(&acc, &prod)?;
                    }
                    out.push(acc);
                }
            }
        }
        return Ok(Value::Matrix {
            field: res_field,
            rows: *r1,
            cols: *c2,
            data: out,
        });
    }
    // Matrix * Vector (List or Bytes)
    if let Value::Matrix {
        field,
        rows,
        cols,
        data,
    } = lv
    {
        if let Value::List(_) | Value::Bytes(_) = rv {
            let raw_vec: Vec<Value> = match rv {
                Value::List(xs) => xs.clone(),
                Value::Bytes(bs) => bs.iter().map(|b| Value::Byte(*b)).collect(),
                _ => unreachable!(),
            };
            if raw_vec.len() != *cols {
                return Err(ControlFlow::Error(format!(
                    "matrix-vector mul shape mismatch: {rows}x{cols} * vec({})",
                    raw_vec.len()
                )));
            }
            let coerced_vec: Vec<Value> = match field {
                Some(fd)
                    if math::extract_gf_desc(fd).is_some()
                        || math::extract_mod_ring_desc(fd).is_some() =>
                {
                    raw_vec
                        .iter()
                        .map(|v| math::coerce_into_field_desc(fd, v))
                        .collect::<Result<Vec<_>, _>>()
                        .map_err(ControlFlow::Error)?
                }
                _ => raw_vec,
            };
            let mut out = Vec::with_capacity(*rows);
            for r in 0..*rows {
                if *cols == 0 {
                    out.push(zero_for_field(field, data.first()));
                } else {
                    let mut acc = eval_bin_mul(&data[r * *cols], &coerced_vec[0])?;
                    for c in 1..*cols {
                        let prod = eval_bin_mul(&data[r * *cols + c], &coerced_vec[c])?;
                        acc = eval_bin_add(&acc, &prod)?;
                    }
                    out.push(acc);
                }
            }
            return Ok(Value::List(out));
        }
        // Matrix * scalar
        let mut out = Vec::with_capacity(data.len());
        for cell in data {
            out.push(eval_bin_mul(cell, rv)?);
        }
        return Ok(Value::Matrix {
            field: field.clone(),
            rows: *rows,
            cols: *cols,
            data: out,
        });
    }
    // scalar * Matrix
    if let Value::Matrix {
        field,
        rows,
        cols,
        data,
    } = rv
    {
        let mut out = Vec::with_capacity(data.len());
        for cell in data {
            out.push(eval_bin_mul(lv, cell)?);
        }
        return Ok(Value::Matrix {
            field: field.clone(),
            rows: *rows,
            cols: *cols,
            data: out,
        });
    }
    if matches!(lv, Value::GfElem { .. }) || matches!(rv, Value::GfElem { .. }) {
        let (a, b, deg, poly) = coerce_gf_pair(lv, rv)?;
        return Ok(Value::GfElem {
            val: math::gf_mul_poly(a, b, deg, poly),
            deg,
            poly,
        });
    }
    if matches!(lv, Value::ModInt { .. }) || matches!(rv, Value::ModInt { .. }) {
        let (a, b, m) = coerce_mod_pair(lv, rv)?;
        return Ok(Value::ModInt {
            val: math::mod_norm(&(a * b), &m),
            modulus: m,
        });
    }
    match (lv, rv) {
        (Value::Int(a), Value::Int(b)) => match a.checked_mul(*b) {
            Some(p) => Ok(Value::Int(p)),
            None => Ok(bigint_to_value(BigInt::from(*a) * BigInt::from(*b))),
        },
        (Value::Byte(a), Value::Byte(b)) => Ok(Value::Int((*a as i128) * (*b as i128))),
        (Value::Byte(a), Value::Int(b)) => match (*a as i128).checked_mul(*b) {
            Some(p) => Ok(Value::Int(p)),
            None => Ok(bigint_to_value(BigInt::from(*a) * BigInt::from(*b))),
        },
        (Value::Int(a), Value::Byte(b)) => match a.checked_mul(*b as i128) {
            Some(p) => Ok(Value::Int(p)),
            None => Ok(bigint_to_value(BigInt::from(*a) * BigInt::from(*b))),
        },
        (Value::Float(_), _) | (_, Value::Float(_)) => Ok(Value::Float(
            value_to_f64(lv).map_err(ControlFlow::Error)?
                * value_to_f64(rv).map_err(ControlFlow::Error)?,
        )),
        _ => Ok(bigint_to_value(
            value_to_bigint(lv).map_err(ControlFlow::Error)?
                * value_to_bigint(rv).map_err(ControlFlow::Error)?,
        )),
    }
}

#[inline(never)]
pub(crate) fn eval_bin_div(lv: &Value, rv: &Value) -> Result<Value, ControlFlow> {
    reject_bool_arith("/", lv, rv)?;
    if matches!(lv, Value::GfElem { .. }) || matches!(rv, Value::GfElem { .. }) {
        let (a, b, deg, poly) = coerce_gf_pair(lv, rv)?;
        let b_inv = math::gf_inv_poly(b, deg, poly).map_err(ControlFlow::Error)?;
        return Ok(Value::GfElem {
            val: math::gf_mul_poly(a, b_inv, deg, poly),
            deg,
            poly,
        });
    }
    if matches!(lv, Value::ModInt { .. }) || matches!(rv, Value::ModInt { .. }) {
        let (a, b, m) = coerce_mod_pair(lv, rv)?;
        let b_inv = math::mod_inv_big(&b, &m).map_err(ControlFlow::Error)?;
        return Ok(Value::ModInt {
            val: math::mod_norm(&(a * b_inv), &m),
            modulus: m,
        });
    }
    match (lv, rv) {
        (Value::Float(_), _) | (_, Value::Float(_)) => {
            let d = value_to_f64(rv).map_err(ControlFlow::Error)?;
            if d == 0.0 {
                return Err(ControlFlow::Error("division by zero".to_string()));
            }
            Ok(Value::Float(value_to_f64(lv).map_err(ControlFlow::Error)? / d))
        }
        (Value::Int(a), Value::Int(b)) => {
            if *b == 0 {
                return Err(ControlFlow::Error("division by zero".to_string()));
            }
            // EVL-09: floor division, paired with floored modulo.
            // EVL-02: Avoid panic on `i128::MIN / -1` by promoting to BigInt on overflow.
            let (q, r) = match (a.checked_div(*b), a.checked_rem(*b)) {
                (Some(q), Some(r)) => (BigInt::from(q), BigInt::from(r)),
                _ => {
                    let ba = BigInt::from(*a);
                    let bb = BigInt::from(*b);
                    (&ba / &bb, &ba % &bb)
                }
            };
            let mut q_floor = q;
            if !r.is_zero() && (r.is_negative() != b.is_negative()) {
                q_floor -= BigInt::from(1u8);
            }
            Ok(bigint_to_value(q_floor))
        }
        _ => {
            let a = value_to_bigint(lv).map_err(ControlFlow::Error)?;
            let b = value_to_bigint(rv).map_err(ControlFlow::Error)?;
            if b.is_zero() {
                return Err(ControlFlow::Error("division by zero".to_string()));
            }
            let r = floor_mod_big(&a, &b);
            Ok(bigint_to_value((a - r) / b))
        }
    }
}

fn floor_mod_big(a: &BigInt, b: &BigInt) -> BigInt {
    let r = a % b;
    if !r.is_zero() && (r.is_negative() != b.is_negative()) {
        r + b
    } else {
        r
    }
}

#[inline(never)]
pub(crate) fn eval_bin_mod(lv: &Value, rv: &Value) -> Result<Value, ControlFlow> {
    reject_bool_arith("%", lv, rv)?;
    match (lv, rv) {
        (Value::Int(a), Value::Int(b)) => {
            if *b == 0 {
                return Err(ControlFlow::Error("modulo by zero".to_string()));
            }
            // EVL-09: floored modulo (same sign as divisor), paired with floor division.
            let r = match a.checked_rem(*b) {
                Some(r) => BigInt::from(r),
                None => BigInt::from(*a) % BigInt::from(*b),
            };
            let r_floor = if !r.is_zero() && (r.is_negative() != b.is_negative()) {
                r + BigInt::from(*b)
            } else {
                r
            };
            Ok(bigint_to_value(r_floor))
        }
        _ => {
            let a = value_to_bigint(lv).map_err(ControlFlow::Error)?;
            let b = value_to_bigint(rv).map_err(ControlFlow::Error)?;
            if b.is_zero() {
                return Err(ControlFlow::Error("modulo by zero".to_string()));
            }
            Ok(bigint_to_value(floor_mod_big(&a, &b)))
        }
    }
}

fn eval_matrix_inv(
    field: &Option<Box<Value>>,
    rows: usize,
    cols: usize,
    data: &[Value],
) -> Result<Value, ControlFlow> {
    if rows == 0 || rows != cols {
        return Err(ControlFlow::Error(format!(
            "matrix inverse requires a non-empty square matrix, got {rows}x{cols}"
        )));
    }
    let n = rows;
    let gf_info = field
        .as_deref()
        .and_then(math::extract_gf_desc)
        .or_else(|| {
            data.iter().find_map(|c| match c {
                Value::GfElem { deg, poly, .. } => Some((*deg, *poly)),
                _ => None,
            })
        });
    if let Some((deg, poly)) = gf_info {
        let mut aug = vec![vec![0u64; 2 * n]; n];
        for r in 0..n {
            for c in 0..n {
                let coerced =
                    math::coerce_to_gf(&data[r * n + c], deg, poly).map_err(ControlFlow::Error)?;
                if let Value::GfElem { val, .. } = coerced {
                    aug[r][c] = val;
                }
            }
            aug[r][n + r] = 1;
        }
        for col in 0..n {
            let Some(pivot_row) = (col..n).find(|&r| aug[r][col] != 0) else {
                return Err(ControlFlow::Error(format!(
                    "matrix is singular over GF(2^{deg})"
                )));
            };
            aug.swap(col, pivot_row);
            let inv_p = math::gf_inv_poly(aug[col][col], deg, poly).map_err(ControlFlow::Error)?;
            for j in 0..(2 * n) {
                aug[col][j] = math::gf_mul_poly(aug[col][j], inv_p, deg, poly);
            }
            for r in 0..n {
                if r == col || aug[r][col] == 0 {
                    continue;
                }
                let factor = aug[r][col];
                for j in 0..(2 * n) {
                    let prod = math::gf_mul_poly(factor, aug[col][j], deg, poly);
                    aug[r][j] ^= prod;
                }
            }
        }
        let mut inv_data = Vec::with_capacity(n * n);
        for row in &aug {
            for &val in &row[n..2 * n] {
                inv_data.push(Value::GfElem { val, deg, poly });
            }
        }
        return Ok(Value::Matrix {
            field: field
                .clone()
                .or_else(|| Some(Box::new(math::make_gf_field(deg, poly)))),
            rows: n,
            cols: n,
            data: inv_data,
        });
    }

    let mod_info = field
        .as_deref()
        .and_then(math::extract_mod_ring_desc)
        .or_else(|| {
            data.iter().find_map(|c| match c {
                Value::ModInt { modulus, .. } => Some(modulus.clone()),
                _ => None,
            })
        });
    if let Some(modulus) = mod_info {
        if !modulus.is_positive() {
            return Err(ControlFlow::Error(format!(
                "matrix inverse requires a positive modulus, got {modulus}"
            )));
        }
        let one = BigInt::from(1u8);
        let mut aug = vec![vec![BigInt::zero(); 2 * n]; n];
        for r in 0..n {
            for c in 0..n {
                let v = value_to_bigint(&data[r * n + c]).map_err(ControlFlow::Error)?;
                aug[r][c] = math::mod_norm(&v, &modulus);
            }
            aug[r][n + r] = math::mod_norm(&one, &modulus);
        }
        for col in 0..n {
            let mut chosen: Option<(usize, BigInt)> = None;
            for r in col..n {
                if let Ok(inv_p) = math::mod_inv_big(&aug[r][col], &modulus) {
                    chosen = Some((r, inv_p));
                    break;
                }
            }
            let Some((pivot_row, inv_p)) = chosen else {
                return Err(ControlFlow::Error(format!(
                    "matrix is singular modulo {modulus}"
                )));
            };
            aug.swap(col, pivot_row);
            for j in 0..(2 * n) {
                aug[col][j] = math::mod_norm(&(&aug[col][j] * &inv_p), &modulus);
            }
            for r in 0..n {
                if r == col || aug[r][col].is_zero() {
                    continue;
                }
                let factor = aug[r][col].clone();
                for j in 0..(2 * n) {
                    let sub = &aug[r][j] - &factor * &aug[col][j];
                    aug[r][j] = math::mod_norm(&sub, &modulus);
                }
            }
        }
        let mut inv_data = Vec::with_capacity(n * n);
        for row in &aug {
            for val in &row[n..2 * n] {
                inv_data.push(Value::ModInt {
                    val: val.clone(),
                    modulus: modulus.clone(),
                });
            }
        }
        return Ok(Value::Matrix {
            field: field
                .clone()
                .or_else(|| Some(Box::new(math::make_mod_ring(modulus)))),
            rows: n,
            cols: n,
            data: inv_data,
        });
    }

    // Fallback for plain numeric matrices: Gauss-Jordan over f64 with partial pivoting.
    let mut aug = vec![vec![0.0_f64; 2 * n]; n];
    for r in 0..n {
        for c in 0..n {
            aug[r][c] = value_to_f64(&data[r * n + c]).map_err(ControlFlow::Error)?;
        }
        aug[r][n + r] = 1.0;
    }
    for col in 0..n {
        let mut best_row = col;
        let mut best_abs = aug[col][col].abs();
        for (r, row) in aug.iter().enumerate().skip(col + 1) {
            if row[col].abs() > best_abs {
                best_abs = row[col].abs();
                best_row = r;
            }
        }
        if best_abs <= 1e-12 {
            return Err(ControlFlow::Error("matrix is singular".to_string()));
        }
        aug.swap(col, best_row);
        let pivot = aug[col][col];
        for j in 0..(2 * n) {
            aug[col][j] /= pivot;
        }
        for r in 0..n {
            if r == col {
                continue;
            }
            let factor = aug[r][col];
            if factor == 0.0 {
                continue;
            }
            for j in 0..(2 * n) {
                aug[r][j] -= factor * aug[col][j];
            }
        }
    }
    let mut inv_data = Vec::with_capacity(n * n);
    for row in &aug {
        for &val in &row[n..2 * n] {
            inv_data.push(Value::Float(val));
        }
    }
    Ok(Value::Matrix {
        field: None,
        rows: n,
        cols: n,
        data: inv_data,
    })
}

#[inline(never)]
pub(crate) fn eval_unary_inv(v: &Value) -> Result<Value, ControlFlow> {
    match v {
        Value::BuiltinFn(tag) => Ok(Value::BuiltinFn(format!("inv:{tag}"))),
        Value::Closure { .. } => Ok(Value::BuiltinFn("inv:<closure>".to_string())),
        Value::Matrix {
            field,
            rows,
            cols,
            data,
        } => eval_matrix_inv(field, *rows, *cols, data),
        other => eval_bin_pow(other, &Value::Int(-1)),
    }
}

#[inline(never)]
pub(crate) fn eval_bin_pow(lv: &Value, rv: &Value) -> Result<Value, ControlFlow> {
    reject_bool_arith("^", lv, rv)?;
    if matches!(lv, Value::BuiltinFn(_) | Value::Closure { .. } | Value::Matrix { .. }) {
        let is_neg_one = match rv {
            Value::Int(-1) => true,
            Value::BigInt(b) => *b == BigInt::from(-1),
            _ => false,
        };
        if is_neg_one {
            return eval_unary_inv(lv);
        }
    }
    if crypto::is_ec_point(lv) {
        let exp = value_to_bigint(rv).map_err(ControlFlow::Error)?;
        return crypto::ec_scalar_mul(lv, &exp).map_err(ControlFlow::Error);
    }
    if let Value::GfElem { val, deg, poly } = lv {
        let exp = value_to_bigint(rv).map_err(ControlFlow::Error)?;
        let res = math::gf_pow_poly(*val, &exp, *deg, *poly).map_err(ControlFlow::Error)?;
        return Ok(Value::GfElem {
            val: res,
            deg: *deg,
            poly: *poly,
        });
    }
    if let Value::ModInt { val, modulus } = lv {
        let exp = value_to_bigint(rv).map_err(ControlFlow::Error)?;
        let res = math::mod_pow_big(val, &exp, modulus).map_err(ControlFlow::Error)?;
        return Ok(Value::ModInt {
            val: res,
            modulus: modulus.clone(),
        });
    }
    match (lv, rv) {
        (Value::Float(a), _) => Ok(Value::Float(a.powf(value_to_f64(rv).map_err(ControlFlow::Error)?))),
        (_, Value::Float(b)) => Ok(Value::Float(value_to_f64(lv).map_err(ControlFlow::Error)?.powf(*b))),
        _ => {
            let base = value_to_bigint(lv).map_err(ControlFlow::Error)?;
            let exp = value_to_bigint(rv).map_err(ControlFlow::Error)?;
            if exp.is_negative() {
                return Ok(Value::Float(base.to_f64().unwrap_or(0.0).powf(exp.to_f64().unwrap_or(0.0))));
            }
            let e_u32 = exp
                .to_u32()
                .ok_or_else(|| ControlFlow::Error("exponent too large for non-modular pow".to_string()))?;
            Ok(bigint_to_value(base.pow(e_u32)))
        }
    }
}

#[inline(never)]
pub(crate) fn eval_bin_clmul(lv: &Value, rv: &Value) -> Result<Value, ControlFlow> {
    reject_bool_arith("clmul", lv, rv)?;
    let mut x = value_to_bigint(lv).map_err(ControlFlow::Error)?;
    let mut y = value_to_bigint(rv).map_err(ControlFlow::Error)?;
    let mut res = BigInt::zero();
    while !y.is_zero() {
        if (&y & BigInt::from(1)) == BigInt::from(1) {
            res ^= &x;
        }
        x <<= 1;
        y >>= 1;
    }
    Ok(bigint_to_value(res))
}

#[inline(never)]
pub(crate) fn eval_bin_xor(lv: &Value, rv: &Value) -> Result<Value, ControlFlow> {
    if let (Value::Bool(a), Value::Bool(b)) = (lv, rv) {
        return Ok(Value::Bool(a ^ b));
    }
    reject_bool_arith("xor", lv, rv)?;
    match (lv, rv) {
        (Value::Set(a), Value::Set(b)) => Ok(Value::Set(set_sym_diff_values(a, b))),
        (Value::List(a), Value::List(b)) => {
            if a.len() != b.len() {
                return Err(ControlFlow::Error(format!(
                    "xor list length mismatch: {} vs {}",
                    a.len(),
                    b.len()
                )));
            }
            let mut out = Vec::with_capacity(a.len());
            for (x, y) in a.iter().zip(b.iter()) {
                out.push(eval_bin_xor(x, y)?);
            }
            Ok(Value::List(out))
        }
        (Value::List(a), Value::Bytes(b)) => {
            if a.len() != b.len() {
                return Err(ControlFlow::Error(format!(
                    "xor length mismatch: list({}) vs bytes({})",
                    a.len(),
                    b.len()
                )));
            }
            let mut out = Vec::with_capacity(a.len());
            for (x, &byte) in a.iter().zip(b.iter()) {
                out.push(eval_bin_xor(x, &Value::Byte(byte))?);
            }
            Ok(Value::List(out))
        }
        (Value::Bytes(a), Value::List(b)) => {
            if a.len() != b.len() {
                return Err(ControlFlow::Error(format!(
                    "xor length mismatch: bytes({}) vs list({})",
                    a.len(),
                    b.len()
                )));
            }
            let mut out = Vec::with_capacity(a.len());
            for (&byte, y) in a.iter().zip(b.iter()) {
                out.push(eval_bin_xor(&Value::Byte(byte), y)?);
            }
            Ok(Value::List(out))
        }
        (
            Value::Matrix {
                field: f1,
                rows: r1,
                cols: c1,
                data: d1,
            },
            Value::Matrix {
                field: f2,
                rows: r2,
                cols: c2,
                data: d2,
            },
        ) => {
            if r1 != r2 || c1 != c2 {
                return Err(ControlFlow::Error(format!(
                    "matrix xor shape mismatch: {r1}x{c1} xor {r2}x{c2}"
                )));
            }
            let mut data = Vec::with_capacity(d1.len());
            for (x, y) in d1.iter().zip(d2.iter()) {
                data.push(eval_bin_xor(x, y)?);
            }
            Ok(Value::Matrix {
                field: f1.clone().or_else(|| f2.clone()),
                rows: *r1,
                cols: *c1,
                data,
            })
        }
        (Value::Bytes(a), Value::Bytes(b)) => text_bytes::xor_bytes_slice(a, b)
            .map(Value::Bytes)
            .map_err(ControlFlow::Error),
        (Value::Bytes(a), _) => {
            let b = bigint_to_be_bytes_fixed(&value_to_bigint(rv).map_err(ControlFlow::Error)?, a.len());
            text_bytes::xor_bytes_slice(a, &b)
                .map(Value::Bytes)
                .map_err(ControlFlow::Error)
        }
        (_, Value::Bytes(b)) => {
            let a = bigint_to_be_bytes_fixed(&value_to_bigint(lv).map_err(ControlFlow::Error)?, b.len());
            text_bytes::xor_bytes_slice(&a, b)
                .map(Value::Bytes)
                .map_err(ControlFlow::Error)
        }
        (Value::GfElem { .. }, _) | (_, Value::GfElem { .. }) => {
            let (a, b, deg, poly) = coerce_gf_pair(lv, rv)?;
            Ok(Value::GfElem {
                val: (a ^ b) & math::gf_mask(deg),
                deg,
                poly,
            })
        }
        (Value::Byte(a), Value::Byte(b)) => Ok(Value::Byte(a ^ b)),
        (Value::Byte(a), other) => {
            let b = other.as_u8().map_err(ControlFlow::Error)?;
            Ok(Value::Byte(a ^ b))
        }
        (other, Value::Byte(b)) => {
            let a = other.as_u8().map_err(ControlFlow::Error)?;
            Ok(Value::Byte(a ^ b))
        }
        (Value::Int(a), Value::Int(b)) => Ok(Value::Int(a ^ b)),
        _ => Ok(bigint_to_value(
            value_to_bigint(lv).map_err(ControlFlow::Error)?
                ^ value_to_bigint(rv).map_err(ControlFlow::Error)?,
        )),
    }
}

#[inline(never)]
pub(crate) fn eval_bin_bitand(lv: &Value, rv: &Value) -> Result<Value, ControlFlow> {
    reject_bool_arith("&", lv, rv)?;
    match (lv, rv) {
        (Value::Bytes(a), Value::Bytes(b)) => {
            let len = a.len().max(b.len());
            let mut out = vec![0u8; len];
            for i in 0..len {
                let av = if i >= len - a.len() { a[i - (len - a.len())] } else { 0 };
                let bv = if i >= len - b.len() { b[i - (len - b.len())] } else { 0 };
                out[i] = av & bv;
            }
            Ok(Value::Bytes(out))
        }
        (Value::GfElem { .. }, _) | (_, Value::GfElem { .. }) => {
            let (a, b, deg, poly) = coerce_gf_pair(lv, rv)?;
            Ok(Value::GfElem {
                val: (a & b) & math::gf_mask(deg),
                deg,
                poly,
            })
        }
        (Value::Byte(a), Value::Byte(b)) => Ok(Value::Byte(a & b)),
        (Value::Byte(a), other) => {
            let b = other.as_u8().map_err(ControlFlow::Error)?;
            Ok(Value::Byte(a & b))
        }
        (other, Value::Byte(b)) => {
            let a = other.as_u8().map_err(ControlFlow::Error)?;
            Ok(Value::Byte(a & b))
        }
        (Value::Int(a), Value::Int(b)) => Ok(Value::Int(a & b)),
        _ => Ok(bigint_to_value(
            value_to_bigint(lv).map_err(ControlFlow::Error)?
                & value_to_bigint(rv).map_err(ControlFlow::Error)?,
        )),
    }
}

#[inline(never)]
pub(crate) fn eval_bin_bitor(lv: &Value, rv: &Value) -> Result<Value, ControlFlow> {
    reject_bool_arith("|", lv, rv)?;
    match (lv, rv) {
        (Value::Bytes(a), Value::Bytes(b)) => {
            let len = a.len().max(b.len());
            let mut out = vec![0u8; len];
            for i in 0..len {
                let av = if i >= len - a.len() { a[i - (len - a.len())] } else { 0 };
                let bv = if i >= len - b.len() { b[i - (len - b.len())] } else { 0 };
                out[i] = av | bv;
            }
            Ok(Value::Bytes(out))
        }
        (Value::GfElem { .. }, _) | (_, Value::GfElem { .. }) => {
            let (a, b, deg, poly) = coerce_gf_pair(lv, rv)?;
            Ok(Value::GfElem {
                val: (a | b) & math::gf_mask(deg),
                deg,
                poly,
            })
        }
        (Value::Byte(a), Value::Byte(b)) => Ok(Value::Byte(a | b)),
        (Value::Byte(a), other) => {
            let b = other.as_u8().map_err(ControlFlow::Error)?;
            Ok(Value::Byte(a | b))
        }
        (other, Value::Byte(b)) => {
            let a = other.as_u8().map_err(ControlFlow::Error)?;
            Ok(Value::Byte(a | b))
        }
        (Value::Int(a), Value::Int(b)) => Ok(Value::Int(a | b)),
        _ => Ok(bigint_to_value(
            value_to_bigint(lv).map_err(ControlFlow::Error)?
                | value_to_bigint(rv).map_err(ControlFlow::Error)?,
        )),
    }
}

fn shift_rotate_count(rv: &Value, op: &str) -> Result<BigInt, ControlFlow> {
    let b = value_to_bigint(rv).map_err(ControlFlow::Error)?;
    if b.is_negative() {
        return Err(ControlFlow::Error(format!(
            "E_SHIFT_INVALID_COUNT: `{op}` count must be non-negative, got {b}"
        )));
    }
    Ok(b)
}

fn bounded_shift_count(b: &BigInt, width: usize, op: &str) -> Result<usize, ControlFlow> {
    if *b > BigInt::from(width) {
        return Err(ControlFlow::Error(format!(
            "E_SHIFT_INVALID_COUNT: `{op}` count {b} must be in 0..={width} (width-bounded)"
        )));
    }
    Ok(b.to_usize().unwrap_or(width))
}

fn bigint_shift_count(b: &BigInt, op: &str) -> Result<usize, ControlFlow> {
    const MAX_BIGINT_SHIFT: usize = 1_000_000;
    if *b > BigInt::from(MAX_BIGINT_SHIFT) {
        return Err(ControlFlow::Error(format!(
            "E_SHIFT_INVALID_COUNT: `{op}` count {b} exceeds limit {MAX_BIGINT_SHIFT}"
        )));
    }
    Ok(b.to_usize().unwrap_or(MAX_BIGINT_SHIFT))
}

#[inline(never)]
pub(crate) fn eval_bin_shl(lv: Value, rv: Value) -> Result<Value, ControlFlow> {
    let cb = shift_rotate_count(&rv, "<<")?;
    match lv {
        Value::Byte(a) => {
            let s = bounded_shift_count(&cb, 8, "<<")?;
            Ok(Value::Byte(if s >= 8 { 0 } else { a << s }))
        }
        Value::GfElem { val, deg, poly } => {
            let s = bounded_shift_count(&cb, deg as usize, "<<")?;
            let r = if s >= deg as usize {
                0
            } else {
                (val << s) & math::gf_mask(deg)
            };
            Ok(Value::GfElem { val: r, deg, poly })
        }
        Value::Bytes(bs) => {
            let width = bs.len() * 8;
            let s = bounded_shift_count(&cb, width, "<<")?;
            if s >= width {
                return Ok(Value::Bytes(vec![0u8; bs.len()]));
            }
            let mask = (BigInt::from(1u8) << width) - 1;
            let v = (BigInt::from_bytes_be(Sign::Plus, &bs) << s) & mask;
            Ok(Value::Bytes(bigint_to_be_bytes_fixed(&v, bs.len())))
        }
        Value::Int(a) => {
            let s = bounded_shift_count(&cb, 128, "<<")?;
            if s >= 128 {
                Ok(Value::Int(0))
            } else {
                Ok(Value::Int(((a as u128) << s) as i128))
            }
        }
        Value::BigInt(b) => {
            let s = bigint_shift_count(&cb, "<<")?;
            Ok(bigint_to_value(b << s))
        }
        other => Err(ControlFlow::Error(format!("'<<' unsupported for {}", other.type_name()))),
    }
}

#[inline(never)]
pub(crate) fn eval_bin_shr(lv: Value, rv: Value) -> Result<Value, ControlFlow> {
    let cb = shift_rotate_count(&rv, ">>")?;
    match lv {
        Value::Byte(a) => {
            let s = bounded_shift_count(&cb, 8, ">>")?;
            Ok(Value::Byte(if s >= 8 { 0 } else { a >> s }))
        }
        Value::GfElem { val, deg, poly } => {
            let s = bounded_shift_count(&cb, deg as usize, ">>")?;
            let r = if s >= deg as usize {
                0
            } else {
                (val >> s) & math::gf_mask(deg)
            };
            Ok(Value::GfElem { val: r, deg, poly })
        }
        Value::Bytes(bs) => {
            let width = bs.len() * 8;
            let s = bounded_shift_count(&cb, width, ">>")?;
            if s >= width {
                return Ok(Value::Bytes(vec![0u8; bs.len()]));
            }
            let v = BigInt::from_bytes_be(Sign::Plus, &bs) >> s;
            Ok(Value::Bytes(bigint_to_be_bytes_fixed(&v, bs.len())))
        }
        Value::Int(a) => {
            let s = bounded_shift_count(&cb, 128, ">>")?;
            if s >= 128 {
                Ok(Value::Int(if a < 0 { -1 } else { 0 }))
            } else {
                Ok(Value::Int(a >> s))
            }
        }
        Value::BigInt(b) => {
            let s = bigint_shift_count(&cb, ">>")?;
            Ok(bigint_to_value(b >> s))
        }
        other => Err(ControlFlow::Error(format!("'>>' unsupported for {}", other.type_name()))),
    }
}

#[inline(never)]
pub(crate) fn eval_bin_rotl(lv: Value, rv: Value) -> Result<Value, ControlFlow> {
    let cb = shift_rotate_count(&rv, "<<<")?;
    match lv {
        Value::Byte(a) => {
            let s = bounded_shift_count(&cb, 8, "<<<")?;
            Ok(Value::Byte(a.rotate_left((s % 8) as u32)))
        }
        Value::GfElem { val, deg, poly } => {
            let s = bounded_shift_count(&cb, deg as usize, "<<<")?;
            Ok(Value::GfElem {
                val: math::gf_rotl(val, deg, s as i128),
                deg,
                poly,
            })
        }
        Value::Bytes(bs) => {
            let width = bs.len() * 8;
            let s = bounded_shift_count(&cb, width, "<<<")?;
            Ok(Value::Bytes(rot_bytes_left(&bs, s % width.max(1))))
        }
        Value::Int(a) => {
            let s = bounded_shift_count(&cb, 128, "<<<")?;
            Ok(Value::Int(((a as u128).rotate_left((s % 128) as u32)) as i128))
        }
        other => Err(ControlFlow::Error(format!("'<<<' unsupported for {}", other.type_name()))),
    }
}

#[inline(never)]
pub(crate) fn eval_bin_rotr(lv: Value, rv: Value) -> Result<Value, ControlFlow> {
    let cb = shift_rotate_count(&rv, ">>>")?;
    match lv {
        Value::Byte(a) => {
            let s = bounded_shift_count(&cb, 8, ">>>")?;
            Ok(Value::Byte(a.rotate_right((s % 8) as u32)))
        }
        Value::GfElem { val, deg, poly } => {
            let s = bounded_shift_count(&cb, deg as usize, ">>>")?;
            Ok(Value::GfElem {
                val: math::gf_rotr(val, deg, s as i128),
                deg,
                poly,
            })
        }
        Value::Bytes(bs) => {
            let width = bs.len() * 8;
            let s = bounded_shift_count(&cb, width, ">>>")?;
            Ok(Value::Bytes(rot_bytes_right(&bs, s % width.max(1))))
        }
        Value::Int(a) => {
            let s = bounded_shift_count(&cb, 128, ">>>")?;
            Ok(Value::Int(((a as u128).rotate_right((s % 128) as u32)) as i128))
        }
        other => Err(ControlFlow::Error(format!("'>>>' unsupported for {}", other.type_name()))),
    }
}

#[inline(never)]
pub(crate) fn eval_bin_concat(lv: &Value, rv: &Value) -> Result<Value, ControlFlow> {
    match (lv, rv) {
        (Value::List(a), Value::List(b)) => {
            let mut out = a.clone();
            out.extend_from_slice(b);
            Ok(Value::List(out))
        }
        (Value::Str(a), Value::Str(b)) => Ok(Value::Str(format!("{a}{b}"))),
        _ => {
            let mut out = value_to_bytes_compact(lv).map_err(ControlFlow::Error)?;
            out.extend_from_slice(&value_to_bytes_compact(rv).map_err(ControlFlow::Error)?);
            Ok(Value::Bytes(out))
        }
    }
}

#[inline(never)]
pub(crate) fn eval_bin_inter(lv: &Value, rv: &Value) -> Result<Value, ControlFlow> {
    let (Value::Set(a) | Value::List(a), Value::Set(b) | Value::List(b)) = (lv, rv) else {
        return Err(ControlFlow::Error("inter expects sets/lists".to_string()));
    };
    let both_lists = matches!(lv, Value::List(_)) && matches!(rv, Value::List(_));
    let b_keys: HashSet<String> = b.iter().map(value_key_string).collect();
    let mut seen = HashSet::with_capacity(a.len().min(b_keys.len()));
    let mut out = Vec::with_capacity(a.len().min(b_keys.len()));
    for x in a {
        let k = value_key_string(x);
        if b_keys.contains(&k) && seen.insert(k) {
            out.push(x.clone());
        }
    }
    Ok(if both_lists { Value::List(out) } else { Value::Set(out) })
}

#[inline(never)]
pub(crate) fn eval_bin_union(lv: &Value, rv: &Value) -> Result<Value, ControlFlow> {
    let (Value::Set(a) | Value::List(a), Value::Set(b) | Value::List(b)) = (lv, rv) else {
        return Err(ControlFlow::Error("union expects sets/lists".to_string()));
    };
    let both_lists = matches!(lv, Value::List(_)) && matches!(rv, Value::List(_));
    let mut seen = HashSet::with_capacity(a.len() + b.len());
    let mut out = Vec::with_capacity(a.len() + b.len());
    for x in a.iter().chain(b.iter()) {
        if seen.insert(value_key_string(x)) {
            out.push(x.clone());
        }
    }
    Ok(if both_lists { Value::List(out) } else { Value::Set(out) })
}

#[inline(never)]
pub(crate) fn eval_bin_in(lv: &Value, rv: &Value) -> Result<Value, ControlFlow> {
    match rv {
        Value::Set(xs) | Value::List(xs) | Value::Tuple(xs) => {
            Ok(Value::Bool(xs.iter().any(|x| values_equal(lv, x))))
        }
        Value::Map(m) => {
            let k = match lv {
                Value::Str(s) => s.clone(),
                other => other.to_display_string(),
            };
            Ok(Value::Bool(m.contains_key(&k)))
        }
        Value::Str(hay) => Ok(Value::Bool(hay.contains(lv.as_str().map_err(ControlFlow::Error)?))),
        Value::Lattice(lat) => {
            let elems = match lv {
                Value::List(xs) | Value::Tuple(xs) => xs,
                other => {
                    return Err(ControlFlow::Error(format!(
                        "'in' Lattice expects integer List/Tuple on LHS, got {}",
                        other.type_name()
                    )));
                }
            };
            if elems.len() != lat.dim {
                return Ok(Value::Bool(false));
            }
            let mut vec = Vec::with_capacity(elems.len());
            for x in elems {
                match value_to_bigint(x) {
                    Ok(bi) => vec.push(bi),
                    Err(_) => return Ok(Value::Bool(false)),
                }
            }
            Ok(Value::Bool(proofoven_lattice::contains(&lat.rows(), &vec)))
        }
        other => Err(ControlFlow::Error(format!("'in' unsupported for RHS {}", other.type_name()))),
    }
}

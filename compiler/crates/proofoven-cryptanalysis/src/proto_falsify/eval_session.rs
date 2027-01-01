use crate::witness::AttackWitness;
use proofoven_eval::{EvalOptions, EvalSession, Value};
use proofoven_syntax::{ImportItem, SourceFile, Span, Spanned, TopDecl};

use super::keyspace::splitmix64;

// ---------------------------------------------------------------------------
// 5. Evaluator-Backed Cipher Cryptanalysis Engine (Kerckhoffs-Honest)
// ---------------------------------------------------------------------------
//
// Zero name-based triggers: every `.oven` function is judged strictly by
// executing it in `proofoven-eval` and independently verifying every recovered
// key or distinguisher on fresh inputs (`reexecuted_verified: true`).

pub(super) const CA_EVAL_MAX_STEPS: usize = 200_000;
pub(super) const CA_DISCOVERY_MAX_STEPS: usize = 25_000;
pub(super) const CA_FEISTEL_INT_FN: &str = "__ca_splitmix64_f";
pub(super) const CA_FEISTEL_RO_NAME: &str = "__ca_feistel_prf";

/// Per-run randomized probe RNG (Spec 16 AT-05/D4).  The run seed comes from
/// OS entropy unless the caller supplied `--seed <n>` or a test seed.
#[derive(Clone, Debug)]
pub(super) struct ProbeRng {
    state: u64,
}

impl ProbeRng {
    pub(super) fn new(seed: u64) -> Self {
        Self {
            state: splitmix64(seed ^ 0xA076_1D64_78BD_642F),
        }
    }
    pub(super) fn next(&mut self) -> u64 {
        let v = splitmix64(self.state);
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        v
    }
    pub(super) fn range(&mut self, n: u64) -> u64 {
        if n == 0 { 0 } else { self.next() % n }
    }
    pub(super) fn range_usize(&mut self, n: usize) -> usize {
        if n == 0 { 0 } else { (self.next() as usize) % n }
    }
    pub(super) fn bytes(&mut self, len: usize) -> Vec<u8> {
        (0..len).map(|_| (self.next() & 0xff) as u8).collect()
    }
    pub(super) fn z26_vec(&mut self, len: usize) -> Vec<u8> {
        (0..len).map(|_| (self.next() % 26) as u8).collect()
    }
    pub(super) fn permutation26(&mut self) -> Vec<u8> {
        let mut v: Vec<u8> = (0..26).collect();
        for i in (1..26).rev() {
            let j = (self.next() as usize) % (i + 1);
            v.swap(i, j);
        }
        v
    }
}

#[derive(Debug, Clone)]
pub(super) enum CallFailure {
    /// Evaluator step/time budget exhausted, or an internal runtime error that
    /// prevents deciding whether the target is broken (AT-06).
    Inconclusive(String),
    /// Probe argument shape did not match the candidate function signature.
    ShapeMismatch,
}

pub(super) enum ProbeOutcome {
    Witness(AttackWitness),
    DecryptHelper,
    NoMatch,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum FeistelRep {
    Int,
    Bytes8,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum FeistelShape {
    LRF,
    FBlockKeys,
    BlockFKeys,
    BlockKeysF,
    LRFKeys,
    FLRKeys,
    BlockKeys,
    KeysBlock,
    LRKeys,
    LR,
    BlockOnly,
}

#[derive(Debug, Clone)]
pub(super) struct FeistelCandidate {
    /// Bare display name used in witness text / claim scoping.
    pub(super) name: String,
    /// Canonical qualified dispatch name used for proofoven-eval calls.
    pub(super) dispatch_name: String,
    /// Scheme provenance for witness naming (`scheme `Qualified``).
    pub(super) scheme_note: String,
    pub(super) span: Span,
    pub(super) shape: FeistelShape,
    pub(super) rep: FeistelRep,
    pub(super) rkey_len: usize,
    pub(super) rkeys: [u64; 8],
}

#[derive(Debug, Clone, Copy)]
pub(super) struct EcbMode {
    pub(super) use_bytes: bool,
    pub(super) swapped: bool,
}

fn filter_ast_for_fallback(items: &[Spanned<TopDecl>]) -> Vec<Spanned<TopDecl>> {
    let mut kept = Vec::new();
    for item in items {
        match &item.node {
            TopDecl::Stmt(_) => {}
            TopDecl::Import(imps) => {
                let std_only: Vec<ImportItem> = imps
                    .iter()
                    .filter(|im| im.path.first().map(|s| s.as_str()) == Some("std"))
                    .cloned()
                    .collect();
                if !std_only.is_empty() {
                    kept.push(Spanned::new(TopDecl::Import(std_only), item.span));
                }
            }
            TopDecl::Module {
                attrs,
                name,
                params,
                body,
            } => {
                kept.push(Spanned::new(
                    TopDecl::Module {
                        attrs: attrs.clone(),
                        name: name.clone(),
                        params: params.clone(),
                        body: filter_ast_for_fallback(body),
                    },
                    item.span,
                ));
            }
            TopDecl::Scheme {
                attrs,
                name,
                params,
                kinds,
                bounds,
                body,
            } => {
                kept.push(Spanned::new(
                    TopDecl::Scheme {
                        attrs: attrs.clone(),
                        name: name.clone(),
                        params: params.clone(),
                        kinds: kinds.clone(),
                        bounds: bounds.clone(),
                        body: filter_ast_for_fallback(body),
                    },
                    item.span,
                ));
            }
            _ => kept.push(item.clone()),
        }
    }
    kept
}

pub(super) fn build_eval_session(ast: &SourceFile, seed: u64) -> EvalSession {
    let make_session = || {
        let opts = EvalOptions {
            seed,
            max_steps: CA_EVAL_MAX_STEPS,
            allow_io: false,
            ..EvalOptions::default()
        };
        let mut s = EvalSession::new(opts);
        s.suppress_logs = true;
        s
    };

    let mut session = make_session();
    if session.load_file(ast).is_err() {
        // Fallback: load all declarations while skipping failing top-level statements / non-std imports.
        session = make_session();
        let filtered = SourceFile {
            source: ast.source.clone(),
            items: filter_ast_for_fallback(&ast.items),
        };
        let _ = session.load_file(&filtered);
    }

    // Register a per-run randomized 64-bit nonlinear round function for Feistel probing.
    let mut rng = ProbeRng::new(seed ^ 0xFE15_7E1A_0000_0001);
    let c1 = rng.next() | 1;
    let c2 = rng.next() | 1;
    let c3 = rng.next() | 1;
    let c4 = rng.next() | 1;
    let helper_src = format!(
        "fn {CA_FEISTEL_INT_FN}(x, k = 0):\n  z = (x + k * 0x{c1:016x} + 0x{c2:016x}) & 0xffffffffffffffff\n  z = ((z xor (z >> 30)) * 0x{c3:016x}) & 0xffffffffffffffff\n  z = ((z xor (z >> 27)) * 0x{c4:016x}) & 0xffffffffffffffff\n  return (z xor (z >> 31)) & 0xffffffffffffffff\n"
    );
    if let Ok(helper_ast) = proofoven_syntax::parse(&helper_src) {
        let _ = session.load_file(&helper_ast);
    }
    session
        .stub_output_bytes
        .insert(CA_FEISTEL_RO_NAME.to_string(), 8);
    session
}

fn classify_call_error(msg: &str) -> CallFailure {
    let low = msg.to_ascii_lowercase();
    if low.contains("step limit")
        || low.contains("budget")
        || low.contains("timeout")
        || low.contains("timed out")
        || low.contains("exceeded")
    {
        return CallFailure::Inconclusive(msg.to_string());
    }
    // Probe argument shape / arity / type mismatch: this simply means the probe
    // family does not apply to the candidate.
    if low.contains("argument")
        || low.contains("arity")
        || low.contains("expected")
        || low.contains("type")
        || low.contains("cannot convert")
        || low.contains("not callable")
        || low.contains("not found")
        || low.contains("undefined")
        || low.contains("unknown")
        || low.contains("unsupported for")
        || low.contains("mismatch")
        || low.contains("wrong type")
        || low.contains("does not fit")
        || low.contains("requires")
        || low.contains("out of bounds")
        || low.contains("out of range")
        || low.contains("index")
        || low.contains("cannot slice")
        || low.contains("cannot index")
        || low.contains("cannot destructure")
        || low.contains("cannot compare")
        || low.contains("cannot iterate")
        || low.contains("not a tuple")
        || low.contains("not a list")
        || low.contains("unsupported")
    {
        return CallFailure::ShapeMismatch;
    }
    CallFailure::Inconclusive(msg.to_string())
}

pub(super) fn call_fn_with_budget(
    session: &mut EvalSession,
    name: &str,
    args: Vec<Value>,
    max_steps: usize,
) -> Result<Value, CallFailure> {
    let prev_max = session.opts.max_steps;
    session.opts.max_steps = max_steps;
    session.reset_step_budget();
    let res = session.call_fn(name, args);
    session.opts.max_steps = prev_max;
    if session.scopes.len() > 1 {
        session.scopes.truncate(1);
        session.frame_bases.clear();
        session.frame_bases.push(0);
    }
    // Never mask step-limit exhaustion as `ShapeMismatch` (`AUD-CA-25`).
    res.map_err(|msg| classify_call_error(&msg))
}

pub(super) fn call_fn_bounded(
    session: &mut EvalSession,
    name: &str,
    args: Vec<Value>,
) -> Result<Value, CallFailure> {
    call_fn_with_budget(session, name, args, CA_EVAL_MAX_STEPS)
}


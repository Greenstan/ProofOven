use serde::{Deserialize, Serialize};

use crate::symbolic_msr::{Subst, Term};

use super::biterm::BiTerm;
use super::recipe::{Recipe, StaticDiffWitness};

/// A single sequential action in a bi-process thread.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum BiAction {
    /// Sample a fresh secret nonce (same fresh identity on both sides).
    New { var: String },
    /// Sample a fresh secret nonce with distinct names on Left vs Right (e.g. unlinkability).
    NewDiff {
        var: String,
        left_name: String,
        right_name: String,
    },
    /// Deterministic local binding `let var = expr`.
    Let { var: String, expr: BiTerm },
    /// Output `msg` to public network channel `channel` (appends to frame + static check).
    Out { channel: String, msg: BiTerm },
    /// Receive an active attacker-crafted message into `var`, optionally matching `pattern`.
    In {
        channel: String,
        var: String,
        pattern: Option<BiTerm>,
    },
    /// Guard checking `lhs == rhs` (or `lhs != rhs` when `negate == true`).
    /// Divergent truth value between Left and Right is an immediate observational violation.
    Guard {
        lhs: BiTerm,
        rhs: BiTerm,
        negate: bool,
    },
    /// Protocol event marker (recorded in traces; commutes under POR).
    Event { label: String, args: Vec<BiTerm> },
    /// Conditional branch: diverges observationally if Left and Right take different branches
    /// with distinct observable effects.
    IfElse {
        lhs: BiTerm,
        rhs: BiTerm,
        then_branch: Vec<BiAction>,
        else_branch: Vec<BiAction>,
    },
}

/// A concurrent protocol role/session thread inside a `BiProcess`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BiThread {
    pub id: String,
    pub actions: Vec<BiAction>,
}

impl BiThread {
    pub fn new(id: impl Into<String>, actions: Vec<BiAction>) -> Self {
        Self {
            id: id.into(),
            actions,
        }
    }
}

/// A complete `diff[left, right]` bi-process specification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BiProcess {
    pub name: String,
    pub public_names: Vec<String>,
    pub initial_frame: Vec<BiTerm>,
    pub threads: Vec<BiThread>,
    pub enable_pairings: bool,
}

impl BiProcess {
    pub fn new(name: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            public_names: Vec::new(),
            initial_frame: Vec::new(),
            threads: Vec::new(),
            enable_pairings: false,
        }
    }

    pub fn with_public_names(mut self, names: impl IntoIterator<Item = impl Into<String>>) -> Self {
        self.public_names = names.into_iter().map(Into::into).collect();
        self
    }

    pub fn with_initial_frame(mut self, frame: Vec<BiTerm>) -> Self {
        self.initial_frame = frame;
        self
    }

    pub fn with_threads(mut self, threads: Vec<BiThread>) -> Self {
        self.threads = threads;
        self
    }

    pub fn with_pairings(mut self, enable: bool) -> Self {
        self.enable_pairings = enable;
        self
    }
}

/// Explicit deterministic safety and performance budgets for trace-equivalence search.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct EquivBudget {
    /// Maximum search-tree states expanded before returning `Inconclusive`.
    pub max_nodes: usize,
    /// Maximum trace depth (number of thread actions executed).
    pub max_depth: usize,
    /// Approximate memory ceiling in megabytes before returning `Inconclusive`.
    pub max_mem_mb: usize,
    /// Wall-clock timeout in milliseconds (enforced on native targets).
    pub timeout_ms: u64,
    /// Maximum number of candidate attacker recipes explored per `In` step.
    pub max_recipes_per_input: usize,
    /// Maximum AST node count of any symbolic term (guards cyclic/exponential terms).
    pub max_term_size: usize,
    /// Maximum derived terms kept in a single static-equivalence closure.
    pub max_static_terms: usize,
    /// Enable sound DeepSec-style Partial-Order Reduction (negative/positive phase compression).
    pub use_por: bool,
}

impl Default for EquivBudget {
    fn default() -> Self {
        Self {
            max_nodes: 5_000,
            max_depth: 48,
            max_mem_mb: 64,
            timeout_ms: 5_000,
            max_recipes_per_input: 24,
            max_term_size: 256,
            max_static_terms: 192,
            use_por: true,
        }
    }
}

/// A single recorded step in a distinguishing attack trace.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TraceStep {
    pub thread_id: String,
    pub action_kind: String,
    pub detail: String,
    pub input_recipe: Option<Recipe>,
}

/// Classification of how the attacker distinguishes `left` from `right`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum DistinguishKind {
    /// Static equivalence failure on the output bi-frame (concrete recipe test).
    StaticEquivalence(StaticDiffWitness),
    /// A protocol `Guard` or `IfElse` evaluated differently on Left vs Right.
    BranchDivergence {
        thread_id: String,
        reason: String,
        left_passed: bool,
        right_passed: bool,
    },
    /// An `In` pattern matched the attacker's recipe on one side and failed on the other.
    InputPatternDivergence {
        thread_id: String,
        recipe: Recipe,
        left_matched: bool,
        right_matched: bool,
    },
}

/// Complete, concretely re-executed distinguishing attack trace.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DistinguishingTrace {
    pub protocol_name: String,
    pub steps: Vec<TraceStep>,
    pub kind: DistinguishKind,
    pub left_frame: Vec<Term>,
    pub right_frame: Vec<Term>,
    pub nodes_explored: usize,
    pub reexecuted_verified: bool,
    pub summary: String,
}

/// Final verdict of the observational / trace-equivalence verifier.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum EquivVerdict {
    Equivalent {
        nodes_explored: usize,
        max_depth_reached: usize,
        states_pruned_por: usize,
        static_checks: usize,
    },
    Distinguished(DistinguishingTrace),
    Inconclusive {
        reason: String,
        nodes_explored: usize,
    },
}

#[derive(Debug, Clone)]
pub(super) struct ThreadState {
    pub(super) id: String,
    pub(super) remaining: Vec<BiAction>,
    pub(super) left_env: Subst,
    pub(super) right_env: Subst,
    pub(super) blocked: bool,
}

#[derive(Debug, Clone)]
pub(super) struct SearchState {
    pub(super) threads: Vec<ThreadState>,
    pub(super) left_frame: Vec<Term>,
    pub(super) right_frame: Vec<Term>,
    pub(super) next_fresh_id: u32,
    pub(super) depth: usize,
    pub(super) trace: Vec<TraceStep>,
}

impl SearchState {
    pub(super) fn canonical_key(&self) -> (Vec<(Vec<BiAction>, bool, Subst, Subst)>, Vec<Term>, Vec<Term>) {
        let ts = self
            .threads
            .iter()
            .map(|t| {
                (
                    t.remaining.clone(),
                    t.blocked,
                    t.left_env.clone(),
                    t.right_env.clone(),
                )
            })
            .collect();
        (ts, self.left_frame.clone(), self.right_frame.clone())
    }

    pub(super) fn approx_bytes(&self) -> usize {
        let frame_bytes: usize = self
            .left_frame
            .iter()
            .chain(self.right_frame.iter())
            .map(|t| t.size() * 32)
            .sum();
        let thread_bytes: usize = self
            .threads
            .iter()
            .map(|t| {
                64 + t.remaining.len() * 48
                    + (t.left_env.len() + t.right_env.len()) * 64
            })
            .sum();
        128 + frame_bytes + thread_bytes + self.trace.len() * 80
    }
}

pub(super) struct WallClock {
    #[cfg(not(target_arch = "wasm32"))]
    start: std::time::Instant,
    #[cfg(target_arch = "wasm32")]
    _dummy: (),
}

impl WallClock {
    pub(super) fn now() -> Self {
        Self {
            #[cfg(not(target_arch = "wasm32"))]
            start: std::time::Instant::now(),
            #[cfg(target_arch = "wasm32")]
            _dummy: (),
        }
    }

    pub(super) fn elapsed_ms(&self) -> u64 {
        #[cfg(not(target_arch = "wasm32"))]
        {
            self.start.elapsed().as_millis() as u64
        }
        #[cfg(target_arch = "wasm32")]
        {
            0
        }
    }
}

pub(super) enum StepOutcome {
    NextStates(Vec<SearchState>),
    Distinguished(DistinguishingTrace),
    BudgetExceeded(String),
}

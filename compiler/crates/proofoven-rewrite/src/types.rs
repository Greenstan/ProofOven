use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum RewriteStratum {
    /// Stratum 1: Pure algebraic, bitwise, MBA, modular, and group identities.
    Algebraic,
    /// Stratum 2: Bijective / uniform distribution, IT masking, ITree & relational frame rewrites (guarded).
    Distributional,
    /// Stratum 3: Oracle / ROM / presampling tape / H-Coeff / Indiff equivalences (guarded).
    OracleRom,
    /// Stratum 4: SSP Package, AGM/GGM & Game-Hop structural laws.
    PackageHop,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RewriteRuleMeta {
    pub id: String,
    pub stratum: RewriteStratum,
    pub lhs_pattern: String,
    pub rhs_pattern: String,
    pub side_condition: String,
    pub lean_theorem: String,
    pub blake3_hash: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RewriteStep {
    pub rule_id: String,
    pub direction: String, // "forward" | "backward"
    pub before: String,
    pub after: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RewriteProofTrace {
    pub lhs: String,
    pub rhs: String,
    pub steps: Vec<RewriteStep>,
    pub used_rules: Vec<String>,
    pub replayed_valid: bool,
    /// When `true`, `steps` is a valid forward-closed rewrite chain proving `rhs ->* lhs`
    /// (symmetry of equivalence), avoiding unsound backward metavariable-introducing steps.
    #[serde(default)]
    pub reversed: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum EquivOutcome {
    Proved(RewriteProofTrace),
    NotEquivalent { reason: String },
    BudgetExhausted { nodes: usize, iterations: usize, reason: String },
    SideConditionRejected { rule_id: String, code: String, reason: String },
}

/// Default memory ceiling for e-graph saturation (64 MiB).
pub const DEFAULT_MAX_MEM_BYTES: usize = 64 * 1024 * 1024;

fn default_max_mem_bytes() -> usize {
    DEFAULT_MAX_MEM_BYTES
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct EggBudget {
    pub node_limit: usize,
    pub iter_limit: usize,
    pub time_limit_ms: u64,
    #[serde(default = "default_max_mem_bytes")]
    pub max_mem_bytes: usize,
}

impl EggBudget {
    /// Construct an `EggBudget` with explicit node, memory, iteration, and wall-time ceilings.
    pub const fn with_ceilings(
        max_nodes: usize,
        max_mem_bytes: usize,
        iter_limit: usize,
        time_limit_ms: u64,
    ) -> Self {
        Self {
            node_limit: max_nodes,
            iter_limit,
            time_limit_ms,
            max_mem_bytes,
        }
    }

    /// Alias accessor for `node_limit` (`max_nodes`).
    pub const fn max_nodes(&self) -> usize {
        self.node_limit
    }
}

impl Default for EggBudget {
    fn default() -> Self {
        Self {
            node_limit: 10_000,
            iter_limit: 40,
            time_limit_ms: 1_500,
            max_mem_bytes: DEFAULT_MAX_MEM_BYTES,
        }
    }
}

/// Output of `simplify_mba` Mixed Boolean-Arithmetic e-graph simplification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MbaSimplification {
    pub original: String,
    pub simplified: String,
    pub original_ast_size: usize,
    pub simplified_ast_size: usize,
    pub nodes_used: usize,
    pub iterations: usize,
    pub trace: Option<RewriteProofTrace>,
}

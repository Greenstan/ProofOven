use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum RewriteStratum {
    /// Stratum 1: Pure algebraic, bitwise, modular, and group identities.
    Algebraic,
    /// Stratum 2: Bijective / uniform distribution & IT masking rewrites (guarded).
    Distributional,
    /// Stratum 3: Oracle / ROM / presampling tape equivalences (guarded).
    OracleRom,
    /// Stratum 4: SSP Package & Game-Hop structural laws.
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
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum EquivOutcome {
    Proved(RewriteProofTrace),
    NotEquivalent { reason: String },
    BudgetExhausted { nodes: usize, iterations: usize, reason: String },
    SideConditionRejected { rule_id: String, code: String, reason: String },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct EggBudget {
    pub node_limit: usize,
    pub iter_limit: usize,
    pub time_limit_ms: u64,
}

impl Default for EggBudget {
    fn default() -> Self {
        Self {
            node_limit: 10_000,
            iter_limit: 40,
            time_limit_ms: 1_500,
        }
    }
}

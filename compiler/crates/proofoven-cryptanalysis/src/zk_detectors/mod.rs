//! 3-tier AC4-style F_p + SAT dual-witness ZK circuit verifier and concurrent ROS protocol detector.
//!
//! Tier 1: Exact sparse Gauss-Jordan RREF over F_p (`solve_linear_fp_system`) catching both
//!         rank-deficient / linearly dependent systems and over-constrained inconsistent systems.
//! Tier 2: AC4 input-dependent rank drops (`E_ZK_INPUT_RANK_DROP`) and quadratic multi-root
//!         indeterminacy (`E_ZK_QUADRATIC_MULTIROOT`) with concrete mod-p AST re-evaluation.
//! Tier 3: Boolean / bit-decomposition dual-witness verification (`verify_boolean_gadget_uniqueness`)
//!         via `proofoven-solver` QF_BV bit-blasting with SAT dual-witness extraction and
//!         LRAT-certified uniqueness on UNSAT.

use num_bigint::BigInt;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

mod analyze;
mod analyze_checks;
mod analyze_tier1;
mod analyze_tier2;
mod ast_utils;
mod boolean_bv;
mod boolean_gadget;
mod circuit_branches;
mod circuit_collect;
mod circuit_exprs;
mod field_fp;
mod fn_constraints;
mod fp_eval;
mod linear_fp;
mod range_helpers;
mod ros_detector;
mod scope;
mod tier2_helpers;
mod witness_synth;

pub use boolean_gadget::verify_boolean_gadget_uniqueness;
pub use linear_fp::solve_linear_fp_system;
pub use ros_detector::ConcurrentRosDetector;
pub use scope::UnderConstrainedCircuitDetector;

pub(crate) use ast_utils::collect_top_decls;

/// Default prime field modulus for exact F_p algebraic verification ($2^{16} + 1$).
pub const DEFAULT_ZK_PRIME: u64 = 65_537;

/// Finding emitted by `UnderConstrainedCircuitDetector`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ZkFinding {
    pub code: String,
    pub severity: String,
    pub target: String,
    pub witness_var: String,
    pub message: String,
    pub counterexample: Option<String>,
    pub repair_hint: String,
}

/// LRAT-certified uniqueness record produced by Tier 3 SAT/QF_BV verification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ZkUniquenessCertificate {
    pub target: String,
    pub prime: String,
    pub lrat_steps: usize,
    pub lrat_verified: bool,
}

/// Exact result of Tier 1 sparse Gauss-Jordan elimination (RREF) over $\mathbb{F}_p$.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LinearFpResult {
    /// System has a contradiction row `[0 ... 0 | rhs]` with `rhs != 0 (mod p)`.
    Inconsistent {
        rank: usize,
        contradiction_rhs: BigInt,
    },
    /// Full-rank consistent linear system with a unique solution over $\mathbb{F}_p$.
    Unique {
        rank: usize,
        solution: Vec<BigInt>,
    },
    /// Rank-deficient consistent linear system (`rank < num_vars`) with a particular solution
    /// and a basis of non-zero nullspace vectors.
    UnderDetermined {
        rank: usize,
        dof: usize,
        particular: Vec<BigInt>,
        nullspace_basis: Vec<Vec<BigInt>>,
    },
}

/// Result of Tier 3 boolean/bit-decomposition dual-witness verification via `proofoven-solver`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BooleanGadgetResult {
    /// Circuit is not a translatable boolean/bit gadget within the `<= 16` variable bound.
    NotApplicable,
    /// SAT: found a concrete dual witness `(public_inputs, w1, w2)` with `w1 != w2` verified over F_p.
    DualWitnessFound {
        public_inputs: BTreeMap<String, u64>,
        w1: BTreeMap<String, u64>,
        w2: BTreeMap<String, u64>,
    },
    /// UNSAT: no two distinct boolean witnesses satisfy identical public inputs, AND at least
    /// one satisfying boolean witness exists (certified by LRAT).
    UniqueLratCertified {
        lrat_steps: usize,
        verified: bool,
    },
    /// UNSAT single-copy circuit: zero satisfying boolean witnesses exist (inconsistent).
    Inconsistent {
        lrat_steps: usize,
        verified: bool,
    },
}

/// Finding emitted by `ConcurrentRosDetector`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RosFinding {
    pub code: String,
    pub severity: String,
    pub target: String,
    pub message: String,
    pub concurrency_evidence: String,
    pub repair_hint: String,
}


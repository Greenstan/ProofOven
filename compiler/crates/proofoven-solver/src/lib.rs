#![forbid(unsafe_code)]

//! Clean-room pure-Rust CDCL SAT solver with LRAT proof logging, independent
//! RUP proof verification, QF_BV Tseitin bit-blasting, exact rational `QF_LRA`,
//! congruence-closure `QF_UFLIA`, finite-field `QF_FF` Gröbner-basis solving,
//! and optional bundled permissive industrial SAT (`CaDiCaL`) and MILP (`HiGHS`)
//! backends.

use serde::{Deserialize, Serialize};

/// Explicit resource budgets for pure-Rust theory solvers (`QF_LRA`, `QF_UFLIA`,
/// `QF_FF`) so adversarial inputs terminate cleanly with `Unknown` instead of
/// hanging or exhausting memory.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct SolverBudget {
    /// Maximum simplex pivots, Buchberger S-polynomial reductions, or root-finding steps.
    pub max_steps: usize,
    /// Maximum branch-and-bound or recursive search tree nodes.
    pub max_nodes: usize,
    /// Maximum polynomial total degree allowed during Gröbner basis computation.
    pub max_degree: u32,
    /// Maximum number of polynomials allowed in a Gröbner basis.
    pub max_basis_size: usize,
}

impl SolverBudget {
    pub const fn new(
        max_steps: usize,
        max_nodes: usize,
        max_degree: u32,
        max_basis_size: usize,
    ) -> Self {
        Self {
            max_steps,
            max_nodes,
            max_degree,
            max_basis_size,
        }
    }
}

impl Default for SolverBudget {
    fn default() -> Self {
        Self {
            max_steps: 20_000,
            max_nodes: 4_096,
            max_degree: 16,
            max_basis_size: 256,
        }
    }
}

pub mod bundled;
pub mod bv;
pub mod lrat;
pub mod qf_ff;
pub mod sat;
pub mod uf_lia;

pub use bundled::{
    MilpCmp, MilpConstraint, MilpModel, MilpSense, MilpSolution, MilpStatus, MilpVar, MilpVarKind,
    SolverBackendInfo, has_bundled_cadical, has_bundled_highs, solve_cnf_best, solve_milp,
    solve_milp_fallback, solver_backend_summary,
};
#[cfg(feature = "bundled-cadical")]
pub use bundled::solve_cnf_cadical;
#[cfg(feature = "bundled-highs")]
pub use bundled::solve_milp_highs;
pub use bv::{BvConstraint, BvExpr, BvMapping, BvResult, bitblast, solve_bv, solve_bv_with_config};
pub use lrat::{LratProof, LratStep, verify_lrat};
pub use qf_ff::{
    Ac4Result, FpPoly, GroebnerResult, Monomial, QfFfResult, UniquenessResult,
    check_qfff_uniqueness, groebner_basis, is_prime_bigint, solve_ac4_linear_first, solve_qfff,
    univariate_roots,
};
pub use sat::{CnfFormula, Lit, SatResult, SolverConfig, solve_sat, solve_sat_with_config};
pub use uf_lia::{
    ArithConstraint, ArithOp, LinExpr, LraResult, Rat, UfConstraint, UfTerm, UfliaModel,
    UfliaResult, solve_lra, solve_uflia,
};

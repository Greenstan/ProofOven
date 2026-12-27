#![forbid(unsafe_code)]

//! Clean-room pure-Rust CDCL SAT solver with LRAT proof logging, independent
//! RUP proof verification, QF_BV Tseitin bit-blasting, and optional bundled
//! permissive industrial SAT (`CaDiCaL`) and MILP (`HiGHS`) backends.

pub mod bundled;
pub mod bv;
pub mod lrat;
pub mod sat;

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
pub use sat::{CnfFormula, Lit, SatResult, SolverConfig, solve_sat, solve_sat_with_config};

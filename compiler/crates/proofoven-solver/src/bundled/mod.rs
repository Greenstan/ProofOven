#![forbid(unsafe_code)]

//! Optional bundled industrial SAT (`CaDiCaL`) and MILP (`HiGHS`) backends,
//! plus a pure-Rust branch-and-bound MILP fallback so `--no-default-features`
//! (including `proofoven-wasm`) compiles with zero C/C++ dependencies.

mod backend_info;
mod cadical;
mod milp_exact;
mod milp_fallback;
#[cfg(feature = "bundled-highs")]
mod milp_highs;
mod milp_model;

pub use backend_info::{
    SolverBackendInfo, has_bundled_cadical, has_bundled_highs, solver_backend_summary,
};
pub use cadical::solve_cnf_best;
#[cfg(feature = "bundled-cadical")]
pub use cadical::solve_cnf_cadical;
pub use milp_fallback::{solve_milp, solve_milp_fallback};
#[cfg(feature = "bundled-highs")]
pub use milp_highs::solve_milp_highs;
pub use milp_model::{
    MilpCmp, MilpConstraint, MilpModel, MilpSense, MilpSolution, MilpStatus, MilpVar, MilpVarKind,
};

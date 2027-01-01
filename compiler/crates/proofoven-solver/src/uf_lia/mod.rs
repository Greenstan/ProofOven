#![forbid(unsafe_code)]

//! Pure-Rust exact rational `QF_LRA` (General Simplex with Bland's rule and
//! infinitesimal delta-perturbation) and `QF_UFLIA` (Congruence Closure EUF
//! coupled with integer Branch-and-Bound via Nelson-Oppen equality sharing).

mod congruence;
mod linexpr;
mod rat;
mod simplex;
mod uflia_solver;

pub use congruence::{UfConstraint, UfTerm, UfliaModel, UfliaResult};
pub use linexpr::{ArithConstraint, ArithOp, LinExpr, LraResult};
pub use rat::Rat;
pub use simplex::solve_lra;
pub use uflia_solver::solve_uflia;

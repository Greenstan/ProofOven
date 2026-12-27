#![forbid(unsafe_code)]

//! Clean-room pure-Rust CDCL SAT solver with LRAT proof logging, independent
//! RUP proof verification, and QF_BV Tseitin bit-blasting.

pub mod bv;
pub mod lrat;
pub mod sat;

pub use bv::{BvConstraint, BvExpr, BvMapping, BvResult, bitblast, solve_bv, solve_bv_with_config};
pub use lrat::{LratProof, LratStep, verify_lrat};
pub use sat::{CnfFormula, Lit, SatResult, SolverConfig, solve_sat, solve_sat_with_config};

#![forbid(unsafe_code)]

//! Clean-room pure-Rust lattice reduction and modular number-theory library
//! for ProofOven parameter auditing and academic benchmark verification.

pub mod bkz;
pub mod dlog;
pub mod hnp;
pub mod lll;
pub mod rsa_audit;

pub use bkz::bkz_reduce;
pub use dlog::{bsgs_mod_p, pollard_rho_mod_p};
pub use hnp::{solve_hnp_lattice, HnpSample};
pub use lll::{babai_cvp, lll_reduce, vec_norm_sq};
pub use rsa_audit::{
    coppersmith_factor_roots, coppersmith_small_root, hastad_crt_root_check,
    wiener_continued_fraction_check, RsaFactorsWitness,
};

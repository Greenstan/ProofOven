#![forbid(unsafe_code)]

//! Clean-room pure-Rust lattice reduction and modular number-theory library
//! for ProofOven parameter auditing and academic benchmark verification.

pub mod bkz;
pub mod boneh_durfee;
pub mod dlog;
pub mod hnp;
pub mod lll;
pub mod rsa_audit;

pub use bkz::bkz_reduce;
pub use boneh_durfee::boneh_durfee_factor;
pub use dlog::{bsgs_mod_p, pollard_rho_mod_p};
pub use hnp::{solve_hnp_lattice, solve_hnp_lattice_with_block, HnpSample};
pub use lll::{babai_cvp, lll_reduce, vec_norm_sq};
pub use rsa_audit::{
    bellcore_fault_factor, coppersmith_factor_roots, coppersmith_small_root, cfrac_factor, ecm_factor,
    factor_from_crt_exponent, factor_from_private_exponent, franklin_reiter_related,
    hastad_crt_root_check, pollard_pm1_factor, pollard_rho_factor, roca_fingerprint, squfof_factor,
    wiener_continued_fraction_check, williams_pp1_factor, RelatedMessageResult, RsaFactorsWitness,
};

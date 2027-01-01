#![forbid(unsafe_code)]

mod common;
mod coppersmith;
mod exponent_attacks;
mod factoring;
mod key_recovery;
mod squfof_cfrac;

pub use common::RsaFactorsWitness;
pub use coppersmith::{
    coppersmith_factor_roots, coppersmith_small_root, coppersmith_small_root_with_budget,
};
pub use exponent_attacks::{
    franklin_reiter_related, hastad_crt_root_check, wiener_continued_fraction_check,
    RelatedMessageResult,
};
pub use factoring::{ecm_factor, pollard_pm1_factor, pollard_rho_factor, williams_pp1_factor};
pub use key_recovery::{
    bellcore_fault_factor, factor_from_crt_exponent, factor_from_private_exponent,
    roca_fingerprint,
};
pub use squfof_cfrac::{cfrac_factor, squfof_factor};

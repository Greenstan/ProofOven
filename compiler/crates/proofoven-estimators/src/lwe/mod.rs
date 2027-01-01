#![forbid(unsafe_code)]
//! LWE / MLWE / RLWE / SIS lattice estimators and NIST FIPS 203 / 204 / 205 presets.

mod dual_hybrid;
mod estimate;
mod msis;
mod params;
mod presets;
mod primal;

#[cfg(test)]
mod w3_rt_tests;

pub use dual_hybrid::{dual_attack, hybrid_mitm_attack};
pub use estimate::{estimate_lwe, estimate_lwe_log2_q};
pub use msis::{msis_attack, self_target_msis_attack};
pub use params::{
    LweParams, delta_beta, ln_delta_beta, validate_lwe_params, validate_lwe_params_log2_q,
    validate_mlwe_cbd_params, validate_mlwe_cbd_params_log2_q,
};
pub use presets::{
    estimate_ml_dsa_44, estimate_ml_dsa_65, estimate_ml_dsa_87, lwe_toy, ml_dsa_44, ml_dsa_65,
    ml_dsa_87, ml_kem_512, ml_kem_768, ml_kem_1024, slh_dsa_128, slh_dsa_192, slh_dsa_256,
    synthesize_mlwe_params, synthesize_mlwe_params_checked,
};
pub use primal::primal_usvp_attack;

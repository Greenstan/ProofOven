#![forbid(unsafe_code)]

//! Clean-room pure-Rust lattice reduction, lattice structure, enumeration,
//! discrete Gaussian sampling, and modular number-theory library for
//! ProofOven parameter auditing and academic benchmark verification.

pub mod bkz;
pub mod boneh_durfee;
pub mod constructions;
pub mod dlog;
pub mod enum_svp;
pub mod hnp;
pub mod lll;
pub mod rsa_audit;
pub mod sampling;
pub mod structure;

pub use bkz::{bkz_reduce, bkz_reduce_with_transform, DEFAULT_BKZ_MAX_NODES};
pub use boneh_durfee::{boneh_durfee_factor, boneh_durfee_factor_with_deadline};
pub use constructions::{
    hnp_lattice, kannan_embedding, knapsack_lattice, ntru_lattice, q_ary_image, q_ary_perp,
};
pub use dlog::{bsgs_mod_p, pollard_rho_mod_p};
pub use enum_svp::{cvp_enum, svp_enum};
pub use hnp::{solve_hnp_lattice, solve_hnp_lattice_with_block, HnpSample};
pub use lll::{
    babai_cvp, babai_nearest_plane, babai_rounding, lll_reduce, lll_reduce_with_transform,
    lll_reduce_with_transform_budget, lll_reduce_with_transform_budget_deadline, vec_norm_sq,
    verify_lovasz,
};
pub use rsa_audit::{
    bellcore_fault_factor, coppersmith_factor_roots, coppersmith_small_root,
    coppersmith_small_root_with_budget, cfrac_factor, ecm_factor, factor_from_crt_exponent,
    factor_from_private_exponent, franklin_reiter_related, hastad_crt_root_check,
    pollard_pm1_factor, pollard_rho_factor, roca_fingerprint, squfof_factor,
    wiener_continued_fraction_check, williams_pp1_factor, RelatedMessageResult,
    RsaFactorsWitness,
};
pub use sampling::{
    gpv_smoothing_param_z, sample_discrete_gaussian_lattice, sample_discrete_gaussian_z,
    satisfies_gpv_smoothing,
};
pub use structure::{
    contains, covolume, det_bigint, det_sq, dual_scaled, gaussian_heuristic, gram_schmidt, hnf,
    is_full_rank, lattice_rank, lattices_equal, log2_covolume, mat_mul_bigint,
    orthogonality_defect, root_hermite_factor,
};

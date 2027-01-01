mod classify;
mod detect;
mod disjunct;
mod game_entropy;
mod game_entropy_walk;
mod lookup;
mod native_dispatch;
mod native_group;
mod native_lwe;
mod native_rsa;
mod native_sis;
mod native_symmetric;
mod numer;
mod numer_eval;
mod override_eval;
mod override_family;
mod primitives;
mod profile_decls;
mod profile_kv;
mod recommendations;
mod resolve_helpers;
mod theorem;
mod theorem_stat;
mod types;

pub use game_entropy::assumption_game_min_key_bits;
pub use lookup::is_shor_broken_assumption;
pub use numer_eval::{eval_log2_numeric_str, eval_numeric_str};
pub use override_family::check_estimator_family_mismatch;
pub use primitives::{
    curve_order_bits, estimate_gnfs, estimate_mlwe_core_svp, estimate_mlwe_core_svp_log2_q,
    estimate_pollard_rho, estimate_sis_core_svp, estimate_symmetric,
};
pub use theorem::{
    estimate_theorem, estimate_theorem_with_issues, estimate_theorem_with_issues_forked,
};
pub use types::{EstimatorIssue, RefineProfile, ResolvedAssumptionArg};

pub(crate) use lookup::{
    lookup_curve_exact, lookup_stdlib_primitive, normalize_ident_key, parse_assumption_parts,
};
pub(crate) use resolve_helpers::{
    fallback_resolve_assumption_arg, first_sub_unit_bound_multiplier,
    is_generic_metavariable_name, symmetric_primitive_key_bits,
};

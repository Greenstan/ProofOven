//! Targeted concrete-instance cryptanalysis: typed targets, verifier-owned
//! witnesses, dynamic epistemic horizons, and deterministic key selection.
//!
//! Mode B of `oven attack` operates on concrete artifacts (keys, moduli,
//! ciphertexts, nonces, S-box tables) rather than only auditing protocol specs.
//! Every emitted witness is produced only after an independent verifier
//! re-checks the recovered secret against the original target equations.

mod audit;
pub mod bigint_json;
mod dlog;
mod dlog_pohlig;
mod ecdsa_hnp;
mod ecdsa_reuse;
mod lwe;
mod math_util;
mod parse;
mod partial_d;
mod rsa_broadcast;
mod rsa_coppersmith;
mod rsa_factor_advanced;
mod rsa_factor_basic;
mod rsa_key;
mod rsa_multi;
mod rsa_validate;
mod rsa_validate_multi;
mod sbox;
mod selection;
#[cfg(test)]
mod tests;
mod types_report;
mod types_targets;
mod verify_ecdsa;
mod witness_helpers;

pub use audit::audit_targets;
pub use bigint_json::{bigint_opt, bigint_vec, bigint_vec_vec, parse_bigint};
pub use math_util::{is_probable_prime, verify_dlog, verify_rsa_factors};
pub use parse::{apply_target_params, parse_candidates_json, parse_targets_json};
pub use rsa_multi::batch_gcd_shared_factors;
pub use selection::select_key;
pub use types_report::{
    AttackBudget, AuditPolicy, CheckResult, CheckStatus, ConcreteAuditReport, KeyCandidate,
    KeySelectionReport, SelectionPolicy, SelectionRejection, TargetAuditReport,
};
pub use types_targets::{
    ConcreteTarget, CustomSBoxTarget, DiscreteLogTarget, EcdsaHnpTarget, EcdsaPublicKey,
    EcdsaSample, PartialPrimeHint, RsaBroadcastTarget, RsaCommonModulusTarget, RsaCongruence,
    RsaKeyTarget, RsaModuliTarget, SmallLweTarget,
};

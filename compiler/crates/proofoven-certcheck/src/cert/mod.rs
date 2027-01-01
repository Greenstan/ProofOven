//! Canonical `ProofCertificateV1` schema, deterministic resource limits (`CheckLimits`),
//! structured `RejectReason` diagnostics, and pure-Rust L3 certificate verifier.

mod check;
mod digest;
mod json;
mod types;

pub use check::{
    check_certificate, check_certificate_json, check_certificate_json_with_limits,
    check_certificate_json_with_source_binding, check_certificate_with_source_binding,
    has_v1_reduction_hop,
};
pub(crate) use check::map_rat_err;
pub use digest::compute_cert_blake3;
pub(crate) use digest::is_valid_blake3_hex;
pub(crate) use json::prescan_strict_json;
pub use types::{
    AttachedLratProof, CertCheckResult, CheckLimits, ProofCertificateV1, RejectReason, RigorLevel,
    VerifiedSourceBinding, ALLOWED_LEAN_AXIOMS, MAX_JSON_BYTES, MAX_JSON_DEPTH,
};

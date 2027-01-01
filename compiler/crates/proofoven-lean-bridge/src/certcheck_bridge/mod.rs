//! Canonical bridge between ProofOven's `(TypedIr, ProverReport)`, pure-Rust
//! `proofoven-certcheck` (`ProofCertificateV1`), and live Lean 4 `ProofOven.Kernel`
//! for 1-to-1 differential verification.

use serde::{Deserialize, Serialize};

mod bound_parse;
mod build_cert;
mod convert;
mod evidence;
mod extract;
mod lean_emit;
mod lean_helpers;
mod lean_terms;
mod verify;

pub use bound_parse::parse_rat_bound;
pub use build_cert::{emit_certcheck_v1, emit_certcheck_v1_with_errors, try_emit_certcheck_v1};
pub use lean_emit::emit_lean_from_cert_v1;
pub use verify::{verify_with_certcheck_and_lean, verify_with_certcheck_and_lean_bound};

/// Diagnostic code emitted whenever pure-Rust `proofoven-certcheck` and live Lean 4 disagree.
pub const E_CERTCHECK_LEAN_DIVERGENCE: &str = "E_CERTCHECK_LEAN_DIVERGENCE";

/// Result of running BOTH pure-Rust `proofoven-certcheck` AND live `lake env lean`
/// on the exact same canonical `ProofCertificateV1`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DifferentialCertReport {
    pub rust_ok: bool,
    pub lean_ok: bool,
    pub agreed: bool,
    pub rust_elapsed_us: u64,
    pub lean_elapsed_ms: u64,
    pub cert_blake3: String,
    pub rust_reasons: Vec<String>,
    pub lean_stderr: String,
}

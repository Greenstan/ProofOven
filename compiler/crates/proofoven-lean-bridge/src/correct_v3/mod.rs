//! Phase 11 Step 7 (Wave 7) — Tier D L3 scheme correctness lowering & certification.
//!
//! Lowers a user's hand-written `keygen`/`encrypt`/`decrypt` scheme into the
//! `ProofOven.Kernel.CoreV3Correct` deep-embedded Core semantics, synthesizes a
//! `ProofCertificateV3Correct` carrying the `<Scheme>_correct` obligation and
//! proof method (finite exhaustive evaluation or XOR/OTP / modular-additive
//! algebraic lemmas), checks it with `proofoven-certcheck`, and certifies the
//! emitted Lean theorem live with `lake env lean`.

mod extract;
mod lower_block;
mod lower_core;
mod lower_expr;
mod lower_scheme;
mod normalize;
mod shapes;
#[cfg(test)]
mod tests;
mod trace_loop;
mod verify;

use proofoven_certcheck::core_v3_correct::{CertCheckResultV3Correct, ProofCertificateV3Correct};
use serde::{Deserialize, Serialize};

pub use verify::{
    certify_correct_v3_with_lean, kind_to_cc, synthesize_correct_v3_for_ir,
    synthesize_correct_v3_for_scheme,
};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CorrectV3Outcome {
    pub scheme_name: String,
    pub theorem_name: String,
    pub certificate: Option<ProofCertificateV3Correct>,
    pub check: Option<CertCheckResultV3Correct>,
    pub rust_accepted: bool,
    pub failure_reason: Option<String>,
    pub proved_statement: Option<String>,
    pub trusted_base: Vec<String>,
    pub counterexample_summary: Option<String>,
}

#[derive(Debug, Clone)]
pub struct LeanCorrectV3Result {
    pub accepted: bool,
    pub elapsed_ms: u128,
    pub axioms: Vec<String>,
    pub forbidden_axioms: Vec<String>,
    pub lean_source: String,
    pub stdout: String,
    pub stderr: String,
    pub error: Option<String>,
}

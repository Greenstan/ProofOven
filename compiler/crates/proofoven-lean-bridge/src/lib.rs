#![forbid(unsafe_code)]

pub mod audit;
pub mod certcheck_bridge;
pub mod certcheck_v2_bridge;
pub mod certcheck_v3_bridge;
pub mod certcheck_v3_slices234;
pub mod correct_v3;
pub mod crypto_expr;
pub mod emit;
pub mod runner;

pub use certcheck_bridge::{
    emit_certcheck_v1, emit_certcheck_v1_with_errors, emit_lean_from_cert_v1,
    verify_with_certcheck_and_lean, verify_with_certcheck_and_lean_bound,
    DifferentialCertReport, E_CERTCHECK_LEAN_DIVERGENCE,
};
pub use certcheck_v2_bridge::{
    emit_certcheck_v2, emit_certcheck_v2_with_errors, emit_lean_from_cert_v2,
    verify_cert_v2_batch_differential, verify_cert_v2_differential,
    verify_with_certcheck_v2_and_lean,
};
pub use certcheck_v3_bridge::{
    certify_v3_with_lean, emit_lean_core_expr, emit_lean_core_prog, find_lean_root,
    lower_scheme_ind_cpa_ddh_to_core_v3, run_lake_env_lean_source, synthesize_ideal_steps,
    synthesize_real_steps, synthesize_v3_for_theorem, LeanV3CertResult, LoweredCoreV3Bundle,
    V3SynthesisOutcome, V3_ALLOWED_AXIOMS,
};
pub use certcheck_v3_slices234::{
    certify_any_v3_with_lean, certify_v3_hybrid_with_lean, certify_v3_mac_with_lean,
    certify_v3_sim_with_lean, synthesize_any_v3_for_theorem, synthesize_v3_hybrid_for_theorem,
    synthesize_v3_mac_for_theorem, synthesize_v3_sim_for_theorem, theorem_targets_v3, V3AnyCert,
    V3AnySynthesisOutcome,
};
pub use correct_v3::{
    certify_correct_v3_with_lean, synthesize_correct_v3_for_ir, synthesize_correct_v3_for_scheme,
    CorrectV3Outcome, LeanCorrectV3Result,
};

use proofoven_ir::TypedIr;
use proofoven_prover::ProverReport;
use serde::{Deserialize, Serialize};
use std::path::Path;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeanCertResult {
    pub module_name: String,
    pub lean_source: String,
    pub verified: bool,
    pub axioms_used: Vec<String>,
    pub axiom_audit_clean: bool,
    pub elapsed_ms: u64,
    pub stderr: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AxiomAuditReport {
    pub bijection_ok: bool,
    pub missing_lean_proofs: Vec<String>,
    pub extra_lean_proofs: Vec<String>,
    pub forbidden_axioms: Vec<String>,
    pub checked_theorems: Vec<String>,
    pub passed: bool,
}

/// Emit a Lean 4 `ProofCertificateV1` module from a `TypedIr` and `ProverReport`.
pub fn emit_lean_certificate(ir: &TypedIr, report: &ProverReport) -> String {
    emit::emit_lean_certificate(ir, report)
}

/// Emit AND verify a Lean 4 certificate live using `lake env lean` against `lean_root`.
pub fn verify_with_lean(
    ir: &TypedIr,
    report: &ProverReport,
    lean_root: &Path,
) -> Result<LeanCertResult, String> {
    let module_name = emit::derive_module_name(ir, report);
    let lean_source = emit::emit_lean_certificate(ir, report);
    runner::verify_lean_source(&module_name, &lean_source, lean_root)
}

/// Audit `#print axioms` hygiene and 1-to-1 bijection between `proofoven-rewrite` and `RewriteSoundness.lean`.
pub fn audit_axioms_and_bijection(lean_root: &Path) -> Result<AxiomAuditReport, String> {
    audit::audit_axioms_and_bijection(lean_root)
}

/// Validate and kernel-check an LRAT UNSAT payload against `lean_root` (`E_LEAN_LRAT_INVALID` on corruption).
pub fn verify_lrat_payload(
    cnf_clauses: &[Vec<i64>],
    lrat_text: &str,
    lean_root: &Path,
) -> Result<LeanCertResult, String> {
    let lean_source = emit::emit_lrat_check_lean("LratCertificate", cnf_clauses, lrat_text)?;
    runner::verify_lean_source("ProofOven.Cert.LratCertificate", &lean_source, lean_root)
}

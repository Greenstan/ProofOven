//! Spec 15 Slice 1 — Real `.oven -> CoreV3` Lowering, Automatic V3 Proof Step
//! Synthesis, and Live Lean 4 V3 Certification (`ProofOven.Kernel.CoreV3`).
//!
//! Zero hardcoding of ElGamal:
//! - Parses `std.notions.IND_CPA` (`STD_NOTION_IND_CPA_SRC`) and `std.assump.DDH`
//!   (`STD_ASSUMP_DDH_SRC`) directly with `proofoven_syntax::parse`.
//! - Faithfully lowers the user's declared `scheme` (`keygen`, `encrypt`) and
//!   `reduction` (`distinguish` or body) ASTs into `CoreProg`s.
//! - Synthesizes verified `CoreStepV3` sequences checked by `proofoven-certcheck::core_v3`.
//! - Certifies `ProofCertificateV3` live with Lean 4 (`lake env lean`) and audits
//!   `#print axioms security_theorem` against `["propext", "Quot.sound"]`.

mod algebra;
mod ast_eq;
mod extract;
mod guards;
mod lean_emit;
mod lower;
mod lower_games;
mod scope;
mod steps_ideal;
mod steps_real;
mod stmt_eq;
mod verify;

use proofoven_certcheck::core_v3::{
    AdvantageCurveReport, CertCheckResultV3, CoreProg, ProofCertificateV3,
};
use serde::{Deserialize, Serialize};

pub use crate::certcheck_v3_slices234::{
    certify_any_v3_with_lean, certify_v3_hybrid_with_lean, certify_v3_mac_with_lean,
    certify_v3_sim_with_lean, synthesize_any_v3_for_theorem, synthesize_v3_hybrid_for_theorem,
    synthesize_v3_mac_for_theorem, synthesize_v3_sim_for_theorem, theorem_targets_v3, V3AnyCert,
    V3AnySynthesisOutcome,
};
pub use lean_emit::{emit_lean_core_expr, emit_lean_core_prog};
pub use lower_games::lower_scheme_ind_cpa_ddh_to_core_v3;
pub use steps_ideal::synthesize_ideal_steps;
pub use steps_real::synthesize_real_steps;
pub use verify::{
    certify_v3_with_lean, find_lean_root, run_lake_env_lean_source, synthesize_v3_for_theorem,
};

pub(crate) use ast_eq::normalize_assumption_name;
pub(crate) use guards::{
    bind_call_args_by_names, check_no_invalid_stdlib_assumption_shadowing,
    check_no_invalid_stdlib_notion_shadowing, extract_assumption_real_ideal, extract_roles_map,
};
pub(crate) use scope::{
    check_v3_theorem_l3_no_admit, collect_theorem_scope_decls, find_refine_stmts_checked,
};
pub(crate) use stmt_eq::stmts_eq_ignore_span;

/// Strict Lean 4 axiom whitelist for `ProofOven.Kernel.CoreV3` certificates.
pub const V3_ALLOWED_AXIOMS: &[&str] = &["propext", "Quot.sound"];

// ============================================================================
// Public Outcome / Result Types
// ============================================================================

/// Result of lowering an `.oven` `claim: <Scheme> is IND_CPA` theorem to `CoreV3`
/// and automatically synthesizing + verifying its `ProofCertificateV3`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct V3SynthesisOutcome {
    pub certificate: Option<ProofCertificateV3>,
    pub check_result: Option<CertCheckResultV3>,
    pub core_blake3: Option<String>,
    pub failure_reason: Option<String>,
    pub advantage_curve: Option<AdvantageCurveReport>,
    pub proved_statement: Option<String>,
    pub trusted_base: Vec<String>,
}

/// Result of certifying a `ProofCertificateV3` live with the Lean 4 kernel
/// (`lake env lean` against `ProofOven.Kernel.CoreV3`).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LeanV3CertResult {
    pub accepted: bool,
    pub elapsed_ms: u128,
    pub axioms: Vec<String>,
    pub forbidden_axioms: Vec<String>,
    pub lean_source: String,
    pub stdout: String,
    pub stderr: String,
    pub error: Option<String>,
}

/// Lowered `.oven -> CoreV3` artifacts for a `claim: <Scheme> is IND_CPA` / `DDH` reduction.
#[derive(Debug, Clone)]
pub struct LoweredCoreV3Bundle {
    pub scheme_name: String,
    pub notion_name: String,
    pub assumption_name: String,
    pub assumption_base: String,
    pub reduction_name: String,
    pub group_name: String,
    pub adv_name: String,
    pub trusted_instance: Option<String>,
    pub cost_summary: String,
    pub real_game: CoreProg,
    pub ddh_real_composed: CoreProg,
    pub ddh_ideal_composed: CoreProg,
    pub decrypt_check_error: Option<String>,
}

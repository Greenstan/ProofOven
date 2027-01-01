//! Spec 15 Slice 3 — Isolated-Simulator Simulation Proofs (`Gate G-S3`:
//! OTP Channel realizing `F_SMT` & Shamir 2-of-3 Passive realizing `F_SecretShare`).
//!
//! Pure-Rust 1-to-1 mirror of `lean/ProofOven/Kernel/CoreV3Sim.lean` with
//! `#![forbid(unsafe_code)]`, zero shared prover/rewrite code, strict
//! `#[serde(deny_unknown_fields)]`, duplicate JSON key rejection, BLAKE3 digest
//! integrity, exact finite simulator-view distribution evaluator, and standalone
//! Lean 4 V3 simulation module emitter (`emit_lean_v3_sim_module`).
//! Fully `wasm32-unknown-unknown` compatible.

mod check;
mod emit_lean;
mod eval;
mod reduction;
mod types;

pub use check::{check_sim_cert_v3, check_sim_cert_v3_json};
pub use emit_lean::emit_lean_v3_sim_module;
pub use eval::{
    eval_sim_expr_rust, eval_sim_val_dist_rust, eval_sim_view_dist_rust,
    total_variation_distance, total_variation_distance_vals, SimValRust,
};
pub use reduction::{
    check_corruption_coverage, check_sim_step_v3, required_corruption_sets,
    sim_expr_has_sample_var, sim_is_isolated,
};
pub use types::{
    compute_sim_v3_blake3, CertCheckResultV3Sim, CorruptionCaseCert, ProofCertificateV3Sim,
    SimExpr, SimStepV3, MAX_SIM_CASES, MAX_SIM_EXPR_DEPTH, MAX_SIM_EXPR_NODES,
    MAX_SIM_FIN_EVAL_MODULUS, MAX_SIM_PARTIES, SIM_V3_KIND, SIM_V3_SCHEMA_VERSION,
};

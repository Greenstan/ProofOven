//! Spec 15 Slice 1 — Deep-embedded `CoreV3` semantic kernel mirror (`ProofCertificateV3`),
//! exact step checker (`check_equiv_steps_v3`, `check_ideal_half_v3`), exact finite-group
//! `CoreV3` executor (`eval_prog_fin_rust`), small-instance advantage curve analyzer
//! (`compute_advantage_curve`), and standalone Lean 4 V3 module emitter
//! (`emit_lean_v3_check_module`).
//!
//! Mirrors `lean/ProofOven/Kernel/CoreV3.lean` 1-to-1 with `#![forbid(unsafe_code)]`,
//! zero external dependencies beyond the crate's existing minimal set, and full
//! `wasm32-unknown-unknown` compatibility.

mod check;
mod ddh;
mod digest;
mod emit_lean;
mod eval;
mod fin_eval;
mod steps;
mod subst;
mod typecheck;
mod types;

pub use check::{check_cert_v3, check_cert_v3_json, validate_trusted_instance_v3};
pub use ddh::check_ddh_shared_reduction;
pub use digest::{compute_cert_v3_blake3, compute_core_v3_blake3};
pub(crate) use emit_lean::sanitize_lean_block_comment_field;
pub use emit_lean::emit_lean_v3_check_module;
pub use fin_eval::{
    compute_advantage_curve, eval_prog_fin_rust, eval_prog_fin_rust_with_budget,
    AdvantageCurveReport, AdvantagePoint, FinAdvStrategy, FinAdversary,
};
pub use steps::{apply_step_v3, check_equiv_steps_v3, check_ideal_half_v3};
pub use subst::{expr_free_vars, expr_has_var};
pub use typecheck::{infer_expr_type, is_group_expr, prog_well_typed, CoreType, CoreTypeEnv};
pub use types::{
    AlgRule, CertCheckResultV3, CoreExpr, CoreProg, CoreStepV3, CoreStmt, ProofCertificateV3,
    CORE_V3_SCHEMA_VERSION, DEFAULT_FIN_EVAL_BUDGET, MAX_V3_EXPR_DEPTH, MAX_V3_EXPR_NODES,
    MAX_V3_STEPS, MAX_V3_STMTS,
};

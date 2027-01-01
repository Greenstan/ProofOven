#![forbid(unsafe_code)]

//! Pure-core, WASM-compatible ProofOven verification pipeline.
//!
//! Hosts the shared claim extraction/validation/gating logic, legacy primitive
//! protocol witness injection, AC4 finite-field ZK circuit auditing,
//! information-flow diagnostic conversion, coverage checks, and the unified
//! Stage 1–3 pure verification pipeline runner with zero filesystem, process,
//! or CLI dependencies.

pub mod ac4_audit;
pub mod ac4_extract;
pub mod claim_extract;
pub mod claim_gate;
pub mod claim_types;
pub mod claim_validate;
pub mod coverage;
pub mod diags;
pub mod legacy_expr;
pub mod legacy_flow;
pub mod legacy_reach;
pub mod legacy_witnesses;
pub mod stage_runner;
pub mod stage_steps;
pub mod zk_checks;

pub use ac4_audit::{run_ac4_zk_audit, Ac4CircuitReport};
pub use claim_extract::extract_security_claims;
pub use claim_gate::{
    claim_scopes_witness, format_unclaimed_witness_warning, gate_analysis_against_claims,
    is_protocol_reduction_or_legacy_witness, scope_matches_ident, witness_scheme_owner,
};
pub use claim_types::{parse_concrete_numeric_bound, ClaimSet, ExtractedClaim};
pub use claim_validate::validate_claim_notion_resolution;
pub use coverage::{
    attack_inconclusive_in_scope, collect_uncovered_security_target_diags,
    has_untyped_scheme_param, is_strict_blocking_security_warning, theorem_passes_for_coverage,
};
pub use diags::{
    combine_verdict, dedup_diagnostics, fold_error_verdict, lower_and_check_with_level,
    reconcile_horizon_label, strip_witness_error_diags, verdict_priority,
    FINDINGS_DETECTED_VERDICT_LABEL,
};
pub use legacy_witnesses::inject_legacy_primitive_protocol_witnesses;
pub use stage_runner::{
    classify_theorem_provenance, run_pure_verification_pipeline,
    run_pure_verification_pipeline_on_ast, PurePipelineConfig, PurePipelineOutput,
};
pub use stage_steps::{
    run_pure_stage1b_infoflow, run_pure_stage2_core, run_pure_stage2_gate,
    run_pure_stage3_prove_and_coverage,
};
pub use zk_checks::{
    ast_has_user_plugins, infoflow_report_to_diags, plugin_finding_to_diag,
    registered_plugin_diag_code, run_zk_bake_checks,
};

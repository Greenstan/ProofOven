#![forbid(unsafe_code)]

//! Modular implementation of `oven bake`, `oven attack`, and `oven verify-cert`.

mod attack_cmd;
mod attack_diags;
mod attack_format;
mod attack_outcome;
mod attack_render;
mod attack_targets;
mod attack_validate;
mod bake_budgets;
mod bake_checks;
mod bake_cmd;
mod bake_emit_card;
mod bake_emit_json;
mod bake_no_claims;
mod bake_stage1_emit;
mod bake_stage2_burnt;
mod bake_stage34;
mod certify_types;
mod certify_v1;
mod certify_v1_lean;
mod certify_v2;
mod certify_v2_lean;
mod certify_v3;
mod certify_v3_emit;
mod concrete_emit;
mod concrete_req;
mod options;
mod probes;
mod source_bind_common;
mod source_bind_hops;
mod source_bind_v1;
mod source_bind_v2;
mod source_bind_v3;
mod sym_engines;
mod symbolic;
mod symbolic_format;
mod symbolic_run;
mod symbolic_witness;
mod verify_mixed;
mod verify_mixed_bind;
mod verify_mixed_detect;
mod verify_mixed_emit;
mod verify_v1;
mod verify_v1_lean;
mod verify_v1_source;
mod verify_v2;
mod verify_v2_output;
mod verify_v3;
mod verify_v3_lean;
mod verify_v3_parse;
#[cfg(test)]
mod tests;

pub(crate) use proofoven_pipeline::{
    extract_security_claims, gate_analysis_against_claims,
    inject_legacy_primitive_protocol_witnesses, lower_and_check_with_level,
    validate_claim_notion_resolution,
};
pub use attack_cmd::cmd_attack;
pub use bake_cmd::cmd_bake;
pub use options::BakeOptions;
pub use source_bind_common::E_CERT_SOURCE_MISMATCH;
pub use verify_v1::cmd_verify_cert;
pub(crate) use bake_checks::check_source_bake_gates;
pub(crate) use certify_types::Stage4CertOptions;
pub(crate) use certify_types::apply_l3_cert_conditional_estimates;
pub(crate) use certify_v1::certify_prover_report;
pub(crate) use options::emit_verify_cert_sarif;
pub(crate) use symbolic::{
    infoflow_diag_protocol, qualify_sim_cert_protocol, sim_cert_covers_protocol,
};

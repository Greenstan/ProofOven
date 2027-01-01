#![forbid(unsafe_code)]

//! Phase 11 Step 7 (Wave 7) — L3 scheme correctness gate and correctness-certificate
//! verification for hand-written `encrypt`/`decrypt` pairs.
//!
//! The heavy lifting (`.oven -> CoreV3Correct` lowering, synthesis and live Lean
//! certification) lives in `proofoven-lean-bridge::correct_v3`; this module only
//! wires it into `oven bake` (fail-closed with `E_L3_ADMIT_FORBIDDEN` at L3) and
//! `oven verify-cert` (for emitted `kind: "correctness"` certificates).

mod gate;
mod source_binding;
mod verify;

pub(crate) use gate::{
    apply_correctness_artifacts, check_l3_scheme_correctness, is_embedded_self_hosted_stdlib,
    l3_bake_gate, L3CorrectnessStore, L3SchemeCorrectness,
};
pub(crate) use source_binding::{
    check_correct_certs_source_binding_for_mixed, detect_correctness_cert,
    parse_correct_cert_for_mixed,
};
pub(crate) use verify::cmd_verify_correct_cert;

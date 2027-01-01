//! Phase 10 (`ProofCertificateV2`) bridge between ProofOven's `(TypedIr, ProverReport)`,
//! pure-Rust `proofoven-certcheck` V2 (`ProofCertificateV2`, `GameIr`, `HopEvidenceV2`),
//! and live Lean 4 `ProofOven.Kernel.HopProofV2` + `ProofOven.Metatheory.GameIrSoundness`.

mod build_cert;
mod convert;
mod lean_emit;
mod lean_prhl;
mod lean_terms;
mod lower;
mod prhl_synth;
mod reduction_lower;
mod verify;

pub use build_cert::{emit_certcheck_v2, emit_certcheck_v2_with_errors, try_emit_certcheck_v2};
pub use lean_emit::emit_lean_from_cert_v2;
pub use lower::source_game_ir_map;
pub use verify::{
    verify_cert_v2_batch_differential, verify_cert_v2_differential,
    verify_with_certcheck_v2_and_lean,
};

//! Spec 15 Slices 2, 3, and 4 — Real `.oven -> CoreV3` AST Lowering,
//! Certificate Synthesis, Rust `proofoven-certcheck` Verification,
//! Small-Instance Counterexample Reporting, and Live Lean 4 Certification:
//!
//! - Slice 2 (`CoreV3Mac`): PRF-MAC EUF-CMA (`ProofCertificateV3Mac`)
//! - Slice 3 (`CoreV3Sim`): Isolated-Simulator Simulation (`ProofCertificateV3Sim`)
//! - Slice 4 (`CoreV3Hybrid`): Generic Functor `HybridPKE(K: KEM, D: SymEnc)` (`ProofCertificateV3Hybrid`)
//!
//! Zero hardcoding of scheme or protocol names; every certificate is faithfully
//! lowered from the user's `.oven` AST, verified by `proofoven-certcheck`, and
//! certified live with `lake env lean` under the strict axiom whitelist
//! `["propext", "Quot.sound"]`.

mod common;
mod slice2_mac;
mod slice2_mac_bounds;
mod slice2_mac_lower;
mod slice2_mac_reduction;
mod slice3_sim;
mod slice3_sim_arith;
mod slice3_sim_body;
mod slice3_sim_proto;
mod slice3_sim_views;
mod slice4_hybrid;
mod slice4_hybrid_dem_game;
mod slice4_hybrid_dem_red;
mod slice4_hybrid_kem_game;
mod slice4_hybrid_kem_red;
mod slice4_hybrid_lower;
mod slice4_hybrid_methods;
mod unified;

pub use slice2_mac::{certify_v3_mac_with_lean, synthesize_v3_mac_for_theorem};
pub use slice3_sim::{certify_v3_sim_with_lean, synthesize_v3_sim_for_theorem};
pub use slice4_hybrid::{certify_v3_hybrid_with_lean, synthesize_v3_hybrid_for_theorem};
pub(crate) use unified::run_and_audit_lean_v3;
pub use unified::{
    certify_any_v3_with_lean, synthesize_any_v3_for_theorem, theorem_targets_v3, V3AnyCert,
    V3AnySynthesisOutcome,
};

//! Cryptographic proof verifier and complexity estimator driver.

mod claim_shape;
mod context;
mod context_build;
mod entry;
mod expr_escape;
mod game_refs;
mod helpers_ast;
mod helpers_bounds;
mod helpers_builtins;
mod helpers_decls;
mod helpers_otp;
mod helpers_params;
mod hop_bad_event;
mod hop_ctx;
mod hop_dispatch;
mod hop_equiv;
mod hop_equiv_hints;
mod hop_hybrid;
mod hop_qrom;
mod hop_reduction;
mod hop_reduction_check;
mod hop_stat;
mod proof_items;
mod proof_validate;
mod scope;
mod secret_escape;
mod secret_ownership;
mod stmt_escape;
mod theorem;
mod theorem_bounds;
mod theorem_endpoints;
mod theorem_estimate;
mod theorem_headers;
mod theorem_sim_claims;
mod theorem_verdict;

#[cfg(test)]
mod tests;

pub use entry::{estimate_ir, prove_ir};

/// Embedded real `.oven` stdlib source for `std.notions.IND_CPA` (Spec 15 §3.2–§3.3).
pub const STD_NOTION_IND_CPA_SRC: &str = include_str!("../../stdlib/notions/ind_cpa.oven");

/// Embedded real `.oven` stdlib source for `std.assump.DDH` (Spec 15 §3.2–§3.3).
pub const STD_ASSUMP_DDH_SRC: &str = include_str!("../../stdlib/assump/ddh.oven");

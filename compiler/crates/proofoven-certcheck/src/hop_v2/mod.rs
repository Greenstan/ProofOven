//! Phase 10 V2 game-hop evidence (`HopEvidenceV2`, `HopProofV2`), canonical
//! cryptographic assumption game pairs (`canonical_assumption_games`), exact
//! `Pr[bad]` and statistical bound verifiers (`PrBadProof`, `StatRuleV2`),
//! and full zero-TCB hop validation mirroring `ProofOven.Kernel.HopProofV2` 1-to-1.

mod assumptions;
mod check;
mod check_advanced;
mod pr_bad;
mod stat;
mod types;

#[cfg(test)]
mod tests;

pub use assumptions::{canonical_assumption_games, StatRuleV2};
pub use check::{validate_hop_v2, validate_hop_v2_with_games};
pub use pr_bad::PrBadProof;
pub use types::{HopEvidenceV2, HopProofV2};

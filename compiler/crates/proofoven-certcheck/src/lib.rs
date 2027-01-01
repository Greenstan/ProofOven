#![forbid(unsafe_code)]
//! Independent pure-Rust ProofOven L3 certificate verifier (`proofoven-certcheck`).
//!
//! Mirrors Lean 4's `ProofOven.Kernel` (`HopProof.lean`, `CryptoExpr.lean`,
//! `GameIr.lean`, `HopProofV2.lean`, `HCoeff.lean`, `Indiff.lean`, `Agm.lean`,
//! `TreeForking.lean`, `Lrat.lean`) 1-to-1 with zero shared code from
//! `proofoven-prover` or `proofoven-rewrite`.

pub mod cert;
pub mod cert_v2;
pub mod core_v3;
pub mod core_v3_correct;
pub mod core_v3_hybrid;
pub mod core_v3_mac;
pub mod core_v3_sim;
pub mod crypto_expr;
pub mod game_ir;
pub mod hop;
pub mod hop_v2;
pub mod lrat;
pub mod rat;

pub use cert::{
    check_certificate, check_certificate_json, check_certificate_json_with_limits,
    check_certificate_json_with_source_binding, check_certificate_with_source_binding,
    compute_cert_blake3, has_v1_reduction_hop, AttachedLratProof, CertCheckResult, CheckLimits,
    ProofCertificateV1, RejectReason, RigorLevel, VerifiedSourceBinding, ALLOWED_LEAN_AXIOMS,
    MAX_JSON_BYTES, MAX_JSON_DEPTH,
};
pub use cert_v2::{
    check_certificate_json_auto, check_certificate_v2, check_certificate_v2_json,
    check_certificate_v2_json_with_limits, compute_cert_v2_blake3, ProofCertificateV2,
};
pub use crypto_expr::{
    apply_rule_at, apply_rule_root, canonical_rule_ids, canonical_rule_table, has_free_var,
    lookup_rule, lookup_rule_ref, match_pat, rename_free_var, replay_crypto_expr_steps,
    subst_expr, validate_expr_limits, CryptoBinOp, CryptoConst, CryptoExpr, CryptoExprStep,
    CryptoUnOp, ExprLimitError, ExprPath, ReplayError, RewriteDir, RewriteRule,
};
pub use game_ir::{
    apply_prhl_step, expr_free_vars, game_all_vars, inline_all_oracle_calls, inline_oracle_at,
    is_identical_until_bad, rename_var_in_game, replay_prhl_steps, stmt_reads, stmt_writes,
    stmts_reads, stmts_writes, subst_var_in_stmts, validate_game_limits, Domain, GameIr, GameStmt,
    PrhlStep, MAX_LOOP_UNROLL, MAX_POW2_BITS,
};
pub use hop::{
    AgmEvidence, BadEventEvidence, CryptoStep, HCoeffEvidence, HopEvidence, HopProof,
    IndiffEvidence, LeanWitnessEvidence, O2hVariant, QromO2hEvidence, ReductionEndpointTrace,
    ReductionEvidence, StatMethod, StatisticalEvidence,
};
pub use hop_v2::{
    canonical_assumption_games, validate_hop_v2, HopEvidenceV2, HopProofV2, PrBadProof, StatRuleV2,
};
pub use lrat::{
    check_lrat, check_lrat_with_limits, CnfClause, CnfFormula, Lit, LratError, LratStep,
};
pub use rat::{NonNegRat, RatBound, RatError};

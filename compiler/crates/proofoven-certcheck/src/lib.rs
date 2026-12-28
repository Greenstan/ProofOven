#![forbid(unsafe_code)]
//! Independent pure-Rust ProofOven L3 certificate verifier (`proofoven-certcheck`).
//!
//! Mirrors Lean 4's `ProofOven.Kernel` (`HopProof.lean`, `CryptoExpr.lean`,
//! `HCoeff.lean`, `Indiff.lean`, `Agm.lean`, `Lrat.lean`) 1-to-1 with zero shared
//! code from `proofoven-prover` or `proofoven-rewrite`.

pub mod cert;
pub mod crypto_expr;
pub mod hop;
pub mod lrat;
pub mod rat;

pub use cert::{
    check_certificate, check_certificate_json, check_certificate_json_with_limits,
    compute_cert_blake3, AttachedLratProof, CertCheckResult, CheckLimits, ProofCertificateV1,
    RejectReason, RigorLevel, ALLOWED_LEAN_AXIOMS, MAX_JSON_BYTES, MAX_JSON_DEPTH,
};
pub use crypto_expr::{
    apply_rule_at, apply_rule_root, canonical_rule_ids, canonical_rule_table, has_free_var,
    lookup_rule, lookup_rule_ref, match_pat, rename_free_var, replay_crypto_expr_steps,
    subst_expr, validate_expr_limits, CryptoBinOp, CryptoConst, CryptoExpr, CryptoExprStep,
    CryptoUnOp, ExprLimitError, ExprPath, ReplayError, RewriteDir, RewriteRule,
};
pub use hop::{
    AgmEvidence, BadEventEvidence, CryptoStep, HCoeffEvidence, HopEvidence, HopProof,
    IndiffEvidence, LeanWitnessEvidence, O2hVariant, QromO2hEvidence, ReductionEndpointTrace,
    ReductionEvidence, StatMethod, StatisticalEvidence,
};
pub use lrat::{check_lrat, check_lrat_with_limits, CnfClause, CnfFormula, Lit, LratError, LratStep};
pub use rat::{NonNegRat, RatBound, RatError};

//! Phase 11 Step 7 (Wave 7) — Tier D L3 scheme correctness certificates for
//! hand-written `decrypt` methods.
//!
//! Mirrors `lean/ProofOven/Kernel/CoreV3Correct.lean` 1-to-1:
//! deep-embedded core expression AST, exact interpreter, finite-domain checker,
//! algebraic shape checker, strict JSON verifier, BLAKE3 digest, and Lean emitter.

mod digest;
mod domain;
mod eval;
mod lean_emit;
mod obligations;
mod subst;
mod symbolic;
mod types;

pub use digest::compute_correct_cert_v3_blake3;
pub use domain::correct_domains_within_exhaustive_budget;
pub use eval::{
    eval_c_expr, eval_c_expr_checked, eval_c_method, eval_c_method_checked, eval_c_pre,
    eval_c_pre_checked,
};
pub use lean_emit::{emit_lean_v3_correct_module, sanitize_lean_ident};
pub use obligations::{
    check_correct_cert_v3, check_correct_cert_v3_json, check_correct_proof,
};
pub use subst::flatten_derived_rules;
pub use symbolic::{
    check_derived_rules_for_scheme, compose_derived_fwd, compose_derived_inv, normalize_c_expr,
};
pub use types::{
    CCKind, CCMethod, CCScheme, CDomain, CExpr, CVal, CertCheckResultV3Correct, CorrectProof,
    DerivedRule, ProofCertificateV3Correct, CORE_V3_CORRECT_KIND,
    CORE_V3_CORRECT_SCHEMA_VERSION, CORRECT_MAX_EXHAUSTIVE, MAX_CORRECT_EXPR_DEPTH,
    MAX_CORRECT_EXPR_NODES, MAX_CORRECT_LIST_LEN, MAX_CORRECT_SHIFT_BITS, MAX_EXHAUSTIVE_LIST_LEN,
};

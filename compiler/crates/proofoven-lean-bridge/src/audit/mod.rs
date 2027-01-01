//! Lean 4 axiom, kernel-replay, and rewrite-bijection audit subsystem.
//!
//! Submodules:
//! - `types`: pinned checker/theorem manifests and Lean literal helpers.
//! - `lexer`: comment, string, raw-string, char-literal, guillemet, and modifier strippers.
//! - `source_scan`: lexical scanners for `sorry`/`admit`, `axiom`, `theorem`, and escape-hatch keywords.
//! - `olean_discovery`: dynamic Lake `LEAN_PATH` and workspace-wide `.olean` discovery.
//! - `lean_script_helpers`: generated Lean 4 helper defs for kernel-replayed AST auditing.
//! - `lean_script_safety`: generated Lean 4 module-provenance, `_elambda_`, and `Repr` safety defs.
//! - `lean_script_runner`: generated Lean 4 `#eval show IO Unit` replay and verification script.
//! - `runner`: `audit_axioms_and_bijection` orchestration and report assembly.

mod lean_script_helpers;
mod lean_script_runner;
mod lean_script_safety;
mod lexer;
mod olean_discovery;
mod runner;
mod source_scan;
mod types;

pub use lexer::strip_comments_and_strings;
pub use runner::audit_axioms_and_bijection;
pub use source_scan::{
    compute_bijection, contains_sorry_token, extract_declared_axioms,
    extract_forbidden_source_keywords, extract_qualified_theorems, extract_soundness_theorems,
};
pub use types::EXPECTED_REWRITE_RULE_COUNT;

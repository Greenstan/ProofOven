//! Central diagnostic code registry and Markdown reference generator (Spec 14 J.7-5, TOOL-21).
//!
//! This module is `#![forbid(unsafe_code)]` (crate-level) and `wasm32`-clean. Every diagnostic
//! emitted by any ProofOven crate, TUI baseline audit row, or reserved Phase 11 / Spec 15 code
//! is registered once here in [`DIAGNOSTIC_REGISTRY`].

mod syntax_core;
mod syntax_attrs_reserved;
mod adequacy;
mod prover_core;
mod prover_lean;
mod cryptanalysis_core;
mod cryptanalysis_proto;
mod warnings_core;
mod warnings_scheme;
mod certcheck;
mod certcheck_and_tail;
mod render;
mod types;

use crate::diag::Severity;

pub use render::{lookup_diagnostic, render_diagnostics_markdown};
pub use types::{DiagnosticCategory, DiagnosticSpec, DiagnosticStatus};

const PLACEHOLDER: DiagnosticSpec = DiagnosticSpec {
    code: "",
    severity: Severity::Note,
    verdict_hint: "",
    category: DiagnosticCategory::SyntaxTypePurity,
    emitter_crate: "",
    status: DiagnosticStatus::Reserved,
    meaning: "",
    recommended_fix: "",
};

const TOTAL_LEN: usize =
    syntax_core::ENTRIES.len()
    + syntax_attrs_reserved::ENTRIES.len()
    + adequacy::ENTRIES.len()
    + prover_core::ENTRIES.len()
    + prover_lean::ENTRIES.len()
    + cryptanalysis_core::ENTRIES.len()
    + cryptanalysis_proto::ENTRIES.len()
    + warnings_core::ENTRIES.len()
    + warnings_scheme::ENTRIES.len()
    + certcheck::ENTRIES.len()
    + certcheck_and_tail::ENTRIES.len();

const fn build_registry() -> [DiagnosticSpec; TOTAL_LEN] {
    let mut out = [PLACEHOLDER; TOTAL_LEN];
    let mut pos = 0;
    macro_rules! append {
        ($slice:expr) => {{
            let src = $slice;
            let mut i = 0;
            while i < src.len() {
                out[pos] = src[i];
                pos += 1;
                i += 1;
            }
        }};
    }
    append!(syntax_core::ENTRIES);
    append!(syntax_attrs_reserved::ENTRIES);
    append!(adequacy::ENTRIES);
    append!(prover_core::ENTRIES);
    append!(prover_lean::ENTRIES);
    append!(cryptanalysis_core::ENTRIES);
    append!(cryptanalysis_proto::ENTRIES);
    append!(warnings_core::ENTRIES);
    append!(warnings_scheme::ENTRIES);
    append!(certcheck::ENTRIES);
    append!(certcheck_and_tail::ENTRIES);
    assert!(pos == TOTAL_LEN);
    out
}

const REGISTRY_ARRAY: [DiagnosticSpec; TOTAL_LEN] = build_registry();

/// Canonical registry of every ProofOven diagnostic code.
pub const DIAGNOSTIC_REGISTRY: &[DiagnosticSpec] = &REGISTRY_ARRAY;

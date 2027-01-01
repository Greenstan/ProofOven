#![forbid(unsafe_code)]
//! Multi-engine agreement combiner, bug-bundle writer, and O12 self-consistency
//! checks (`plan/engines.md` §2–§3).

mod bundle;
mod merge;
mod o12;
mod status_merge;
mod types;
mod verify;

#[cfg(test)]
#[path = "tests.rs"]
mod duality_fail_closed_tests;

pub use merge::combine_reports;
pub use o12::{run_o12_self_consistency, O12Report};
pub use types::{CombinedVerificationResult, EngineSelection, EngineVerdictKind, VerifyOptions};
pub use verify::verify_symbolic_protocol;

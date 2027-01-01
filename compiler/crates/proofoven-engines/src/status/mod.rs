#![forbid(unsafe_code)]
//! Fail-closed external engine status parsers (`models/status_vocabulary.md`).
//!
//! Enforces the §1.1 / §3 invariants across all reference adapters:
//! 1. 1-to-1 obligation accounting (missing or duplicate obligations fail closed).
//! 2. Zero-trust exit codes (`0` alone never suffices; non-zero always blocks `Proved`).
//! 3. Unrecognized output / unexpected warnings fail closed (`ModelIllformed` or
//!    `UnknownInconclusive`, never `Proved` or `Burnt`).
//! 4. Structured `ParsedAttackWitness` extraction for independent replay.

mod cryptoverif;
mod lean4;
mod proverif;
mod proverif_formula;
mod proverif_match;
mod smtlib2;
mod tamarin;
mod tamarin_witness;
mod types;
#[cfg(test)]
mod tests;

pub use cryptoverif::parse_cryptoverif_status;
pub use lean4::parse_lean4_status;
pub use proverif::parse_proverif_status;
pub use smtlib2::parse_smtlib2_status;
pub use tamarin::{parse_tamarin_status, parse_tamarin_status_for_file};
pub use types::{
    ObligationKind, ObligationStatus, OverallEngineStatus, ParsedAttackWitness,
    ParsedEngineReport, WitnessKind,
};

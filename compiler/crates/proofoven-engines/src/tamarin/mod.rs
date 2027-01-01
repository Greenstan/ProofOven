#![forbid(unsafe_code)]
//! Audited `.oven -> .spthy` translator and Tamarin Prover `1.12.0` subprocess runner.
//!
//! Enforces:
//! - Tamarin `#917` guard (`validate_tamarin_model`): rejects any `last(` inside
//!   `restriction` blocks and forbids raw `axiom` declarations.
//! - Mandatory `--quit-on-warning --derivcheck-timeout=60` flags (never `0`).
//! - Mandatory `exists-trace` sanity lemmas for protocol completion and every
//!   security-lemma antecedent action fact (vacuity defense).
//! - Clean subprocess execution with non-deadlocking piped I/O, hard timeout,
//!   process termination, and RAII temp directory cleanup.

mod guard;
mod helpers;
mod lemmas;
mod process;
mod rule_steps;
mod rules;
mod runner;
mod terms;
mod translate;
mod types;

#[cfg(test)]
mod tests;

pub use guard::validate_tamarin_model;
pub use helpers::swap_diff_in_model;
pub(crate) use process::run_command_with_timeout;
pub use runner::run_tamarin;
pub use translate::{translate_to_tamarin, translate_to_tamarin_with_mode};
pub use types::{TamarinExecError, TamarinRunOptions, TranslatedTamarin};

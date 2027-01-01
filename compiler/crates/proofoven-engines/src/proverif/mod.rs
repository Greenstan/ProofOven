#![forbid(unsafe_code)]
//! Audited `.oven -> .pv` translator and ProVerif `2.05` subprocess runner.
//!
//! Enforces:
//! - ProVerif Defect Guard P4: ZERO emitted `axiom`s; mandatory reachability
//!   sanity queries (`query event(E)`) for protocol completion and every
//!   security-query event (must return `is false.` to prove reachability!).
//! - Guard P2 / O12: supports `choice[L, R]` with `swap_choice: bool` for
//!   equivalence symmetry verification.
//! - Guard P6: emits `set ignoreTypes = true.` when checking untyped Dolev–Yao
//!   equivalences matching Tamarin's `msg` sort.

mod guard;
mod helpers;
mod queries;
mod role_steps;
mod roles;
mod runner;
mod terms;
mod translate;
mod types;

#[cfg(test)]
mod tests;

pub use guard::validate_proverif_model;
pub use runner::run_proverif;
pub use translate::{translate_to_proverif, translate_to_proverif_with_mode};
pub use types::{ProVerifExecError, ProVerifRunOptions, TranslatedProVerif};

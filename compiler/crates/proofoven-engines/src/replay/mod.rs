#![forbid(unsafe_code)]
//! Independent deterministic symbolic Dolev–Yao attack-trace replay verifier.
//!
//! Per `plan/engines.md` §2.2, every candidate `BURNT` witness returned by
//! Tamarin, ProVerif, SMT, or native cryptanalysis MUST be independently
//! replayed before ProofOven reports `EngineVerdictKind::Burnt`.
//!
//! Executes a concrete, bounded Dolev–Yao trace simulator directly over
//! `model.roles` with role/session-tagged fresh values (zero cross-role
//! variable-name collisions), honest-peer accounting with dishonest insider `I`
//! key reveal ONLY, and full intruder deduction closure.
//!
//! Never sets `reexecuted_verified = true` unless the witness matches an exact
//! obligation with non-empty trace lines and matching witness kind, AND the
//! independent simulation confirms the violation.

mod diff;
mod distinguish;
mod eval;
mod recv;
mod sim;
mod state;
mod terms;
mod verify;

pub use verify::{replay_symbolic_attack, ReplayVerification};

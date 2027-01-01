#![forbid(unsafe_code)]

//! Tier-0 Clean-Room Rust Horn-Clause + Stateful Multiset Rewriting (MSR)
//! Symbolic Protocol Verification Engine.
//!
//! Pure-Rust, `wasm32`-compatible implementation with zero external solver dependencies:
//! 1. Dolev–Yao term algebra with equational normalization (DH commutativity,
//!    symmetric/asymmetric decryption cancellation, XOR AC-cancellation,
//!    bilinear pairing `pair_e`) and Robinson + finite-variant equational unification.
//! 2. Engine A — ProVerif-style Horn-clause ordered resolution with subsumption pruning,
//!    explicit safety budgets, and derivation-tree trace reconstruction.
//! 3. Engine B — Tamarin-style Stateful Multiset Rewriting (MSR) with linear-fact
//!    consumption, Dolev–Yao intruder knowledge closure, pattern-guided active synthesis,
//!    and trace property checkers (Secrecy, Injective Agreement, Forward Secrecy,
//!    Post-Compromise Security, Revocation Enforcement).
//! 4. Automatic `.oven` `TypedIr` → MSR lowering (`lower_ir_to_msr_models`,
//!    `analyze_ir_symbolic`).

mod horn;
mod horn_solver;
mod intruder;
mod lower;
mod lower_expr;
mod lower_helpers;
mod lower_party;
mod lower_proto;
mod lower_secrets;
mod lower_stmts;
mod msr_engine;
mod msr_match;
mod msr_props;
mod msr_synth;
mod msr_types;
mod term;
mod unify;

pub use horn::{
    dolev_yao_horn_clauses, DerivationStep, HornBudget, HornClause, HornFact, SymbolicVerdict,
};
pub use horn_solver::verify_horn_secrecy;
pub use intruder::{attacker_can_derive, close_intruder_knowledge};
pub use lower::{
    analyze_ir_symbolic, lower_ir_to_msr_models, LoweredProtocolModel, SymbolicProtocolReport,
};
pub use msr_engine::verify_msr_protocol;
pub use msr_types::{
    MsrBudget, MsrFact, MsrInitialState, MsrRule, MsrTraceStep, MsrVerdict, TraceProperty,
};
pub use term::Term;
pub use unify::{apply_subst, compose_subst, unify, unify_equational, Subst};

//! Reusable interprocedural value-flow summaries over ProofOven ASTs.
//!
//! The first consumer is the deterministic-encryption check (Spec 16 SC-04): whether
//! sampled randomness or a nonce parameter actually reaches the returned ciphertext.
//! Summaries are per-callable and per-parameter so Spec 18 Phase 3 can extend the same
//! fixpoint to one-time-mask / unique-nonce / reusable parameter policies.
//!
//! Scope of the fixpoint:
//! - every `fn` and `scheme` method in the compilation unit (including nested modules),
//! - the embedded Layer-1 self-hosted `.oven` stdlib bodies,
//! - resolved stdlib primitive calls (randomness from `ViewTrait::RandomizedApi`),
//! - runtime sampling builtins and `<-$` statements.

mod call_eval;
mod expr_eval;
mod fixpoint;
mod stdlib_cache;
mod stmt_eval;
mod types;

pub(crate) use call_eval::map_call_args_to_params;
pub use types::{
    CallableRole, FunctionFlowSummary, HofMaskCall, ParamFlow, ParamPolicy, ProgramFlowAnalysis,
};

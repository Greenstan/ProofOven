//! Sink-based interprocedural freshness checking for `<-$` samples (Spec 18).
//!
//! Phase 1 extracts the former typechecker §14 pass into its own module and models
//! each sample by a stable `SampleId` plus a variable -> binding map. Phase 2 adds
//! aliases, slices, comprehensions/lambdas, and tuple/if bindings. Phase 3 consumes
//! the shared per-parameter `ProgramFlowAnalysis` summaries from `flow.rs`.

mod bindings;
mod call_check;
mod checker;
mod consts;
mod consume;
mod expr_check;
mod nonce_schedule;
mod nonce_schedule_decls;
mod nonce_schedule_scan;
mod prov;
mod sinks;
mod stmt_check;
mod types;

pub use checker::scan_key_reuse;
pub(crate) use checker::check_nonce_freshness_decls;
pub(crate) use consts::{
    canonical_pad_const_key, fold_pad_const_binary, fold_pad_const_unary,
};
pub(crate) use types::CtOrigin;
pub use types::{KeyReuseFinding, ReuseOperation, ReusePolicy};

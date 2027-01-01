#![forbid(unsafe_code)]

mod soundness;
mod source_cmd;
mod source_ops;
mod suite_cmd;
mod v2_builders;
mod v2_suite;

pub(crate) use soundness::run_soundness_mutant_suite;
pub use soundness::MutantResultRow;
pub use source_cmd::cmd_mutate_source;
pub use suite_cmd::cmd_mutate;

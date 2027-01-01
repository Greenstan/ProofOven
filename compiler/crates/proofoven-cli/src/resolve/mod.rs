#![forbid(unsafe_code)]

mod auto_resolve;
mod cli;
mod engine;
mod law_check;
mod law_scope;
mod materialize;
mod types;

pub use auto_resolve::{run_auto_resolve, AutoResolveWiring};
pub use cli::{cmd_resolve, format_resolve_sections};
pub use engine::{resolve_ast_full, resolve_source_full, resolve_source_json};
pub use materialize::materialize_resolved_source;
pub use types::{
    stdlib_namespace_for_primitive, FullResolveOutput, LawRejection, ResolveJsonReport,
    ResolvedStubJson, ResolvedStubWithSpan,
};

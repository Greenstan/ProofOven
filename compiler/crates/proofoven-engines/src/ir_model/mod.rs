#![forbid(unsafe_code)]
//! Audited symbolic protocol IR (`SymbolicProtocolModel`) lowered from
//! `(&SourceFile, &TypedIr)`.
//!
//! Includes strict identifier sanitization and string escaping to eliminate
//! Tamarin/ProVerif translator-injection attacks, explicit fragment
//! classification (fail-closed on unsupported constructs), and automatic
//! derivation of secrecy, injective-agreement, keystream-uniqueness, and
//! `diff`-equivalence obligations.

mod ast_scan;
mod discover;
mod inline;
mod lower;
mod lower_assign;
mod lower_ctx;
mod lower_expr;
mod obligations;
mod pass1;
mod recv;
mod sanitize;
mod stmt_refs;
mod terms;
#[cfg(test)]
mod tests;
mod types;

pub use discover::{lower_named_protocol, lower_to_symbolic_model};
pub use sanitize::{escape_string_tag, resolve_call_args, sanitize_ident};
pub(crate) use terms::scan_unsupported_role_steps;
pub use types::{
    ModelError, ProtocolRole, RecvExpect, RecvPatternItem, RoleStep, SecurityObligation,
    SymTerm, SymbolicFragment, SymbolicProtocolModel, ThreatModel,
};

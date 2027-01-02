//! Tier C static inverse derivation (Spec 13 §7.3).
//!
//! Transforms a pure `.oven` function AST into a real `.oven` function computing
//! the inverse with respect to one parameter (`wrt`). The resulting AST can be
//! executed, typechecked, formatted, lowered to Lean, and shown via
//! `oven compile --show-derived` / LSP hover.

mod algebra;
mod ast_math;
mod call;
mod callable;
mod comprehension;
mod context;
mod deps;
mod derive;
mod forbidden;
mod format;
mod shape_infer;
mod small_bijection;
mod stmt;
mod transform;
mod type_infer;
mod types;

pub use context::context_from_source_file;
pub use derive::{derive_inverse, derive_inverse_with_trace};
pub use format::format_fn_decl;
pub use types::{DeriveContext, DerivedInverse, FnDecl, NotInvertible, TraceRule};

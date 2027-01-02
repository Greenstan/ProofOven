#![forbid(unsafe_code)]

mod algorithm2e;
mod expr;
mod proofs;
mod protocol;
mod stmt;
mod text;

pub use algorithm2e::render_algorithm2e;
pub use expr::{render_expr, render_pattern, render_type};
pub use protocol::render_cryptocode;
pub use stmt::render_stmt_cryptocode;
pub use text::{
    ascii_to_latex_math, ascii_to_latex_text, escape_latex_text, render_ident, sanitize_latex_label,
};

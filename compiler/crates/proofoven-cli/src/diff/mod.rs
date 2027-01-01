#![forbid(unsafe_code)]

mod analysis;
mod cmd;
mod compact;
mod compact_expr;
mod types;

pub use cmd::cmd_diff;
pub use types::{BigOShift, DeclEntry, ProtoDiff, SecurityDelta};

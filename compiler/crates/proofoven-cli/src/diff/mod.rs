#![forbid(unsafe_code)]

mod analysis;
mod cmd;
mod compact;
mod compact_decl;
mod compact_expr;
mod types;

pub use cmd::cmd_diff;
pub use types::{BigOShift, BodyDiff, DeclEntry, ProtoDiff, SecurityDelta};

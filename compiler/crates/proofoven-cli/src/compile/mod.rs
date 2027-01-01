#![forbid(unsafe_code)]

mod check;
mod compile_cmd;
mod derived;
mod fmt_cmd;
mod init;
mod lint;

pub use check::{cmd_check, cmd_check_watch};
pub use compile_cmd::{cmd_compile, render_lean_module};
pub use fmt_cmd::cmd_fmt;
pub use init::cmd_init;
pub use lint::cmd_lint;

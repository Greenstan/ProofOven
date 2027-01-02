#![forbid(unsafe_code)]

pub mod artifact;
pub mod audit;
pub mod bake;
pub mod bigo;
pub mod cli_docs;
pub mod common;
pub mod compile;
pub mod cook;
pub mod diff;
pub mod doctor;
pub mod estimate;
pub mod exotic;
pub mod kernel;
pub mod kitchen;
pub mod lsp;
pub mod mutate;
pub mod pantry;
pub mod render;
pub mod repl;
pub mod resolve;
pub mod roast;
pub mod rust_codegen;
pub mod sarif;
pub mod scheme_correct;
pub mod studio;
pub mod tui;
pub mod tui_attack;
pub mod workers;

mod cli_args;
mod cli_commands;
mod cli_dispatch;
mod cli_dispatch_verify;
mod exotic_reach;

pub(crate) use cli_args::Cli;
pub use cli_dispatch::{cli_reference_markdown, execute_cli, run_cli};

#![forbid(unsafe_code)]

mod code_actions;
mod code_actions_refactor;
mod format;
mod hints;
mod hover;
mod position;
mod server;
mod symbols;
mod transport;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod wave6_lsp_derived_tests;

pub use code_actions::collect_code_actions;
pub use server::{cmd_lsp, LspState};
pub use symbols::collect_document_symbols;

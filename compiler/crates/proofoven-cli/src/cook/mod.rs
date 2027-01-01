#![forbid(unsafe_code)]

mod aeneas;
mod bin_template;
mod cert;
mod cli;
mod ir_lean;
mod latex;
mod native_bin;
mod options;
mod rust_export;

pub use cert::emit_rust_codegen_cert_lean;
pub use cli::cmd_cook;
pub use options::validate_cook_options;

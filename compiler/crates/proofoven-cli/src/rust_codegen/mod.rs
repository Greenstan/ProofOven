#![forbid(unsafe_code)]
//! Stage B: Pure `#![forbid(unsafe_code)]` Native Rust transpiler.
//!
//! Transpiles pure, typed `.oven` programs into zero-dependency standalone
//! Rust source code that compiles directly with `rustc --edition=2021 -C opt-level=3`.
//! Programs using protocol/cryptographic-game/probabilistic/FFI constructs
//! outside this subset return `Err(reason)` so `cook.rs` transparently falls
//! back to the embedded `proofoven-eval` runner.

mod analysis;
mod analysis_callsites;
mod analysis_collect;
mod analysis_lut;
mod analysis_stats;
mod analysis_types;
mod driver;
mod emit_comp_bin;
mod emit_core;
mod emit_expr;
mod emit_stmt;
mod ident;
mod simplify;
mod types;

pub use driver::try_transpile_to_safe_rust;

#[cfg(test)]
mod tests;

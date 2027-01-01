#![forbid(unsafe_code)]

mod analysis;
mod ast_scan;
mod bake;
mod check_roast;
mod common;
mod protocol_analysis;
mod resolve;
mod resolve_laws;
mod stage_gate;
#[cfg(test)]
mod tests;

use wasm_bindgen::prelude::*;

#[wasm_bindgen]
pub fn check(source: &str) -> String {
    check_roast::check(source)
}

#[wasm_bindgen]
pub fn roast(source: &str, seed_hex: &str, expr: &str) -> String {
    check_roast::roast(source, seed_hex, expr)
}

#[wasm_bindgen]
pub fn bake_l2(source: &str, target_bits: f64, quantum: bool) -> String {
    bake::bake_l2(source, target_bits, quantum)
}

#[wasm_bindgen]
pub fn attack(source: &str) -> String {
    analysis::attack(source)
}

#[wasm_bindgen]
pub fn estimate(source: &str, target_bits: f64, quantum: bool) -> String {
    analysis::estimate(source, target_bits, quantum)
}

#[wasm_bindgen]
pub fn cook_latex(source: &str, style: &str) -> String {
    analysis::cook_latex(source, style)
}

/// Resolve constrained Pillar 6.6 `stub` declarations in `.oven` source, returning
/// byte-identical deterministic JSON matching `oven resolve --json`.
#[wasm_bindgen]
pub fn resolve(src: &str, allow_legacy: bool, quantum: bool) -> String {
    resolve::resolve(src, allow_legacy, quantum)
}

/// Run the Pillar 6.2 observational / trace-equivalence engine on `.oven` protocol source.
#[wasm_bindgen]
pub fn trace_equiv(src: &str) -> String {
    protocol_analysis::trace_equiv(src)
}

/// Run the native bounded symbolic MSR engine (`proofoven-cryptanalysis::symbolic_msr`)
/// on `.oven` protocol source. Always badged `EXPERIMENTAL` (not a replacement for
/// reference Tamarin `1.12.0` / ProVerif `2.05`).
#[wasm_bindgen]
pub fn symbolic_msr(src: &str) -> String {
    protocol_analysis::symbolic_msr(src)
}

/// Verify a canonical `ProofCertificateV1` JSON string in WebAssembly using pure-Rust
/// `proofoven-certcheck`, returning byte-identical deterministic JSON `CertCheckResult`.
#[wasm_bindgen]
pub fn verify_cert(cert_json: &str) -> String {
    bake::verify_cert(cert_json)
}

/// Run the full ProofOven bake pipeline (`parse` -> `lower_and_check` -> L1 falsifier ->
/// game-hop prover -> `emit_certcheck_v1` -> pure-Rust `proofoven-certcheck`) in WebAssembly!
#[wasm_bindgen]
pub fn bake_and_certify_rust(src: &str, quantum: bool) -> String {
    bake::bake_and_certify_rust(src, quantum)
}

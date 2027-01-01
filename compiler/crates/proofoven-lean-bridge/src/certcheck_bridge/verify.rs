//! 1-to-1 differential verifier (`verify_with_certcheck_and_lean`).

use super::lean_emit::emit_lean_from_cert_v1;
use super::{DifferentialCertReport, E_CERTCHECK_LEAN_DIVERGENCE};
use crate::emit::sanitize_module_name;
use crate::runner;
use proofoven_certcheck::{
    check_certificate, check_certificate_with_source_binding, CheckLimits, ProofCertificateV1,
    VerifiedSourceBinding,
};
use std::path::Path;
use std::time::Instant;

/// Feed the EXACT same `ProofCertificateV1` to BOTH pure-Rust `proofoven_certcheck`
/// (fail-closed without a [`VerifiedSourceBinding`]) AND live `lake env lean`.
pub fn verify_with_certcheck_and_lean(
    cert: &ProofCertificateV1,
    lean_root: &Path,
) -> Result<DifferentialCertReport, String> {
    verify_with_certcheck_and_lean_bound(cert, lean_root, None)
}

/// Feed the EXACT same `ProofCertificateV1` to BOTH pure-Rust `proofoven_certcheck`
/// (using an optional caller-attested [`VerifiedSourceBinding`]) AND live `lake env lean`,
/// returning a `DifferentialCertReport` and flagging any disagreement with
/// `E_CERTCHECK_LEAN_DIVERGENCE`.
pub fn verify_with_certcheck_and_lean_bound(
    cert: &ProofCertificateV1,
    lean_root: &Path,
    binding: Option<&VerifiedSourceBinding>,
) -> Result<DifferentialCertReport, String> {
    let rust_start = Instant::now();
    let diff_limits = CheckLimits::default();
    let rust_res = match binding {
        Some(b) => check_certificate_with_source_binding(cert, &diff_limits, b),
        None => check_certificate(cert, &diff_limits),
    };
    let rust_elapsed_us = rust_start.elapsed().as_micros() as u64;

    let lean_source = emit_lean_from_cert_v1(cert);
    let mod_name = format!(
        "ProofOven.Cert.V1.{}",
        sanitize_module_name(&format!("{}_{}", cert.protocol_name, cert.theorem_name))
    );
    let lean_res = runner::verify_lean_source(&mod_name, &lean_source, lean_root)?;

    let rust_ok = rust_res.accepted;
    let lean_ok = lean_res.verified && lean_res.axiom_audit_clean;
    let agreed = rust_ok == lean_ok;

    let mut rust_reasons = Vec::new();
    if let Some(reason) = rust_res.reject_reason {
        rust_reasons.push(reason.to_string());
    }
    if !agreed {
        rust_reasons.push(format!(
            "{E_CERTCHECK_LEAN_DIVERGENCE}: pure-Rust proofoven-certcheck returned rust_ok={rust_ok} while live Lean 4 returned lean_ok={lean_ok} for cert {}",
            rust_res.cert_blake3
        ));
    }

    Ok(DifferentialCertReport {
        rust_ok,
        lean_ok,
        agreed,
        rust_elapsed_us,
        lean_elapsed_ms: lean_res.elapsed_ms,
        cert_blake3: rust_res.cert_blake3,
        rust_reasons,
        lean_stderr: lean_res.stderr,
    })
}

//! Canonical BLAKE3 digest computation for `ProofCertificateV3`.

use super::types::{CoreProg, CoreStepV3, ProofCertificateV3};
use serde::Serialize;

#[derive(Serialize)]
struct CertV3DigestPayload<'a> {
    schema_version: u32,
    theorem_name: &'a str,
    scheme_name: &'a str,
    notion_name: &'a str,
    assumption_name: &'a str,
    reduction_name: &'a str,
    trusted_instance: &'a Option<String>,
    cost_summary: &'a str,
    real_game: &'a CoreProg,
    ddh_real_composed: &'a CoreProg,
    ddh_ideal_composed: &'a CoreProg,
    real_steps: &'a [CoreStepV3],
    ideal_steps: &'a [CoreStepV3],
}

/// Compute the deterministic 64-char hex BLAKE3 digest over ALL semantic and metadata fields
/// of `ProofCertificateV3` (excluding `core_blake3` itself) (`RT-W1-1`).
pub fn compute_cert_v3_blake3(cert: &ProofCertificateV3) -> String {
    let payload = CertV3DigestPayload {
        schema_version: cert.schema_version,
        theorem_name: &cert.theorem_name,
        scheme_name: &cert.scheme_name,
        notion_name: &cert.notion_name,
        assumption_name: &cert.assumption_name,
        reduction_name: &cert.reduction_name,
        trusted_instance: &cert.trusted_instance,
        cost_summary: &cert.cost_summary,
        real_game: &cert.real_game,
        ddh_real_composed: &cert.ddh_real_composed,
        ddh_ideal_composed: &cert.ddh_ideal_composed,
        real_steps: &cert.real_steps,
        ideal_steps: &cert.ideal_steps,
    };
    let bytes = serde_json::to_vec(&payload).unwrap_or_default();
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"ProofOven.ProofCertificateV3.CoreDigest:");
    hasher.update(&bytes);
    hasher.finalize().to_hex().to_string()
}

/// Compute the canonical 64-char hex BLAKE3 digest of the canonical JSON encoding of
/// `(real, ddh_real, ddh_ideal)`.
pub fn compute_core_v3_blake3(
    real: &CoreProg,
    ddh_real: &CoreProg,
    ddh_ideal: &CoreProg,
) -> String {
    let bytes = serde_json::to_vec(&(real, ddh_real, ddh_ideal)).unwrap_or_default();
    blake3::hash(&bytes).to_hex().to_string()
}

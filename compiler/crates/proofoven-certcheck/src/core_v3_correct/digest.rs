//! BLAKE3 core digest computation and sealing for `ProofCertificateV3Correct`.

use super::types::{CCScheme, CorrectProof, ProofCertificateV3Correct};
use serde::Serialize;

#[derive(Serialize)]
struct CorrectDigestPayload<'a> {
    schema_version: u32,
    kind: &'a str,
    theorem_name: &'a str,
    scheme_name: &'a str,
    scheme_kind: &'a str,
    core: &'a CCScheme,
    proof: &'a CorrectProof,
}

pub fn compute_correct_cert_v3_blake3(cert: &ProofCertificateV3Correct) -> String {
    let payload = CorrectDigestPayload {
        schema_version: cert.schema_version,
        kind: &cert.kind,
        theorem_name: &cert.theorem_name,
        scheme_name: &cert.scheme_name,
        scheme_kind: &cert.scheme_kind,
        core: &cert.core,
        proof: &cert.proof,
    };
    let bytes = serde_json::to_vec(&payload).unwrap_or_default();
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"ProofOven.ProofCertificateV3Correct.CoreDigest:");
    hasher.update(&bytes);
    hasher.finalize().to_hex().to_string()
}

impl ProofCertificateV3Correct {
    pub fn seal_core_blake3(&mut self) {
        self.core_blake3 = compute_correct_cert_v3_blake3(self);
    }
}

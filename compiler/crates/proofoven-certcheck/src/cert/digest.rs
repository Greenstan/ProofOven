use super::types::{AttachedLratProof, ProofCertificateV1, RigorLevel};
use crate::hop::HopProof;
use crate::rat::RatBound;
use serde::Serialize;

#[derive(Serialize)]
struct PureDigestPayload<'a> {
    schema_version: u32,
    rigor_level: RigorLevel,
    protocol_name: &'a str,
    theorem_name: &'a str,
    typed_ir_blake3: &'a str,
    claim_start: &'a str,
    claim_end: &'a str,
    declared_assumptions: &'a [String],
    claimed_bound: &'a RatBound,
    hops: &'a [HopProof],
    axioms: &'a [String],
    lrat_proofs: &'a [AttachedLratProof],
}

impl ProofCertificateV1 {
    /// Compute the deterministic BLAKE3 hex digest over the pure proof payload
    /// (all semantic certificate fields excluding `proof_pure_digest` itself).
    pub fn compute_pure_digest(&self) -> String {
        let payload = PureDigestPayload {
            schema_version: self.schema_version,
            rigor_level: self.rigor_level,
            protocol_name: &self.protocol_name,
            theorem_name: &self.theorem_name,
            typed_ir_blake3: &self.typed_ir_blake3,
            claim_start: &self.claim_start,
            claim_end: &self.claim_end,
            declared_assumptions: &self.declared_assumptions,
            claimed_bound: &self.claimed_bound,
            hops: &self.hops,
            axioms: &self.axioms,
            lrat_proofs: &self.lrat_proofs,
        };
        let bytes = serde_json::to_vec(&payload).unwrap_or_default();
        let mut hasher = blake3::Hasher::new();
        hasher.update(b"ProofOven.ProofCertificateV1.PureDigest:");
        hasher.update(&bytes);
        hasher.finalize().to_hex().to_string()
    }

    /// Populate `proof_pure_digest` with the canonical digest of this certificate.
    pub fn seal_pure_digest(&mut self) {
        self.proof_pure_digest = self.compute_pure_digest();
    }
}

/// Compute a deterministic BLAKE3 receipt hash for a `ProofCertificateV1`.
pub fn compute_cert_blake3(cert: &ProofCertificateV1) -> String {
    let bytes = serde_json::to_vec(cert).unwrap_or_default();
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"ProofOven.ProofCertificateV1.Receipt:");
    hasher.update(&bytes);
    hasher.finalize().to_hex().to_string()
}

pub(crate) fn is_valid_blake3_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

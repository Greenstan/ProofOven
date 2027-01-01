//! Simulation AST, proof steps, certificate structures, limits, and BLAKE3 digest.

use serde::{Deserialize, Serialize};

/// Required `schema_version` for `ProofCertificateV3Sim`.
pub const SIM_V3_SCHEMA_VERSION: u32 = 3;

/// Required `kind` discriminator for `ProofCertificateV3Sim`.
pub const SIM_V3_KIND: &str = "simulation";

/// Maximum parties supported in passive corruption-set enumeration.
pub const MAX_SIM_PARTIES: u64 = 32;

/// Maximum corruption cases accepted in a single certificate.
pub const MAX_SIM_CASES: usize = 4_096;

/// Maximum AST depth of any `SimExpr` or `SimStepV3`.
pub const MAX_SIM_EXPR_DEPTH: usize = 128;

/// Maximum AST nodes across a `SimExpr`.
pub const MAX_SIM_EXPR_NODES: usize = 16_384;

/// Maximum finite modulus allowed by `eval_sim_view_dist_rust` to prevent OOM.
pub const MAX_SIM_FIN_EVAL_MODULUS: u64 = 65_536;

// ============================================================================
// 1. Deep-Embedded Simulation AST & Proof Steps (1-to-1 mirror of CoreV3Sim.lean)
// ============================================================================

/// Deep-embedded simulation expression AST mirroring `ProofOven.Kernel.CoreV3Sim.SimExpr`.
/// `HonestInput` is strictly forbidden inside isolated simulator expressions.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum SimExpr {
    HonestInput { party: String },
    Leakage { name: String },
    SampleVar { name: String },
    ConstNat { v: u64 },
    ModAdd { a: Box<SimExpr>, b: Box<SimExpr> },
    ModMul { a: Box<SimExpr>, b: Box<SimExpr> },
    Pair { a: Box<SimExpr>, b: Box<SimExpr> },
    WrongSimOp { tag: String },
}

/// Verified simulation-equivalence proof step mirroring `ProofOven.Kernel.CoreV3Sim.SimStepV3`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum SimStepV3 {
    OtpUniformMask {
        honest_party: String,
    },
    ShamirLinearMask {
        honest_party: String,
        party_idx: u64,
        inv_idx: u64,
    },
    PairLeft {
        step: Box<SimStepV3>,
    },
    PairRight {
        step: Box<SimStepV3>,
    },
}

/// Certificate for a single passive corruption case mirroring `CorruptionCaseCert`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CorruptionCaseCert {
    pub case_name: String,
    pub corrupted_parties: Vec<u64>,
    pub real_sample_var: String,
    pub sim_sample_var: String,
    pub real_view: SimExpr,
    pub sim_view: SimExpr,
    pub step: SimStepV3,
}

/// Canonical Spec 15 Slice 3 simulation security certificate (`ProofCertificateV3Sim`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProofCertificateV3Sim {
    pub schema_version: u32,
    pub kind: String,
    pub theorem_name: String,
    pub protocol_name: String,
    pub functionality_name: String,
    pub modulus: u64,
    pub total_parties: u64,
    pub threshold: u64,
    pub declared_leakage: Vec<String>,
    pub cases: Vec<CorruptionCaseCert>,
    pub sim_blake3: String,
}

#[derive(Serialize)]
struct SimV3DigestPayload<'a> {
    schema_version: u32,
    kind: &'a str,
    theorem_name: &'a str,
    protocol_name: &'a str,
    functionality_name: &'a str,
    modulus: u64,
    total_parties: u64,
    threshold: u64,
    declared_leakage: &'a [String],
    cases: &'a [CorruptionCaseCert],
}

impl ProofCertificateV3Sim {
    /// Compute and populate `self.sim_blake3` over all semantic fields.
    pub fn seal_sim_blake3(&mut self) {
        self.sim_blake3 = compute_sim_v3_blake3(self);
    }
}

/// Structured verification outcome returned by `check_sim_cert_v3` and `check_sim_cert_v3_json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CertCheckResultV3Sim {
    pub accepted: bool,
    pub sim_blake3: String,
    pub cases_checked: usize,
    pub error: Option<String>,
}

impl CertCheckResultV3Sim {
    pub(super) fn accept(sim_blake3: String, cases_checked: usize) -> Self {
        Self {
            accepted: true,
            sim_blake3,
            cases_checked,
            error: None,
        }
    }

    pub(super) fn reject(
        sim_blake3: String,
        cases_checked: usize,
        error: impl Into<String>,
    ) -> Self {
        Self {
            accepted: false,
            sim_blake3,
            cases_checked,
            error: Some(error.into()),
        }
    }
}

/// Compute the canonical 64-char hex BLAKE3 digest of a `ProofCertificateV3Sim`
/// (all semantic fields excluding `sim_blake3` itself).
pub fn compute_sim_v3_blake3(cert: &ProofCertificateV3Sim) -> String {
    let payload = SimV3DigestPayload {
        schema_version: cert.schema_version,
        kind: &cert.kind,
        theorem_name: &cert.theorem_name,
        protocol_name: &cert.protocol_name,
        functionality_name: &cert.functionality_name,
        modulus: cert.modulus,
        total_parties: cert.total_parties,
        threshold: cert.threshold,
        declared_leakage: &cert.declared_leakage,
        cases: &cert.cases,
    };
    let bytes = serde_json::to_vec(&payload).unwrap_or_default();
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"ProofOven.ProofCertificateV3Sim:");
    hasher.update(&bytes);
    hasher.finalize().to_hex().to_string()
}

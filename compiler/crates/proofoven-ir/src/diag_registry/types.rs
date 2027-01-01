//! Core diagnostic registry types.

use crate::diag::Severity;
use serde::{Deserialize, Serialize};

/// High-level documentation section / diagnostic family matching `docs/reference/diagnostics.md`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum DiagnosticCategory {
    SyntaxTypePurity,
    AdequacyAndInfoFlow,
    ProverRewriteLean,
    CryptanalysisProtocolZk,
    WarningsAndGuardrails,
    CertCheck,
}

impl DiagnosticCategory {
    /// Ordered list of all documentation sections.
    pub const ALL: &'static [DiagnosticCategory] = &[
        DiagnosticCategory::SyntaxTypePurity,
        DiagnosticCategory::AdequacyAndInfoFlow,
        DiagnosticCategory::ProverRewriteLean,
        DiagnosticCategory::CryptanalysisProtocolZk,
        DiagnosticCategory::WarningsAndGuardrails,
        DiagnosticCategory::CertCheck,
    ];

    pub const fn section_number(self) -> usize {
        match self {
            DiagnosticCategory::SyntaxTypePurity => 1,
            DiagnosticCategory::AdequacyAndInfoFlow => 2,
            DiagnosticCategory::ProverRewriteLean => 3,
            DiagnosticCategory::CryptanalysisProtocolZk => 4,
            DiagnosticCategory::WarningsAndGuardrails => 5,
            DiagnosticCategory::CertCheck => 6,
        }
    }

    pub const fn heading(self) -> &'static str {
        match self {
            DiagnosticCategory::SyntaxTypePurity => {
                "Syntax, Type & Purity Errors (`E_SYN_*`, `E_TYPE_*`, `E_PROOF_*`, `E_SCHEME_*`, `E_PACK_*`)"
            }
            DiagnosticCategory::AdequacyAndInfoFlow => {
                "Model Adequacy Gates 1-7 & Info-Flow (`E_ADEQ_*`, `E_INFOFLOW_*`)"
            }
            DiagnosticCategory::ProverRewriteLean => {
                "Security Prover, Rewrite Engine, Bound Algebra & Lean 4 Kernel (`E_PROVER_*`, `E_REFINE_*`, `E_REWRITE_*`, `E_LEAN_*`, `E_REDUCTION_*`, `E_COMPLEX_*`)"
            }
            DiagnosticCategory::CryptanalysisProtocolZk => {
                "Cryptanalysis, Protocol, ZK & ROS Findings (`E_BROKEN_*`, `E_LEGACY_*`, `E_PROTO_*`, `E_ZK_*`, `E_FS_*`, `E_NONCE_*`, `E_CA_*`, `BRK-*`)"
            }
            DiagnosticCategory::WarningsAndGuardrails => {
                "Warnings & Security-Profile Guardrails (`W_*`)"
            }
            DiagnosticCategory::CertCheck => {
                "Independent Pure-Rust Certificate Verifier (`E_CERT_*`, `E_CERT_V2_*`)"
            }
        }
    }

    pub const fn second_column_header(self) -> &'static str {
        match self {
            DiagnosticCategory::SyntaxTypePurity => "Severity",
            DiagnosticCategory::AdequacyAndInfoFlow => "Gate / Pass",
            DiagnosticCategory::ProverRewriteLean => "Severity",
            DiagnosticCategory::CryptanalysisProtocolZk => "Pillar",
            DiagnosticCategory::WarningsAndGuardrails => "Severity",
            DiagnosticCategory::CertCheck => "Severity",
        }
    }

    pub const fn intro_paragraph(self) -> Option<&'static str> {
        match self {
            DiagnosticCategory::CertCheck => Some(
                "`proofoven-certcheck` is ProofOven's independent, `#![forbid(unsafe_code)]`, `wasm32`-clean L3 certificate verifier (default in `oven bake` and `oven verify-cert`). Every rejected `ProofCertificateV1` or `ProofCertificateV2` returns a deterministic `E_CERT_*` or `E_CERT_V2_*` diagnostic code mirroring `ProofOven.Kernel` and `ProofOven.Kernel.HopProofV2` 1-to-1.",
            ),
            _ => None,
        }
    }
}

/// Lifecycle status of a registered diagnostic code.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum DiagnosticStatus {
    /// Actively emitted by a compiler, prover, runtime, cryptanalysis, or certcheck pass.
    Active,
    /// Registered ahead of implementation (Phase 11 / Spec 14 / Spec 15 or pending pass).
    Reserved,
    /// Static baseline audit row displayed by `oven attack --tui`, not emitted by a detector.
    TuiBaseline,
}

impl DiagnosticStatus {
    pub const fn label(self) -> &'static str {
        match self {
            DiagnosticStatus::Active => "Active",
            DiagnosticStatus::Reserved => "Reserved",
            DiagnosticStatus::TuiBaseline => "TUI baseline",
        }
    }
}

/// Static specification for a single ProofOven diagnostic code.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct DiagnosticSpec {
    pub code: &'static str,
    pub severity: Severity,
    pub verdict_hint: &'static str,
    pub category: DiagnosticCategory,
    pub emitter_crate: &'static str,
    pub status: DiagnosticStatus,
    pub meaning: &'static str,
    pub recommended_fix: &'static str,
}


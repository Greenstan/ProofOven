//! Shared claim-provenance and toolchain-pin audit types.
//!
//! These types make the evidentiary basis of every verification claim explicit
//! (Lean 4 v3 kernel proof, external engine run, heuristic estimate, or
//! assumed/unchecked) and record whether active external toolchains matched
//! their pinned versions.

use crate::diag::OvenVerdict;
use serde::{Deserialize, Serialize};

/// Evidentiary provenance for a reported verification claim.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ClaimProvenance {
    /// Certified by the Lean 4 ProofOven kernel (v3) with an optional core digest.
    LeanKernelV3 {
        theorem_name: String,
        core_digest: Option<String>,
    },
    /// Verified by an external solver/prover engine (e.g., CryptoVerif, EasyCrypt, Z3).
    ExternalEngine {
        tool: String,
        version: Option<String>,
        model_digest: Option<String>,
    },
    /// Produced by an analytical or heuristic estimator under stated assumptions.
    HeuristicEstimate {
        model: String,
        assumptions: Vec<String>,
    },
    /// Assumed without proof or left unchecked for the stated reason.
    AssumedOrUnchecked { reason: String },
}

impl ClaimProvenance {
    /// Returns `true` only for [`ClaimProvenance::LeanKernelV3`].
    pub fn is_kernel_certified(&self) -> bool {
        match self {
            Self::LeanKernelV3 { .. } => true,
            Self::ExternalEngine { .. }
            | Self::HeuristicEstimate { .. }
            | Self::AssumedOrUnchecked { .. } => false,
        }
    }

    /// Returns `true` only for [`ClaimProvenance::ExternalEngine`].
    pub fn is_externally_verified(&self) -> bool {
        match self {
            Self::ExternalEngine { .. } => true,
            Self::LeanKernelV3 { .. }
            | Self::HeuristicEstimate { .. }
            | Self::AssumedOrUnchecked { .. } => false,
        }
    }

    /// Returns `true` only for [`ClaimProvenance::HeuristicEstimate`].
    pub fn is_heuristic(&self) -> bool {
        match self {
            Self::HeuristicEstimate { .. } => true,
            Self::LeanKernelV3 { .. }
            | Self::ExternalEngine { .. }
            | Self::AssumedOrUnchecked { .. } => false,
        }
    }

    /// Returns `true` only for [`ClaimProvenance::AssumedOrUnchecked`].
    pub fn is_unchecked(&self) -> bool {
        match self {
            Self::AssumedOrUnchecked { .. } => true,
            Self::LeanKernelV3 { .. }
            | Self::ExternalEngine { .. }
            | Self::HeuristicEstimate { .. } => false,
        }
    }

    /// Short human-readable label for this provenance kind.
    pub fn label(&self) -> &'static str {
        match self {
            Self::LeanKernelV3 { .. } => "lean-kernel-v3",
            Self::ExternalEngine { .. } => "external-engine",
            Self::HeuristicEstimate { .. } => "heuristic-estimate",
            Self::AssumedOrUnchecked { .. } => "assumed-or-unchecked",
        }
    }
}

/// Audit entry pairing a claim and its verdict with its [`ClaimProvenance`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClaimAuditRecord {
    pub target: String,
    pub claim: String,
    pub verdict: OvenVerdict,
    pub provenance: ClaimProvenance,
}

/// Version-pin check status for a toolchain dependency.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ToolchainPinStatus {
    /// Detected version matches the required pin.
    PinnedMatch,
    /// Detected version differs from the required pin.
    VersionMismatch { required: String, detected: String },
    /// External binary is not available in the current environment.
    Unavailable,
    /// Implemented built-in with no external binary to pin.
    BuiltIn,
}

/// Audit record for one toolchain dependency.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ToolchainRecord {
    pub tool_id: String,
    pub binary: Option<String>,
    pub required_pin: String,
    pub detected_version: Option<String>,
    pub status: ToolchainPinStatus,
}

/// Aggregated toolchain-pin audit summary.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ToolchainAudit {
    pub records: Vec<ToolchainRecord>,
    pub all_active_pinned: bool,
    pub warnings: Vec<String>,
}

impl ToolchainAudit {
    /// Build a [`ToolchainAudit`] from individual records, flagging every
    /// [`ToolchainPinStatus::VersionMismatch`] as a warning and setting
    /// `all_active_pinned` to `false` if any mismatch is present.
    pub fn from_records(records: Vec<ToolchainRecord>) -> Self {
        let mut warnings = Vec::new();
        for record in &records {
            if let ToolchainPinStatus::VersionMismatch { required, detected } = &record.status {
                warnings.push(format!(
                    "toolchain '{}' version mismatch: required '{}', detected '{}'",
                    record.tool_id, required, detected
                ));
            }
        }
        let all_active_pinned = !records
            .iter()
            .any(|r| matches!(r.status, ToolchainPinStatus::VersionMismatch { .. }));
        Self {
            records,
            all_active_pinned,
            warnings,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn claim_provenance_predicates_partition_all_variants() {
        let cases = [
            (
                ClaimProvenance::LeanKernelV3 { theorem_name: "ind_cpa".into(), core_digest: Some("blake3:0123".into()) },
                [true, false, false, false],
                "lean-kernel-v3",
            ),
            (
                ClaimProvenance::ExternalEngine { tool: "cryptoverif".into(), version: Some("2.08".into()), model_digest: None },
                [false, true, false, false],
                "external-engine",
            ),
            (
                ClaimProvenance::HeuristicEstimate { model: "bkz-core-svp".into(), assumptions: vec!["classical".into()] },
                [false, false, true, false],
                "heuristic-estimate",
            ),
            (
                ClaimProvenance::AssumedOrUnchecked { reason: "external oracle".into() },
                [false, false, false, true],
                "assumed-or-unchecked",
            ),
        ];

        for (prov, expected, expected_label) in cases {
            let actual = [
                prov.is_kernel_certified(),
                prov.is_externally_verified(),
                prov.is_heuristic(),
                prov.is_unchecked(),
            ];
            assert_eq!(actual, expected, "unexpected predicates for {prov:?}");
            assert_eq!(prov.label(), expected_label);
        }
    }

    #[test]
    fn claim_provenance_and_audit_record_serde_roundtrip() -> Result<(), serde_json::Error> {
        let records = [
            ClaimAuditRecord {
                target: "MyScheme".into(),
                claim: "IND-CPA".into(),
                verdict: OvenVerdict::Baked,
                provenance: ClaimProvenance::LeanKernelV3 { theorem_name: "my_scheme_ind_cpa".into(), core_digest: Some("blake3:deadbeef".into()) },
            },
            ClaimAuditRecord {
                target: "MyProto".into(),
                claim: "secrecy".into(),
                verdict: OvenVerdict::Proofed,
                provenance: ClaimProvenance::ExternalEngine { tool: "proverif".into(), version: Some("2.05".into()), model_digest: Some("blake3:cafebabe".into()) },
            },
            ClaimAuditRecord {
                target: "LweParams".into(),
                claim: "128-bit".into(),
                verdict: OvenVerdict::Proofed,
                provenance: ClaimProvenance::HeuristicEstimate { model: "dual-sieve".into(), assumptions: vec!["core-svp".into(), "quantum".into()] },
            },
            ClaimAuditRecord {
                target: "ExternalHash".into(),
                claim: "CRHF".into(),
                verdict: OvenVerdict::NoClaims,
                provenance: ClaimProvenance::AssumedOrUnchecked { reason: "axiomatized primitive".into() },
            },
        ];

        for record in records {
            let json = serde_json::to_string(&record)?;
            let decoded: ClaimAuditRecord = serde_json::from_str(&json)?;
            assert_eq!(decoded, record);
        }
        Ok(())
    }

    #[test]
    fn toolchain_audit_from_records_and_serde_roundtrip() -> Result<(), serde_json::Error> {
        let rec = |tool_id: &str, binary: Option<&str>, pin: &str, det: Option<&str>, status| ToolchainRecord {
            tool_id: tool_id.into(),
            binary: binary.map(Into::into),
            required_pin: pin.into(),
            detected_version: det.map(Into::into),
            status,
        };

        let clean = ToolchainAudit::from_records(vec![
            rec("lean", Some("lean"), "4.16.0", Some("4.16.0"), ToolchainPinStatus::PinnedMatch),
            rec("certcheck", None, "built-in", None, ToolchainPinStatus::BuiltIn),
            rec("easycrypt", Some("easycrypt"), "1.0.0", None, ToolchainPinStatus::Unavailable),
        ]);
        assert!(clean.all_active_pinned);
        assert!(clean.warnings.is_empty());
        assert_eq!(serde_json::from_str::<ToolchainAudit>(&serde_json::to_string(&clean)?)?, clean);

        let mismatch = ToolchainAudit::from_records(vec![
            rec("z3", Some("z3"), "4.13.0", Some("4.12.2"), ToolchainPinStatus::VersionMismatch { required: "4.13.0".into(), detected: "4.12.2".into() }),
            rec("proverif", Some("proverif"), "2.05", Some("2.04"), ToolchainPinStatus::VersionMismatch { required: "2.05".into(), detected: "2.04".into() }),
            rec("lean", Some("lean"), "4.16.0", Some("4.16.0"), ToolchainPinStatus::PinnedMatch),
        ]);
        assert!(!mismatch.all_active_pinned);
        assert_eq!(mismatch.warnings.len(), 2);
        assert!(mismatch.warnings[0].contains("z3") && mismatch.warnings[0].contains("4.13.0") && mismatch.warnings[0].contains("4.12.2"));
        assert!(mismatch.warnings[1].contains("proverif") && mismatch.warnings[1].contains("2.05") && mismatch.warnings[1].contains("2.04"));
        assert_eq!(serde_json::from_str::<ToolchainAudit>(&serde_json::to_string(&mismatch)?)?, mismatch);
        Ok(())
    }
}

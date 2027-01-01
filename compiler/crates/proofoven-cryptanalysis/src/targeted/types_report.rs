//! Audit policy, attack budgets, check results, and report structures.

use super::types_targets::ConcreteTarget;
use crate::witness::{AttackWitness, EpistemicHorizonReceipt};
use proofoven_ir::{DiagnosticEnvelope, OvenVerdict, Severity};
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct AuditPolicy {
    pub min_rsa_bits: u32,
    pub min_ec_order_bits: u32,
    pub max_dlog_order_bits: u32,
    pub max_hnp_samples: usize,
    pub max_lwe_dim: usize,
    /// Explicit overrides for S-box weakness thresholds.
    pub sbox_max_ddt: Option<u32>,
    pub sbox_max_lat: Option<i32>,
    /// If a candidate supplies private/CRT components, require them consistent.
    pub require_private_key_consistency: bool,
}

impl Default for AuditPolicy {
    fn default() -> Self {
        Self {
            min_rsa_bits: 2048,
            min_ec_order_bits: 224,
            max_dlog_order_bits: 32,
            max_hnp_samples: 64,
            max_lwe_dim: 48,
            sbox_max_ddt: None,
            sbox_max_lat: None,
            require_private_key_consistency: true,
        }
    }
}

#[derive(Debug, Clone)]
pub struct AttackBudget {
    pub max_ops: u64,
    pub used_ops: u64,
    pub max_lattice_dim: usize,
}

impl Default for AttackBudget {
    fn default() -> Self {
        Self {
            max_ops: 40_000_000,
            used_ops: 0,
            max_lattice_dim: 48,
        }
    }
}

impl AttackBudget {
    pub fn remaining(&self) -> u64 {
        self.max_ops.saturating_sub(self.used_ops)
    }

    pub fn charge(&mut self, ops: u64) -> bool {
        if self.used_ops.saturating_add(ops) > self.max_ops {
            self.used_ops = self.max_ops;
            false
        } else {
            self.used_ops += ops;
            true
        }
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum CheckStatus {
    Broken { attack_id: String },
    Passed,
    Warning { code: String },
    Skipped { reason: String },
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CheckResult {
    pub name: String,
    pub status: CheckStatus,
    pub detail: String,
}

impl CheckResult {
    pub(super) fn passed(name: impl Into<String>, detail: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            status: CheckStatus::Passed,
            detail: detail.into(),
        }
    }

    pub(super) fn skipped(name: impl Into<String>, reason: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            status: CheckStatus::Skipped {
                reason: reason.into(),
            },
            detail: String::new(),
        }
    }

    pub(super) fn broken(name: impl Into<String>, attack_id: &str, detail: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            status: CheckStatus::Broken {
                attack_id: attack_id.to_string(),
            },
            detail: detail.into(),
        }
    }

    pub(super) fn warning(name: impl Into<String>, code: &str, detail: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            status: CheckStatus::Warning {
                code: code.to_string(),
            },
            detail: detail.into(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TargetAuditReport {
    pub target_name: String,
    pub target_kind: String,
    pub checks: Vec<CheckResult>,
    pub witnesses: Vec<AttackWitness>,
    pub diagnostics: Vec<DiagnosticEnvelope>,
    pub horizon: EpistemicHorizonReceipt,
}

impl TargetAuditReport {
    pub fn has_broken(&self) -> bool {
        !self.witnesses.is_empty()
            || self.diagnostics.iter().any(|d| {
                d.severity == Severity::Error && d.verdict_impact == OvenVerdict::Burnt
            })
    }

    pub fn has_policy_warning(&self) -> bool {
        self.checks.iter().any(|c| {
            matches!(
                &c.status,
                CheckStatus::Warning { code }
                    if code.starts_with("W_KEY_") || code.starts_with("W_SYM_")
            )
        })
    }

    pub fn has_skipped(&self) -> bool {
        self.checks
            .iter()
            .any(|c| matches!(c.status, CheckStatus::Skipped { .. }))
    }

    pub fn verdict(&self) -> OvenVerdict {
        if self.has_broken() {
            OvenVerdict::Burnt
        } else if self.has_policy_warning() {
            OvenVerdict::BurntWeak
        } else if self.has_skipped() {
            OvenVerdict::Underbaked
        } else {
            OvenVerdict::Baked
        }
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct KeySelectionReport {
    pub selected: Option<String>,
    pub selected_target_kind: Option<String>,
    pub eligible: Vec<String>,
    pub rejected: Vec<SelectionRejection>,
    pub rationale: String,
    pub recommendations: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct SelectionRejection {
    pub id: String,
    pub reasons: Vec<String>,
}

fn serialize_concrete_audit_verdict<S>(
    verdict: &OvenVerdict,
    serializer: S,
) -> Result<S::Ok, S::Error>
where
    S: serde::Serializer,
{
    match verdict {
        OvenVerdict::Baked => serializer.serialize_str("NoAttackFound"),
        other => other.serialize(serializer),
    }
}

fn deserialize_concrete_audit_verdict<'de, D>(deserializer: D) -> Result<OvenVerdict, D::Error>
where
    D: serde::Deserializer<'de>,
{
    let s = String::deserialize(deserializer)?;
    if s == "NoAttackFound" {
        return Ok(OvenVerdict::Baked);
    }
    OvenVerdict::deserialize(serde::de::value::StringDeserializer::<D::Error>::new(s))
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ConcreteAuditReport {
    #[serde(
        serialize_with = "serialize_concrete_audit_verdict",
        deserialize_with = "deserialize_concrete_audit_verdict"
    )]
    pub verdict: OvenVerdict,
    pub targets: Vec<TargetAuditReport>,
    pub witnesses: Vec<AttackWitness>,
    pub diagnostics: Vec<DiagnosticEnvelope>,
    pub horizon: EpistemicHorizonReceipt,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub selection: Option<KeySelectionReport>,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct KeyCandidate {
    pub id: String,
    pub target: ConcreteTarget,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct SelectionPolicy {
    #[serde(flatten)]
    pub audit: AuditPolicy,
    /// Minimum estimated parameter security above the policy floor.
    #[serde(default)]
    pub require_parity: bool,
}

impl Default for SelectionPolicy {
    fn default() -> Self {
        Self {
            audit: AuditPolicy::default(),
            require_parity: false,
        }
    }
}


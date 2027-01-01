//! Shared verification outcome and stage-audit types.
//!
//! These types distinguish verified passes, verified failures, explicit skips,
//! and budget/timeout exhaustion so callers never conflate skipped or
//! budget-exhausted checks with passing checks.

use serde::{Deserialize, Serialize};

/// Outcome of a single verification or self-consistency check.
///
/// Intentionally omits any `passed_or_skipped` helper so callers must handle
/// [`CheckOutcome::Skipped`] and [`CheckOutcome::BudgetExhausted`] explicitly.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum CheckOutcome<W = String> {
    /// The check actually ran and succeeded.
    CheckedPass,
    /// The check ran (or failed closed while parsing/validating) and failed.
    CheckedFail(W),
    /// The check did not run because it was not applicable or explicitly skipped.
    Skipped { reason: String },
    /// The check hit a timeout or resource budget before reaching a verdict.
    BudgetExhausted { limit: String },
}

impl<W> CheckOutcome<W> {
    /// Returns `true` only when the check actually ran and passed.
    pub fn is_pass(&self) -> bool {
        match self {
            Self::CheckedPass => true,
            Self::CheckedFail(_) | Self::Skipped { .. } | Self::BudgetExhausted { .. } => false,
        }
    }

    /// Returns `true` only for [`CheckOutcome::CheckedFail`].
    pub fn is_fail(&self) -> bool {
        match self {
            Self::CheckedFail(_) => true,
            Self::CheckedPass | Self::Skipped { .. } | Self::BudgetExhausted { .. } => false,
        }
    }

    /// Returns `true` only for [`CheckOutcome::Skipped`].
    pub fn is_skipped(&self) -> bool {
        match self {
            Self::Skipped { .. } => true,
            Self::CheckedPass | Self::CheckedFail(_) | Self::BudgetExhausted { .. } => false,
        }
    }

    /// Returns `true` only for [`CheckOutcome::BudgetExhausted`].
    pub fn is_budget_exhausted(&self) -> bool {
        match self {
            Self::BudgetExhausted { .. } => true,
            Self::CheckedPass | Self::CheckedFail(_) | Self::Skipped { .. } => false,
        }
    }

    /// Returns `true` when a failure was recorded.
    pub fn has_failure(&self) -> bool {
        match self {
            Self::CheckedFail(_) => true,
            Self::CheckedPass | Self::Skipped { .. } | Self::BudgetExhausted { .. } => false,
        }
    }

    /// Returns `true` when the check did not produce a pass or fail verdict.
    pub fn is_inconclusive(&self) -> bool {
        match self {
            Self::Skipped { .. } | Self::BudgetExhausted { .. } => true,
            Self::CheckedPass | Self::CheckedFail(_) => false,
        }
    }
}

/// Execution status of a pipeline stage recorded in a [`StageAudit`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum StageRunStatus {
    Ran,
    Skipped { reason: String },
    Cached,
    TimedOut,
    BudgetExhausted { limit: String },
}

/// Audit record for one executed, cached, skipped, or interrupted pipeline stage.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StageAudit {
    pub stage: String,
    pub status: StageRunStatus,
    pub digest: Option<String>,
    pub elapsed_ms: Option<u64>,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
    struct Witness {
        code: u32,
        detail: String,
    }

    #[test]
    fn check_outcome_predicates_partition_all_variants() {
        let cases: Vec<(CheckOutcome<String>, [bool; 6])> = vec![
            (
                CheckOutcome::CheckedPass,
                [true, false, false, false, false, false],
            ),
            (
                CheckOutcome::CheckedFail("bad".to_string()),
                [false, true, false, false, true, false],
            ),
            (
                CheckOutcome::Skipped {
                    reason: "not applicable".to_string(),
                },
                [false, false, true, false, false, true],
            ),
            (
                CheckOutcome::BudgetExhausted {
                    limit: "60s".to_string(),
                },
                [false, false, false, true, false, true],
            ),
        ];

        for (outcome, expected) in cases {
            let actual = [
                outcome.is_pass(),
                outcome.is_fail(),
                outcome.is_skipped(),
                outcome.is_budget_exhausted(),
                outcome.has_failure(),
                outcome.is_inconclusive(),
            ];
            assert_eq!(actual, expected, "unexpected predicates for {outcome:?}");
        }
    }

    #[test]
    fn check_outcome_serde_roundtrip_all_variants() {
        let default_cases: Vec<CheckOutcome> = vec![
            CheckOutcome::CheckedPass,
            CheckOutcome::CheckedFail("mismatch".to_string()),
            CheckOutcome::Skipped {
                reason: "no secrecy lemma".to_string(),
            },
            CheckOutcome::BudgetExhausted {
                limit: "timeout 60s".to_string(),
            },
        ];

        for outcome in default_cases {
            let json = serde_json::to_string(&outcome).expect("serialize CheckOutcome");
            let decoded: CheckOutcome =
                serde_json::from_str(&json).expect("deserialize CheckOutcome");
            assert_eq!(decoded, outcome);
        }

        let custom: CheckOutcome<Witness> = CheckOutcome::CheckedFail(Witness {
            code: 7,
            detail: "counterexample".to_string(),
        });
        let json = serde_json::to_string(&custom).expect("serialize custom CheckOutcome");
        let decoded: CheckOutcome<Witness> =
            serde_json::from_str(&json).expect("deserialize custom CheckOutcome");
        assert_eq!(decoded, custom);
        assert!(decoded.is_fail());
        assert!(decoded.has_failure());
        assert!(!decoded.is_pass());
        assert!(!decoded.is_inconclusive());
    }

    #[test]
    fn stage_run_status_and_audit_serde_roundtrip_all_variants() {
        let statuses = vec![
            StageRunStatus::Ran,
            StageRunStatus::Skipped {
                reason: "disabled".to_string(),
            },
            StageRunStatus::Cached,
            StageRunStatus::TimedOut,
            StageRunStatus::BudgetExhausted {
                limit: "max_steps=1000".to_string(),
            },
        ];

        for (idx, status) in statuses.into_iter().enumerate() {
            let status_json = serde_json::to_string(&status).expect("serialize StageRunStatus");
            let status_decoded: StageRunStatus =
                serde_json::from_str(&status_json).expect("deserialize StageRunStatus");
            assert_eq!(status_decoded, status);

            let audit = StageAudit {
                stage: format!("stage_{idx}"),
                status,
                digest: (idx % 2 == 0).then(|| "blake3:abcd".to_string()),
                elapsed_ms: (idx % 2 == 0).then_some(idx as u64 * 12),
            };
            let audit_json = serde_json::to_string(&audit).expect("serialize StageAudit");
            let audit_decoded: StageAudit =
                serde_json::from_str(&audit_json).expect("deserialize StageAudit");
            assert_eq!(audit_decoded, audit);
        }
    }
}

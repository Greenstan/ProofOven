use serde::{Deserialize, Serialize};

/// Typed status classifying an assumption or statistical bound component estimate.
///
/// Replaces ad-hoc string-prefix inspection of `label` / `estimator` display fields
/// (`"Broken("`, `"Inapplicable("`, `"Unestablished("`, etc.) with a single exhaustive
/// verdict-folding source of truth.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub enum EstimateStatus {
    #[default]
    Ok,
    Broken { reason: String },
    Inapplicable { reason: String },
    UnrecognizedGroup,
    Unestablished { reason: String },
    Unverified { reason: String },
    UnknownAssumption,
    UnknownTerm,
    AsymptoticNegligible,
    InvalidOverride,
}

impl EstimateStatus {
    pub fn broken(reason: impl Into<String>) -> Self {
        Self::Broken {
            reason: reason.into(),
        }
    }

    pub fn inapplicable(reason: impl Into<String>) -> Self {
        Self::Inapplicable {
            reason: reason.into(),
        }
    }

    pub fn unestablished(reason: impl Into<String>) -> Self {
        Self::Unestablished {
            reason: reason.into(),
        }
    }

    pub fn unverified(reason: impl Into<String>) -> Self {
        Self::Unverified {
            reason: reason.into(),
        }
    }

    /// True only when estimation succeeded without any hard/unmodeled/invalid status.
    pub fn is_ok(&self) -> bool {
        match self {
            Self::Ok => true,
            Self::Broken { .. }
            | Self::Inapplicable { .. }
            | Self::UnrecognizedGroup
            | Self::Unestablished { .. }
            | Self::Unverified { .. }
            | Self::UnknownAssumption
            | Self::UnknownTerm
            | Self::AsymptoticNegligible
            | Self::InvalidOverride => false,
        }
    }

    /// True when the assumption or parameter instantiation is cryptanalytically broken
    /// or structurally invalid (e.g. DDH in `Z_p^*`, symmetric pairing, bad RSA `e`, RC4).
    pub fn is_broken(&self) -> bool {
        match self {
            Self::Broken { .. } => true,
            Self::Ok
            | Self::Inapplicable { .. }
            | Self::UnrecognizedGroup
            | Self::Unestablished { .. }
            | Self::Unverified { .. }
            | Self::UnknownAssumption
            | Self::UnknownTerm
            | Self::AsymptoticNegligible
            | Self::InvalidOverride => false,
        }
    }

    /// True for unmodeled bound terms (`UnknownTerm(unmodeled)`).
    ///
    /// Note: `UnknownAssumption` is intentionally excluded here so callers that report
    /// unmodeled bound terms (`E_PROVER_UNCHECKED_TACTIC` / `only_unmodeled_below_target`)
    /// preserve exact distinction from unknown assumption names.
    pub fn is_unmodeled(&self) -> bool {
        match self {
            Self::UnknownTerm => true,
            Self::Ok
            | Self::Broken { .. }
            | Self::Inapplicable { .. }
            | Self::UnrecognizedGroup
            | Self::Unestablished { .. }
            | Self::Unverified { .. }
            | Self::UnknownAssumption
            | Self::AsymptoticNegligible
            | Self::InvalidOverride => false,
        }
    }

    /// True when a component represents a hard estimator issue that prevents `meets_target`.
    ///
    /// Matches the exact semantics of the former `estimator.rs::component_is_hard_issue`:
    /// every non-`Ok` variant is a hard issue.
    pub fn is_hard_issue(&self) -> bool {
        match self {
            Self::Ok => false,
            Self::Broken { .. }
            | Self::Inapplicable { .. }
            | Self::UnrecognizedGroup
            | Self::Unestablished { .. }
            | Self::Unverified { .. }
            | Self::UnknownAssumption
            | Self::UnknownTerm
            | Self::AsymptoticNegligible
            | Self::InvalidOverride => true,
        }
    }

    /// True when a component must prevent `prover.rs::all_unestablished` from suppressing
    /// a below-target complexity diagnostic.
    ///
    /// Preserves the exact semantics of the former `prover.rs::has_hard_unestablished_component`:
    /// - `AsymptoticNegligible`, `Broken`, `Inapplicable`, `UnrecognizedGroup` => `true`
    /// - `Unestablished { reason }` => `true` only for `"missing-param"`
    ///   (`"missing-zp-modulus"` and `"ambiguous-group-bits"` remain `false`, unlike `is_hard_issue`)
    /// - `Unverified { reason }` => `true` only for `"invalid-lattice-params"`
    ///   (`"conflicting-lattice-params"` remains `false`, unlike `is_hard_issue`)
    /// - `UnknownTerm`, `UnknownAssumption`, `InvalidOverride`, `Ok` => `false`
    ///   (`UnknownTerm` is handled separately by `unmodeled_components` / `only_unmodeled_below_target`.)
    pub fn is_hard_unestablished(&self) -> bool {
        match self {
            Self::AsymptoticNegligible
            | Self::Broken { .. }
            | Self::Inapplicable { .. }
            | Self::UnrecognizedGroup => true,
            Self::Unestablished { reason } => reason == "missing-param",
            Self::Unverified { reason } => reason == "invalid-lattice-params",
            Self::Ok | Self::UnknownAssumption | Self::UnknownTerm | Self::InvalidOverride => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::EstimateStatus;

    fn all_variants() -> Vec<EstimateStatus> {
        vec![
            EstimateStatus::Ok,
            EstimateStatus::broken("DDH-in-Zp*"),
            EstimateStatus::broken("StreamCipher"),
            EstimateStatus::inapplicable("non-pairing-curve"),
            EstimateStatus::UnrecognizedGroup,
            EstimateStatus::unestablished("missing-param"),
            EstimateStatus::unestablished("missing-zp-modulus"),
            EstimateStatus::unestablished("ambiguous-group-bits"),
            EstimateStatus::unverified("invalid-lattice-params"),
            EstimateStatus::unverified("conflicting-lattice-params"),
            EstimateStatus::UnknownAssumption,
            EstimateStatus::UnknownTerm,
            EstimateStatus::AsymptoticNegligible,
            EstimateStatus::InvalidOverride,
        ]
    }

    #[test]
    fn default_is_ok() {
        assert_eq!(EstimateStatus::default(), EstimateStatus::Ok);
        assert!(EstimateStatus::default().is_ok());
    }

    #[test]
    fn predicate_matrix_exhaustive() {
        for status in all_variants() {
            match &status {
                EstimateStatus::Ok => {
                    assert!(status.is_ok());
                    assert!(!status.is_broken());
                    assert!(!status.is_unmodeled());
                    assert!(!status.is_hard_issue());
                    assert!(!status.is_hard_unestablished());
                }
                EstimateStatus::Broken { .. } => {
                    assert!(!status.is_ok());
                    assert!(status.is_broken());
                    assert!(!status.is_unmodeled());
                    assert!(status.is_hard_issue());
                    assert!(status.is_hard_unestablished());
                }
                EstimateStatus::Inapplicable { .. }
                | EstimateStatus::UnrecognizedGroup
                | EstimateStatus::AsymptoticNegligible => {
                    assert!(!status.is_ok());
                    assert!(!status.is_broken());
                    assert!(!status.is_unmodeled());
                    assert!(status.is_hard_issue());
                    assert!(status.is_hard_unestablished());
                }
                EstimateStatus::Unestablished { reason } => {
                    assert!(!status.is_ok());
                    assert!(!status.is_broken());
                    assert!(!status.is_unmodeled());
                    assert!(status.is_hard_issue());
                    assert_eq!(status.is_hard_unestablished(), reason == "missing-param");
                }
                EstimateStatus::Unverified { reason } => {
                    assert!(!status.is_ok());
                    assert!(!status.is_broken());
                    assert!(!status.is_unmodeled());
                    assert!(status.is_hard_issue());
                    assert_eq!(
                        status.is_hard_unestablished(),
                        reason == "invalid-lattice-params"
                    );
                }
                EstimateStatus::UnknownTerm => {
                    assert!(!status.is_ok());
                    assert!(!status.is_broken());
                    assert!(status.is_unmodeled());
                    assert!(status.is_hard_issue());
                    assert!(!status.is_hard_unestablished());
                }
                EstimateStatus::UnknownAssumption | EstimateStatus::InvalidOverride => {
                    assert!(!status.is_ok());
                    assert!(!status.is_broken());
                    assert!(!status.is_unmodeled());
                    assert!(status.is_hard_issue());
                    assert!(!status.is_hard_unestablished());
                }
            }
        }
    }

    #[test]
    fn serde_roundtrip_all_variants() {
        for status in all_variants() {
            let json = serde_json::to_string(&status).expect("serialize EstimateStatus");
            let back: EstimateStatus =
                serde_json::from_str(&json).expect("deserialize EstimateStatus");
            assert_eq!(back, status, "roundtrip mismatch for {json}");
        }
    }
}

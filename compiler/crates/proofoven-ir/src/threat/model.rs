use super::suggest::did_you_mean;
use serde::{Deserialize, Serialize};
use std::fmt;

/// Corruption, attack, or adversarial capability mode in a structured `threat` clause.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum ThreatMode {
    SemiHonest,
    Malicious,
    Covert,
    Byzantine,
    Mobile,
    Concurrent,
    Sequential,
    DepthBoundedParallel,
    QueryBounded,
    DeviceIndependent,
    ChosenPlaintext,
    ChosenCiphertext,
    ChosenMessage,
    Quantum,
    Classical,
    Algebraic,
    Soundness,
}

impl ThreatMode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::SemiHonest => "semi-honest",
            Self::Malicious => "malicious",
            Self::Covert => "covert",
            Self::Byzantine => "byzantine",
            Self::Mobile => "mobile",
            Self::Concurrent => "concurrent",
            Self::Sequential => "sequential",
            Self::DepthBoundedParallel => "depth_bounded_parallel",
            Self::QueryBounded => "query-bounded",
            Self::DeviceIndependent => "device-independent",
            Self::ChosenPlaintext => "chosen-plaintext",
            Self::ChosenCiphertext => "chosen-ciphertext",
            Self::ChosenMessage => "chosen-message",
            Self::Quantum => "quantum",
            Self::Classical => "classical",
            Self::Algebraic => "algebraic",
            Self::Soundness => "soundness",
        }
    }
}

impl fmt::Display for ThreatMode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Corruption adaptivity schedule.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum ThreatAdaptivity {
    Static,
    Adaptive,
    Mobile,
}

impl ThreatAdaptivity {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Static => "static",
            Self::Adaptive => "adaptive",
            Self::Mobile => "mobile",
        }
    }
}

impl fmt::Display for ThreatAdaptivity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Computational complexity class of the adversary.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum AdversaryClass {
    Ppt,
    Qpt,
    Unbounded,
}

impl AdversaryClass {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Ppt => "PPT",
            Self::Qpt => "QPT",
            Self::Unbounded => "unbounded",
        }
    }
}

impl fmt::Display for AdversaryClass {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Corruption or resource threshold parsed from a parenthesized threat clause.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum ThreatThreshold {
    Concrete { corrupt: usize, total: usize },
    Symbolic { corrupt: String, total: String },
    Inequality { lhs: String, op: String, rhs: String },
}

/// Idealized oracle or algebraic/generic group model introduced by `in <Model>(<arg>)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum IdealizedModel {
    Rom,
    Qrom,
    Agm,
    Ggm,
}

impl IdealizedModel {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Rom => "ROM",
            Self::Qrom => "QROM",
            Self::Agm => "AGM",
            Self::Ggm => "GGM",
        }
    }
}

impl fmt::Display for IdealizedModel {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Canonical structured representation of a validated `threat` clause.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParsedThreat {
    pub corruption_modes: Vec<ThreatMode>,
    pub adaptivity: Option<ThreatAdaptivity>,
    pub adversary_class: Option<AdversaryClass>,
    pub threshold: Option<ThreatThreshold>,
    pub mobile_threshold: Option<usize>,
    pub models: Vec<(IdealizedModel, String)>,
    pub label: Option<String>,
    pub raw: String,
}

/// Structured error produced when a `threat` clause fails grammar or consistency validation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ThreatParseError {
    pub message: String,
    pub bad_token: Option<String>,
    pub suggestion: Option<String>,
}

impl ThreatParseError {
    pub(super) fn new(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
            bad_token: None,
            suggestion: None,
        }
    }

    pub(super) fn unknown_token(token: &str, candidates: &[&str], context: &str) -> Self {
        let suggestion = did_you_mean(token, candidates);
        let message = match &suggestion {
            Some(sug) => format!("unrecognized threat {context} '{token}' (did you mean '{sug}'?)"),
            None => format!("unrecognized threat {context} '{token}'"),
        };
        Self {
            message,
            bad_token: Some(token.to_string()),
            suggestion,
        }
    }
}

impl fmt::Display for ThreatParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for ThreatParseError {}

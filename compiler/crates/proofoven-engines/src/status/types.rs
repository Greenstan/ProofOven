use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// Class of obligation emitted to an external verifier.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ObligationKind {
    SecurityAllTraces,
    SanityExistsTrace,
    Equivalence,
    ReachabilityQuery,
    SmtVc,
    SmtContextCheck,
    LeanDecl,
    CryptoVerifQuery,
}

/// High-level category of a parsed counterexample witness.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum WitnessKind {
    Secrecy {
        term: String,
    },
    Agreement {
        property: String,
        role: String,
        term: Option<String>,
    },
    KeystreamReuse {
        key: String,
        nonce: String,
    },
    EquivalenceDivergence,
    SmtSat {
        model: String,
    },
    Generic,
}

/// Structured attack witness extracted from a reference engine's falsification output.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParsedAttackWitness {
    pub engine: String,
    pub property: String,
    pub kind: WitnessKind,
    pub attacker_term: Option<String>,
    pub trace_lines: Vec<String>,
    pub raw_excerpt: String,
}

/// Parsed status for one individual obligation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum ObligationStatus {
    Proved {
        detail: String,
    },
    CandidateBurnt {
        detail: String,
        witness: Option<ParsedAttackWitness>,
    },
    SanityPass {
        detail: String,
    },
    SanityFail {
        detail: String,
    },
    UnknownNoProof {
        detail: String,
    },
    UnknownInconclusive {
        reason: String,
    },
    Admitted {
        items: Vec<String>,
    },
    ModelIllformed {
        reason: String,
    },
}

/// Aggregate verdict returned by a single external engine parser.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "verdict", content = "data", rename_all = "snake_case")]
pub enum OverallEngineStatus {
    Proved,
    CandidateBurnt(Vec<ParsedAttackWitness>),
    UnknownNoProof(String),
    UnknownInconclusive(String),
    Admitted(Vec<String>),
    ModelIllformed(String),
    Unsupported(String),
}

/// Full fail-closed parsed report for one external tool invocation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParsedEngineReport {
    pub engine: String,
    pub version: Option<String>,
    pub exit_code: Option<i32>,
    pub timed_out: bool,
    pub obligations: BTreeMap<String, ObligationStatus>,
    pub missing_obligations: Vec<String>,
    pub duplicate_obligations: Vec<String>,
    pub warnings: Vec<String>,
    pub errors: Vec<String>,
    pub advisories: Vec<String>,
    pub unrecognized_lines: Vec<String>,
    pub overall: OverallEngineStatus,
}

impl ParsedEngineReport {
    pub(super) fn base(engine: &str, exit_code: Option<i32>, timed_out: bool) -> Self {
        Self {
            engine: engine.to_string(),
            version: None,
            exit_code,
            timed_out,
            obligations: BTreeMap::new(),
            missing_obligations: Vec::new(),
            duplicate_obligations: Vec::new(),
            warnings: Vec::new(),
            errors: Vec::new(),
            advisories: Vec::new(),
            unrecognized_lines: Vec::new(),
            overall: OverallEngineStatus::UnknownInconclusive("not parsed".to_string()),
        }
    }
}

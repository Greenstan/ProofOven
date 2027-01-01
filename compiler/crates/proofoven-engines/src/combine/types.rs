use crate::ir_model::SymbolicFragment;
use crate::proverif::ProVerifRunOptions;
use crate::replay::ReplayVerification;
use crate::status::ParsedEngineReport;
use crate::tamarin::TamarinRunOptions;
use serde::{Deserialize, Serialize};
use std::path::PathBuf;
use std::time::Duration;

/// Caller-selected engine routing strategy.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum EngineSelection {
    /// Run both Tamarin and ProVerif on shared fragments; Tamarin only on XOR/pairing.
    Auto,
    Tamarin,
    ProVerif,
    Both,
    /// Opt-in experimental native engine (never triggered by silent fallback!).
    Native,
}

/// Top-level combined verdict kind (`plan/engines.md` §2).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "SCREAMING-KEBAB-CASE")]
pub enum EngineVerdictKind {
    Proved,
    Burnt,
    Unknown,
    ModelIllformed,
    EngineUnavailable,
    EngineDisagreement,
    ReplayFailed,
}

/// Options controlling `verify_symbolic_protocol`.
#[derive(Debug, Clone)]
pub struct VerifyOptions {
    pub selection: EngineSelection,
    pub timeout: Duration,
    pub bundle_dir: Option<PathBuf>,
    pub tamarin_opts: TamarinRunOptions,
    pub proverif_opts: ProVerifRunOptions,
}

impl Default for VerifyOptions {
    fn default() -> Self {
        Self {
            selection: EngineSelection::Auto,
            timeout: Duration::from_secs(60),
            bundle_dir: None,
            tamarin_opts: TamarinRunOptions::default(),
            proverif_opts: ProVerifRunOptions::default(),
        }
    }
}

/// Combined multi-engine verification outcome with full provenance.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CombinedVerificationResult {
    pub protocol_name: String,
    pub verdict: EngineVerdictKind,
    pub fragment: SymbolicFragment,
    pub model_digest: String,
    pub tamarin_report: Option<ParsedEngineReport>,
    pub proverif_report: Option<ParsedEngineReport>,
    pub replay_verifications: Vec<ReplayVerification>,
    pub notes: Vec<String>,
    pub bug_bundle_dir: Option<PathBuf>,
    pub experimental_badge: bool,
}

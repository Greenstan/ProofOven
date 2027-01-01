use crate::status::ObligationKind;
use serde::{Deserialize, Serialize};
use std::path::PathBuf;
use std::time::Duration;

/// Generated Tamarin `.spthy` model bundled with its expected obligation manifest.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TranslatedTamarin {
    pub theory_name: String,
    pub source: String,
    pub expected_obligations: Vec<(String, ObligationKind)>,
    pub model_digest: String,
    pub is_diff: bool,
}

/// Execution options for invoking `tamarin-prover`.
#[derive(Debug, Clone)]
pub struct TamarinRunOptions {
    pub binary_override: Option<PathBuf>,
    pub heuristic: Option<char>,
    pub diff_mode: bool,
    pub timeout: Duration,
    pub derivcheck_timeout_secs: u64,
    pub search_dirs: Option<Vec<PathBuf>>,
}

impl Default for TamarinRunOptions {
    fn default() -> Self {
        Self {
            binary_override: None,
            heuristic: None,
            diff_mode: false,
            timeout: Duration::from_secs(60),
            derivcheck_timeout_secs: 60,
            search_dirs: None,
        }
    }
}

/// Errors produced before or during Tamarin execution.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TamarinExecError {
    GuardRejected(String),
    Unavailable { binary: String, install_hint: String },
    Io(String),
}

impl std::fmt::Display for TamarinExecError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::GuardRejected(msg) => write!(f, "Tamarin safety guard rejected model: {msg}"),
            Self::Unavailable {
                binary,
                install_hint,
            } => write!(f, "engine `{binary}` unavailable: {install_hint}"),
            Self::Io(msg) => write!(f, "Tamarin subprocess I/O error: {msg}"),
        }
    }
}

impl std::error::Error for TamarinExecError {}

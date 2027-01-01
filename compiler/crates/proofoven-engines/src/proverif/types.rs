use crate::status::ObligationKind;
use serde::{Deserialize, Serialize};
use std::path::PathBuf;
use std::time::Duration;

/// Generated ProVerif `.pv` model bundled with its expected obligation manifest.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TranslatedProVerif {
    pub model_name: String,
    pub source: String,
    pub expected_obligations: Vec<(String, ObligationKind)>,
    pub model_digest: String,
    pub is_equiv: bool,
    pub swap_choice: bool,
}

/// Execution options for invoking `proverif`.
#[derive(Debug, Clone)]
pub struct ProVerifRunOptions {
    pub binary_override: Option<PathBuf>,
    pub timeout: Duration,
    pub search_dirs: Option<Vec<PathBuf>>,
    pub allow_axioms: bool,
}

impl Default for ProVerifRunOptions {
    fn default() -> Self {
        Self {
            binary_override: None,
            timeout: Duration::from_secs(60),
            search_dirs: None,
            allow_axioms: false,
        }
    }
}

/// Errors produced before or during ProVerif execution.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProVerifExecError {
    GuardRejected(String),
    Unavailable { binary: String, install_hint: String },
    Io(String),
}

impl std::fmt::Display for ProVerifExecError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::GuardRejected(msg) => write!(f, "ProVerif safety guard rejected model: {msg}"),
            Self::Unavailable {
                binary,
                install_hint,
            } => write!(f, "engine `{binary}` unavailable: {install_hint}"),
            Self::Io(msg) => write!(f, "ProVerif subprocess I/O error: {msg}"),
        }
    }
}

impl std::error::Error for ProVerifExecError {}

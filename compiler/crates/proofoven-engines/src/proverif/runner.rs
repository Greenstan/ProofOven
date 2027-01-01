use super::guard::validate_proverif_model;
use super::types::{ProVerifExecError, ProVerifRunOptions};
use crate::registry::{augmented_path_env, EngineAvailability, EngineRegistry};
use crate::status::{parse_proverif_status, ObligationKind, ParsedEngineReport};
use crate::tamarin::run_command_with_timeout;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

static PV_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct PvTempDir(PathBuf);

impl PvTempDir {
    fn create() -> Result<Self, String> {
        let seq = PV_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("proofoven_proverif_{}_{}", std::process::id(), seq));
        std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
        Ok(Self(dir))
    }
}

impl Drop for PvTempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Execute `proverif` on a `.pv` model and return a fail-closed parsed report.
pub fn run_proverif(
    pv_source: &str,
    expected_obligations: &[(String, ObligationKind)],
    opts: &ProVerifRunOptions,
) -> Result<ParsedEngineReport, ProVerifExecError> {
    if !opts.allow_axioms {
        validate_proverif_model(pv_source).map_err(ProVerifExecError::GuardRejected)?;
    }

    let (bin_path, detected_version) = if let Some(ov) = &opts.binary_override {
        if !ov.exists() {
            return Err(ProVerifExecError::Unavailable {
                binary: ov.display().to_string(),
                install_hint: "Install ProVerif 2.05 via opam (`opam install proverif.2.05`) or place binary in PATH / ~/.local/bin.".to_string(),
            });
        }
        let mut ver_cmd = Command::new(ov);
        ver_cmd
            .arg("-help")
            .env("PATH", augmented_path_env())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        let (stdout_v, stderr_v, _exit_v, timed_out_v) =
            run_command_with_timeout(ver_cmd, Duration::from_secs(5)).map_err(|e| {
                ProVerifExecError::Unavailable {
                    binary: ov.display().to_string(),
                    install_hint: format!("Failed to probe ProVerif version: {e}"),
                }
            })?;
        if timed_out_v {
            return Err(ProVerifExecError::Unavailable {
                binary: format!("{} (version probe timed out)", ov.display()),
                install_hint: "Install ProVerif 2.05 via opam (`opam install proverif.2.05`) or place binary in PATH / ~/.local/bin.".to_string(),
            });
        }
        let combined_v = format!("{stdout_v}\n{stderr_v}");
        let parsed = crate::registry::parse_proverif_version(&combined_v);
        match parsed {
            Some((maj, min)) if (maj, min) >= (2, 5) => {
                let banner = combined_v
                    .lines()
                    .find(|l| crate::registry::parse_proverif_version(l).is_some())
                    .or_else(|| {
                        combined_v
                            .lines()
                            .find(|l| l.to_ascii_lowercase().contains("proverif"))
                    })
                    .map(|l| l.trim().to_string());
                (ov.clone(), banner)
            }
            Some((maj, min)) => {
                return Err(ProVerifExecError::Unavailable {
                    binary: format!("proverif ({maj}.{min:02}, need >= 2.05)"),
                    install_hint: "Install ProVerif 2.05 via opam (`opam install proverif.2.05`) or place binary in PATH / ~/.local/bin.".to_string(),
                });
            }
            None => {
                return Err(ProVerifExecError::Unavailable {
                    binary: format!("{} (missing or unparseable version banner)", ov.display()),
                    install_hint: "Install ProVerif 2.05 via opam (`opam install proverif.2.05`) or place binary in PATH / ~/.local/bin.".to_string(),
                });
            }
        }
    } else {
        let reg = EngineRegistry::new();
        let avail = match &opts.search_dirs {
            Some(dirs) => reg.probe_tool_in_dirs("proverif", dirs),
            None => reg.probe_tool("proverif"),
        };
        match avail {
            EngineAvailability::Available {
                path,
                detected_version,
            } => {
                let ver = if detected_version.is_empty() || detected_version == "unknown" {
                    None
                } else {
                    Some(detected_version)
                };
                (path, ver)
            }
            EngineAvailability::Unavailable {
                binary,
                install_hint,
            } => {
                return Err(ProVerifExecError::Unavailable {
                    binary,
                    install_hint,
                })
            }
            EngineAvailability::VersionMismatch {
                detected_version,
                required_version,
                install_hint,
                ..
            } => {
                return Err(ProVerifExecError::Unavailable {
                    binary: format!("proverif ({detected_version}, need {required_version})"),
                    install_hint,
                })
            }
            EngineAvailability::BuiltIn => unreachable!(),
        }
    };

    let tmp = PvTempDir::create().map_err(ProVerifExecError::Io)?;
    let pv_path = tmp.0.join("model.pv");
    std::fs::write(&pv_path, pv_source).map_err(|e| ProVerifExecError::Io(e.to_string()))?;

    let mut cmd = Command::new(&bin_path);
    cmd.arg(&pv_path)
        .env("PATH", augmented_path_env())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());

    let (stdout, stderr, exit_code, timed_out) = run_command_with_timeout(cmd, opts.timeout)
        .map_err(ProVerifExecError::Io)?;

    let mut report = parse_proverif_status(
        &stdout,
        &stderr,
        exit_code,
        timed_out,
        expected_obligations,
        opts.allow_axioms,
    );
    report.version = detected_version;
    Ok(report)
}

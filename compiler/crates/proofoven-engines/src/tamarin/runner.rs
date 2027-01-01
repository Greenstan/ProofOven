use super::guard::validate_tamarin_model;
use super::process::run_command_with_timeout;
use super::types::{TamarinExecError, TamarinRunOptions};
use crate::registry::{
    augmented_path_env, parse_tamarin_semver, parse_tamarin_version, EngineAvailability,
    EngineRegistry,
};
use crate::status::{parse_tamarin_status_for_file, ObligationKind, ParsedEngineReport};
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// RAII temp directory helper that cleans up on drop.
struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn create(prefix: &str) -> Result<Self, String> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let dir = std::env::temp_dir().join(format!("proofoven_{prefix}_{pid}_{seq}"));
        std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
        Ok(Self(dir))
    }
    fn path(&self) -> &std::path::Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Execute `tamarin-prover` on a `.spthy` model and return a fail-closed parsed report.
pub fn run_tamarin(
    spthy_source: &str,
    expected_obligations: &[(String, ObligationKind)],
    opts: &TamarinRunOptions,
) -> Result<ParsedEngineReport, TamarinExecError> {
    // Tamarin #917 & axiom static guard BEFORE spawning subprocess!
    validate_tamarin_model(spthy_source).map_err(TamarinExecError::GuardRejected)?;

    // Ensure derivcheck timeout is never 0 (guard T3).
    let deriv_timeout = opts.derivcheck_timeout_secs.max(1);

    const INSTALL_HINT: &str =
        "Install tamarin-prover 1.12.0 and Maude <= 3.5.1 into PATH or ~/.local/bin.";
    let (bin_path, detected_version) = if let Some(ov) = &opts.binary_override {
        if !ov.exists() {
            return Err(TamarinExecError::Unavailable {
                binary: ov.display().to_string(),
                install_hint: INSTALL_HINT.to_string(),
            });
        }
        let mut ver_cmd = Command::new(ov);
        ver_cmd
            .arg("--version")
            .env("PATH", augmented_path_env())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        let (out, err, _ver_code, ver_timed_out) =
            run_command_with_timeout(ver_cmd, Duration::from_secs(5)).map_err(|e| {
                TamarinExecError::Unavailable {
                    binary: format!("{} (version probe failed: {e})", ov.display()),
                    install_hint: INSTALL_HINT.to_string(),
                }
            })?;
        if ver_timed_out {
            return Err(TamarinExecError::Unavailable {
                binary: format!("{} (version probe timed out)", ov.display()),
                install_hint: INSTALL_HINT.to_string(),
            });
        }
        let Some(v) = parse_tamarin_version(&format!("{out}\n{err}")) else {
            return Err(TamarinExecError::Unavailable {
                binary: format!("{} (missing or unrecognized version banner)", ov.display()),
                install_hint: INSTALL_HINT.to_string(),
            });
        };
        match parse_tamarin_semver(&v) {
            Some(sv) if sv >= (1, 12, 0) => (ov.clone(), Some(v)),
            Some(_) => {
                return Err(TamarinExecError::Unavailable {
                    binary: format!("tamarin-prover ({v}, need >= 1.12.0)"),
                    install_hint: INSTALL_HINT.to_string(),
                });
            }
            None => {
                return Err(TamarinExecError::Unavailable {
                    binary: format!("tamarin-prover ({v}, unparseable version; need >= 1.12.0)"),
                    install_hint: INSTALL_HINT.to_string(),
                });
            }
        }
    } else {
        let reg = EngineRegistry::new();
        let avail = match &opts.search_dirs {
            Some(dirs) => reg.probe_tool_in_dirs("tamarin", dirs),
            None => reg.probe_tool("tamarin"),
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
                return Err(TamarinExecError::Unavailable {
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
                return Err(TamarinExecError::Unavailable {
                    binary: format!("tamarin-prover ({detected_version}, need {required_version})"),
                    install_hint,
                })
            }
            EngineAvailability::BuiltIn => unreachable!(),
        }
    };

    let tmp = TempDirGuard::create("tamarin").map_err(TamarinExecError::Io)?;
    let spthy_path = tmp.path().join("model.spthy");
    std::fs::write(&spthy_path, spthy_source).map_err(|e| TamarinExecError::Io(e.to_string()))?;

    let mut cmd = Command::new(&bin_path);
    cmd.arg("--prove")
        .arg("--quit-on-warning")
        .arg(format!("--derivcheck-timeout={deriv_timeout}"));
    if let Some(h) = opts.heuristic {
        cmd.arg(format!("--heuristic={h}"));
    }
    if opts.diff_mode {
        cmd.arg("--diff");
    }
    cmd.arg(&spthy_path)
        .env("PATH", augmented_path_env())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());

    let (stdout, stderr, exit_code, timed_out) = run_command_with_timeout(cmd, opts.timeout)
        .map_err(TamarinExecError::Io)?;

    let mut report = parse_tamarin_status_for_file(
        &stdout,
        &stderr,
        exit_code,
        timed_out,
        expected_obligations,
        spthy_path.to_str(),
    );
    if report
        .version
        .as_deref()
        .is_none_or(|v| v.is_empty() || v == "unknown")
    {
        report.version = detected_version;
    }
    Ok(report)
}

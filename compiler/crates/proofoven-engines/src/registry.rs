//! Unified Engine Registry (`plan/engines.md` §1).
//!
//! Describes every verification, estimation, and solver backend available to
//! ProofOven along with its trust level, supported fragment, license/invocation
//! mode, and live binary probe logic. GPL tools (`tamarin-prover`, `maude`,
//! `proverif`) are invoked strictly as external subprocesses.

use proofoven_ir::{ToolchainAudit, ToolchainPinStatus, ToolchainRecord};
use serde::{Deserialize, Serialize};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

/// Trust tier assigned to each engine (`plan/engines.md` §1).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum TrustLevel {
    Kernel,
    Reference,
    Experimental,
    Shadow,
}

impl TrustLevel {
    pub const fn label(self) -> &'static str {
        match self {
            Self::Kernel => "KERNEL",
            Self::Reference => "REFERENCE",
            Self::Experimental => "EXPERIMENTAL",
            Self::Shadow => "SHADOW",
        }
    }
}

/// Mathematical/verification model class for an engine.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum EngineModel {
    Computational,
    SymbolicDolevYao,
    SymbolicDiff,
    BitSecurity,
    VcConstraint,
    ZkCircuit,
    BrowserSubset,
}

/// How ProofOven interacts with the engine (license-boundary hygiene).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum InvocationMode {
    Subprocess,
    Export,
    DataTables,
    InProcess,
    Wasm,
}

/// Static metadata entry describing one ProofOven engine backend.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EngineDescriptor {
    pub id: &'static str,
    pub version_pin: &'static str,
    pub model: EngineModel,
    pub fragment: &'static str,
    pub trust_level: TrustLevel,
    pub license: &'static str,
    pub invocation_mode: InvocationMode,
    pub role: &'static str,
    pub binary_name: Option<&'static str>,
    pub install_hint: &'static str,
}

/// Result of probing whether an engine is currently available on the host.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum EngineAvailability {
    Available {
        path: PathBuf,
        detected_version: String,
    },
    Unavailable {
        binary: String,
        install_hint: String,
    },
    VersionMismatch {
        path: PathBuf,
        detected_version: String,
        required_version: String,
        install_hint: String,
    },
    BuiltIn,
}

impl EngineAvailability {
    pub fn is_available(&self) -> bool {
        matches!(self, Self::Available { .. } | Self::BuiltIn)
    }

    pub fn path(&self) -> Option<&Path> {
        match self {
            Self::Available { path, .. } | Self::VersionMismatch { path, .. } => Some(path),
            _ => None,
        }
    }

    pub fn detected_version(&self) -> Option<&str> {
        match self {
            Self::Available {
                detected_version, ..
            }
            | Self::VersionMismatch {
                detected_version, ..
            } => Some(detected_version),
            _ => None,
        }
    }
}

/// Central registry containing all 11 engines specified in `plan/engines.md` §1.
#[derive(Debug, Clone)]
pub struct EngineRegistry {
    entries: Vec<EngineDescriptor>,
}

impl Default for EngineRegistry {
    fn default() -> Self {
        Self::new()
    }
}

impl EngineRegistry {
    pub fn new() -> Self {
        Self {
            entries: vec![
                EngineDescriptor {
                    id: "kernel-v3-lean",
                    version_pin: "Lean v4.16.0",
                    model: EngineModel::Computational,
                    fragment: "V3 Semantic Core (IND_CPA, EUF_CMA, Sim, HybridPKE, Correct, bound algebra, guarded rewrites, LRAT)",
                    trust_level: TrustLevel::Kernel,
                    license: "Apache-2.0",
                    invocation_mode: InvocationMode::Subprocess,
                    role: "Default for computational proofs",
                    binary_name: Some("lean"),
                    install_hint: "Install Lean v4.16.0 via elan (`elan toolchain install leanprover/lean4:v4.16.0`).",
                },
                EngineDescriptor {
                    id: "tamarin",
                    version_pin: "1.12.0 (Maude <= 3.5.1)",
                    model: EngineModel::SymbolicDolevYao,
                    fragment: "Unbounded sessions, mutable linear state, loops, DH, AC XOR, pairings, --diff equivalence",
                    trust_level: TrustLevel::Reference,
                    license: "GPL-3.0",
                    invocation_mode: InvocationMode::Subprocess,
                    role: "Primary default for symbolic protocols",
                    binary_name: Some("tamarin-prover"),
                    install_hint: "Install tamarin-prover 1.12.0 and Maude <= 3.5.1 into PATH or ~/.local/bin.",
                },
                EngineDescriptor {
                    id: "proverif",
                    version_pin: "2.05",
                    model: EngineModel::SymbolicDolevYao,
                    fragment: "Unbounded sessions, subterm-convergent equational theories, tables/cells, choice equivalence",
                    trust_level: TrustLevel::Reference,
                    license: "GPL-2.0+",
                    invocation_mode: InvocationMode::Subprocess,
                    role: "Secondary default on shared symbolic fragment (O4/O12 cross-check)",
                    binary_name: Some("proverif"),
                    install_hint: "Install ProVerif 2.05 via opam (`opam install proverif.2.05`) or place binary in PATH / ~/.local/bin.",
                },
                EngineDescriptor {
                    id: "cryptoverif",
                    version_pin: ">= 2.10",
                    model: EngineModel::Computational,
                    fragment: "Automatic game-hopping fragment (EtM, Signed DH, PFDH, KEM-DEM, bounded indexed sessions)",
                    trust_level: TrustLevel::Reference,
                    license: "CeCILL-B",
                    invocation_mode: InvocationMode::Subprocess,
                    role: "Optional cross-check (--crosscheck cryptoverif)",
                    binary_name: Some("cryptoverif"),
                    install_hint: "Install CryptoVerif >= 2.10 via opam or place binary in PATH / ~/.local/bin.",
                },
                EngineDescriptor {
                    id: "easycrypt",
                    version_pin: "r2026.05+",
                    model: EngineModel::Computational,
                    fragment: "Exported .ec pRHL modules",
                    trust_level: TrustLevel::Reference,
                    license: "MIT (Why3 LGPL-2.1)",
                    invocation_mode: InvocationMode::Export,
                    role: "Optional interactive export only (never push-button default)",
                    binary_name: Some("easycrypt"),
                    install_hint: "Install EasyCrypt r2026.05+ via opam if interactive pRHL checking is desired.",
                },
                EngineDescriptor {
                    id: "estimator-tables",
                    version_pin: "Pinned lattice-estimator SHA + NIST SP 800-57 / FIPS 203-205",
                    model: EngineModel::BitSecurity,
                    fragment: "LWE/MLWE, SIS/MSIS, NTRU, RSA/GNFS, DLP/EC, ISD, MQ, symmetric/Grover",
                    trust_level: TrustLevel::Reference,
                    license: "Clean-room data + provenance",
                    invocation_mode: InvocationMode::DataTables,
                    role: "Default for oven estimate (optional live cross-check)",
                    binary_name: None,
                    install_hint: "Built-in clean-room estimator tables.",
                },
                EngineDescriptor {
                    id: "z3-smt2",
                    version_pin: "5.5.0",
                    model: EngineModel::VcConstraint,
                    fragment: "QF_BV, QF_LRA, QF_UFLIA (context-consistency check + replay on sat)",
                    trust_level: TrustLevel::Reference,
                    license: "MIT",
                    invocation_mode: InvocationMode::Subprocess,
                    role: "Default external SMT backend",
                    binary_name: Some("z3"),
                    install_hint: "Install z3 5.5.0 into PATH or ~/.local/bin.",
                },
                EngineDescriptor {
                    id: "native-symbolic-msr",
                    version_pin: "proofoven-cryptanalysis",
                    model: EngineModel::SymbolicDolevYao,
                    fragment: "Bounded Horn + Stateful MSR (fail-closed on budget hit)",
                    trust_level: TrustLevel::Experimental,
                    license: "MIT",
                    invocation_mode: InvocationMode::InProcess,
                    role: "Opt-in (--engine native) & CI --shadow telemetry only",
                    binary_name: None,
                    install_hint: "Built-in experimental native engine.",
                },
                EngineDescriptor {
                    id: "native-trace-equiv",
                    version_pin: "proofoven-cryptanalysis",
                    model: EngineModel::SymbolicDiff,
                    fragment: "Bounded biprocess equivalence (control-flow & opacity fail-closed)",
                    trust_level: TrustLevel::Shadow,
                    license: "MIT",
                    invocation_mode: InvocationMode::InProcess,
                    role: "Opt-in (--engine native) & CI --shadow telemetry only",
                    binary_name: None,
                    install_hint: "Built-in experimental shadow equivalence engine.",
                },
                EngineDescriptor {
                    id: "native-ac4-ff",
                    version_pin: "proofoven-solver",
                    model: EngineModel::ZkCircuit,
                    fragment: "Linear-first + Grobner uniqueness over prime F_p (BN254/BLS12-381 BigInt)",
                    trust_level: TrustLevel::Experimental,
                    license: "MIT",
                    invocation_mode: InvocationMode::InProcess,
                    role: "Default for ZK counterexample replay; uniqueness labelled EXPERIMENTAL",
                    binary_name: None,
                    install_hint: "Built-in experimental ZK solver engine.",
                },
                EngineDescriptor {
                    id: "wasm-playground",
                    version_pin: "proofoven-wasm",
                    model: EngineModel::BrowserSubset,
                    fragment: "Shared CLI verdict pipeline without Tamarin/ProVerif/Lean",
                    trust_level: TrustLevel::Experimental,
                    license: "MIT",
                    invocation_mode: InvocationMode::Wasm,
                    role: "Browser playground (every output badged EXPERIMENTAL)",
                    binary_name: None,
                    install_hint: "Built-in WASM target.",
                },
            ],
        }
    }

    pub fn all(&self) -> &[EngineDescriptor] {
        &self.entries
    }

    pub fn get(&self, id: &str) -> Option<&EngineDescriptor> {
        self.entries.iter().find(|e| e.id == id)
    }

    /// Standard search directories checked in addition to `$PATH` (derived dynamically
    /// from `$HOME` with zero hardcoded absolute home paths).
    pub fn default_search_dirs() -> Vec<PathBuf> {
        let mut dirs = Vec::new();
        if let Some(path_os) = std::env::var_os("PATH") {
            dirs.extend(std::env::split_paths(&path_os));
        }
        if let Some(home) = std::env::var_os("HOME") {
            let home_path = PathBuf::from(home);
            for rel in [
                ".local/bin",
                ".opam/proverif-205/bin",
                ".elan/bin",
                ".cargo/bin",
            ] {
                let candidate = home_path.join(rel);
                if !dirs.contains(&candidate) {
                    dirs.push(candidate);
                }
            }
        }
        dirs
    }

    /// Probe whether an engine is available on the host system using `$PATH` and
    /// standard user toolchain locations (`~/.local/bin`, `~/.opam/proverif-205/bin`,
    /// `~/.elan/bin`, `~/.cargo/bin`).
    pub fn probe_tool(&self, id: &str) -> EngineAvailability {
        let dirs = Self::default_search_dirs();
        self.probe_tool_in_dirs(id, &dirs)
    }

    /// Probe an engine restricted strictly to `search_dirs` (useful for deterministic
    /// unavailability tests without mutating process environment variables).
    pub fn probe_tool_in_dirs(&self, id: &str, search_dirs: &[PathBuf]) -> EngineAvailability {
        let Some(desc) = self.get(id) else {
            return EngineAvailability::Unavailable {
                binary: id.to_string(),
                install_hint: format!("Unknown engine id `{id}`."),
            };
        };
        let Some(bin_name) = desc.binary_name else {
            return EngineAvailability::BuiltIn;
        };
        let Some(bin_path) = find_executable_in_dirs(bin_name, search_dirs) else {
            return EngineAvailability::Unavailable {
                binary: bin_name.to_string(),
                install_hint: desc.install_hint.to_string(),
            };
        };
        let detected = detect_tool_version(desc.id, &bin_path, search_dirs)
            .unwrap_or_else(|| "unknown".to_string());

        // Tamarin guard (RT-W5-07, Opus:RT-6-2, DS:EXT-GW5-65, Kimi:RT-6-7):
        // fail closed — unparseable/empty/timeout version banner returns VersionMismatch.
        if desc.id == "tamarin" {
            match parse_tamarin_semver(&detected) {
                Some(ver) if ver >= (1, 12, 0) => {}
                _ => {
                    return EngineAvailability::VersionMismatch {
                        path: bin_path,
                        detected_version: detected,
                        required_version: ">= 1.12.0".to_string(),
                        install_hint: desc.install_hint.to_string(),
                    };
                }
            }
        }

        // ProVerif guard P3 (`models/proverif.md`, Opus:RT-6-2, DS:EXT-GW5-65, Q3.8:EXT-GW5-06):
        // fail closed — unparseable/empty/timeout version banner returns VersionMismatch.
        if desc.id == "proverif" {
            match parse_proverif_version(&detected) {
                Some((maj, min)) if (maj, min) >= (2, 5) => {}
                _ => {
                    return EngineAvailability::VersionMismatch {
                        path: bin_path,
                        detected_version: detected,
                        required_version: ">= 2.05".to_string(),
                        install_hint: desc.install_hint.to_string(),
                    };
                }
            }
        }

        // Pinned core backends fail closed when version banner is unparseable/empty/unknown.
        if matches!(desc.id, "kernel-v3-lean" | "z3-smt2" | "maude")
            && (detected.trim().is_empty() || detected.trim().eq_ignore_ascii_case("unknown"))
        {
            return EngineAvailability::VersionMismatch {
                path: bin_path,
                detected_version: "unknown".to_string(),
                required_version: desc.version_pin.to_string(),
                install_hint: desc.install_hint.to_string(),
            };
        }

        EngineAvailability::Available {
            path: bin_path,
            detected_version: detected,
        }
    }

    /// Probe the core external verification backends registered in this registry
    /// (`kernel-v3-lean`, `tamarin`, `proverif`, `z3-smt2`, and `maude` if
    /// registered) and return an aggregated [`ToolchainAudit`].
    pub fn build_toolchain_audit(&self) -> ToolchainAudit {
        const CORE_EXTERNAL_IDS: &[&str] = &[
            "kernel-v3-lean",
            "tamarin",
            "proverif",
            "z3-smt2",
            "maude",
        ];
        let mut records = Vec::new();
        for id in CORE_EXTERNAL_IDS {
            if let Some(desc) = self.get(id) {
                let avail = self.probe_tool(id);
                records.push(availability_to_toolchain_record(desc, &avail));
            }
        }
        ToolchainAudit::from_records(records)
    }
}

/// Convert an [`EngineDescriptor`] and its live [`EngineAvailability`] probe
/// result into a structured [`ToolchainRecord`] for provenance auditing.
pub fn availability_to_toolchain_record(
    desc: &EngineDescriptor,
    avail: &EngineAvailability,
) -> ToolchainRecord {
    let (binary, detected_version, status) = match avail {
        EngineAvailability::Available {
            path,
            detected_version,
        } => {
            if matches!(
                desc.id,
                "kernel-v3-lean" | "z3-smt2" | "maude" | "tamarin" | "proverif"
            ) && (detected_version.trim().is_empty()
                || detected_version.trim().eq_ignore_ascii_case("unknown"))
            {
                (
                    Some(path.display().to_string()),
                    Some("unknown".to_string()),
                    ToolchainPinStatus::VersionMismatch {
                        required: desc.version_pin.to_string(),
                        detected: "unknown".to_string(),
                    },
                )
            } else {
                (
                    Some(path.display().to_string()),
                    Some(detected_version.clone()),
                    ToolchainPinStatus::PinnedMatch,
                )
            }
        }
        EngineAvailability::VersionMismatch {
            path,
            detected_version,
            required_version,
            ..
        } => (
            Some(path.display().to_string()),
            Some(detected_version.clone()),
            ToolchainPinStatus::VersionMismatch {
                required: required_version.clone(),
                detected: detected_version.clone(),
            },
        ),
        EngineAvailability::Unavailable { binary, .. } => (
            Some(binary.clone()),
            None,
            ToolchainPinStatus::Unavailable,
        ),
        EngineAvailability::BuiltIn => (None, None, ToolchainPinStatus::BuiltIn),
    };
    ToolchainRecord {
        tool_id: desc.id.to_string(),
        binary,
        required_pin: desc.version_pin.to_string(),
        detected_version,
        status,
    }
}

/// Build a `PATH` environment string prepending standard user toolchain bins so
/// subprocesses like `tamarin-prover` reliably discover `maude`.
pub fn augmented_path_env() -> String {
    let dirs = EngineRegistry::default_search_dirs();
    std::env::join_paths(dirs)
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_default()
}

pub fn find_executable_in_dirs(binary: &str, dirs: &[PathBuf]) -> Option<PathBuf> {
    for dir in dirs {
        let candidate = dir.join(binary);
        if is_executable_file(&candidate) {
            return Some(candidate);
        }
    }
    None
}

#[cfg(unix)]
fn is_executable_file(path: &Path) -> bool {
    use std::os::unix::fs::PermissionsExt;
    match std::fs::metadata(path) {
        Ok(meta) => meta.is_file() && (meta.permissions().mode() & 0o111 != 0),
        Err(_) => false,
    }
}

#[cfg(not(unix))]
fn is_executable_file(path: &Path) -> bool {
    path.is_file()
}

fn detect_tool_version(id: &str, bin_path: &Path, search_dirs: &[PathBuf]) -> Option<String> {
    let args: &[&str] = match id {
        "proverif" => &["-help"],
        "tamarin" | "z3-smt2" | "kernel-v3-lean" | "cryptoverif" | "easycrypt" => &["--version"],
        _ => &["--version"],
    };
    let joined_path = std::env::join_paths(search_dirs).ok()?;
    let mut cmd = Command::new(bin_path);
    cmd.args(args)
        .env("PATH", joined_path)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());

    let mut child = cmd.spawn().ok()?;
    let deadline = Instant::now() + Duration::from_secs(5);
    loop {
        match child.try_wait() {
            Ok(Some(_)) => break,
            Ok(None) => {
                if Instant::now() >= deadline {
                    let _ = child.kill();
                    let _ = child.wait();
                    return None;
                }
                std::thread::sleep(Duration::from_millis(20));
            }
            Err(_) => {
                let _ = child.kill();
                let _ = child.wait();
                return None;
            }
        }
    }
    let output = child.wait_with_output().ok()?;
    let combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    match id {
        "tamarin" => parse_tamarin_version(&combined).or_else(|| first_nonempty_line(&combined)),
        "proverif" => combined
            .lines()
            .find(|l| l.to_ascii_lowercase().contains("proverif"))
            .map(|l| l.trim().to_string())
            .or_else(|| first_nonempty_line(&combined)),
        _ => first_nonempty_line(&combined),
    }
}

fn first_nonempty_line(text: &str) -> Option<String> {
    text.lines()
        .map(str::trim)
        .find(|l| !l.is_empty())
        .map(ToOwned::to_owned)
}

/// Extract `tamarin-prover X.Y.Z` version string from CLI output.
pub fn parse_tamarin_version(output: &str) -> Option<String> {
    for line in output.lines() {
        if let Some(idx) = line.find("tamarin-prover ") {
            let rest = &line[idx + "tamarin-prover ".len()..];
            let ver = rest
                .split(|c: char| c.is_whitespace() || c == ',')
                .next()
                .unwrap_or("")
                .trim();
            if !ver.is_empty() {
                return Some(format!("tamarin-prover {ver}"));
            }
        }
    }
    None
}

/// Extract `(major, minor, patch)` from Tamarin CLI version output (e.g. `tamarin-prover 1.12.0`).
pub fn parse_tamarin_semver(output: &str) -> Option<(u32, u32, u32)> {
    let tag = parse_tamarin_version(output)?;
    let ver = tag.strip_prefix("tamarin-prover ")?.trim();
    let ver = ver.trim_end_matches(|c: char| !c.is_ascii_digit());
    let mut parts = ver.split('.');
    let maj = parts.next()?.parse::<u32>().ok()?;
    let min = parts.next()?.parse::<u32>().ok()?;
    let patch = match parts.next() {
        Some(p) => p
            .split(|c: char| !c.is_ascii_digit())
            .next()
            .filter(|s| !s.is_empty())
            .map(|s| s.parse::<u32>().ok())??,
        None => 0,
    };
    Some((maj, min, patch))
}

/// Parse `(major, minor)` from ProVerif version banner (e.g. `Proverif 2.05. ...`).
pub fn parse_proverif_version(output: &str) -> Option<(u32, u32)> {
    let lower = output.to_ascii_lowercase();
    let idx = lower.find("proverif")?;
    let rest = lower[idx + "proverif".len()..].trim_start();
    let tok = rest
        .split(|c: char| c.is_whitespace() || c == ',' || c == ';')
        .next()?;
    let tok = tok.trim_end_matches('.');
    let mut parts = tok.split('.');
    let maj = parts.next()?.parse::<u32>().ok()?;
    let min = parts.next()?.parse::<u32>().ok()?;
    Some((maj, min))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn registry_has_all_eleven_entries() {
        let reg = EngineRegistry::new();
        let ids: Vec<&str> = reg.all().iter().map(|e| e.id).collect();
        assert_eq!(
            ids,
            vec![
                "kernel-v3-lean",
                "tamarin",
                "proverif",
                "cryptoverif",
                "easycrypt",
                "estimator-tables",
                "z3-smt2",
                "native-symbolic-msr",
                "native-trace-equiv",
                "native-ac4-ff",
                "wasm-playground",
            ]
        );
        assert_eq!(reg.get("tamarin").unwrap().trust_level, TrustLevel::Reference);
        assert_eq!(reg.get("proverif").unwrap().trust_level, TrustLevel::Reference);
        assert_eq!(
            reg.get("native-symbolic-msr").unwrap().trust_level,
            TrustLevel::Experimental
        );
        assert_eq!(
            reg.get("native-trace-equiv").unwrap().trust_level,
            TrustLevel::Shadow
        );
    }

    #[test]
    fn version_parsers_extract_pinned_versions() {
        let tam = "maude tool: 'maude'\n checking version: tamarin-prover 1.12.0, (C) David Basin";
        assert_eq!(
            parse_tamarin_version(tam).as_deref(),
            Some("tamarin-prover 1.12.0")
        );
        assert_eq!(
            parse_proverif_version("Proverif 2.05. Cryptographic protocol verifier"),
            Some((2, 5))
        );
        assert_eq!(parse_proverif_version("Proverif 2.04"), Some((2, 4)));
    }

    #[test]
    fn probe_in_empty_dirs_reports_unavailable_without_fallback() {
        let reg = EngineRegistry::new();
        let avail = reg.probe_tool_in_dirs("tamarin", &[]);
        assert!(matches!(avail, EngineAvailability::Unavailable { .. }));
        assert_eq!(reg.probe_tool_in_dirs("estimator-tables", &[]), EngineAvailability::BuiltIn);
    }

    #[cfg(unix)]
    #[test]
    fn rt_w5_07_tamarin_below_1_12_returns_version_mismatch() {
        use std::os::unix::fs::PermissionsExt;
        let dir = std::env::temp_dir().join(format!(
            "proofoven_tam_ver_test_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let bin = dir.join("tamarin-prover");
        std::fs::write(&bin, "#!/bin/sh\necho 'tamarin-prover 1.4.0, (C) test'\n").unwrap();
        let mut perms = std::fs::metadata(&bin).unwrap().permissions();
        perms.set_mode(0o755);
        std::fs::set_permissions(&bin, perms).unwrap();

        let reg = EngineRegistry::new();
        let avail = reg.probe_tool_in_dirs("tamarin", &[dir.clone()]);
        assert!(
            matches!(
                avail,
                EngineAvailability::VersionMismatch {
                    ref detected_version,
                    ref required_version,
                    ..
                } if detected_version.contains("1.4.0") && required_version == ">= 1.12.0"
            ),
            "expected VersionMismatch for tamarin 1.4.0, got {avail:?}"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn tamarin_semver_parser_handles_three_and_two_parts() {
        assert_eq!(parse_tamarin_semver("tamarin-prover 1.12.0, (C)"), Some((1, 12, 0)));
        assert_eq!(parse_tamarin_semver("tamarin-prover 1.4.0"), Some((1, 4, 0)));
        assert_eq!(parse_tamarin_semver("tamarin-prover 1.11"), Some((1, 11, 0)));
    }

    #[test]
    fn availability_to_toolchain_record_maps_all_four_variants() {
        let reg = EngineRegistry::new();
        let tamarin = reg.get("tamarin").unwrap();
        let builtin_desc = reg.get("estimator-tables").unwrap();

        let avail_rec = availability_to_toolchain_record(
            tamarin,
            &EngineAvailability::Available {
                path: PathBuf::from("/usr/local/bin/tamarin-prover"),
                detected_version: "tamarin-prover 1.12.0".to_string(),
            },
        );
        assert_eq!(
            avail_rec,
            ToolchainRecord {
                tool_id: "tamarin".to_string(),
                binary: Some("/usr/local/bin/tamarin-prover".to_string()),
                required_pin: tamarin.version_pin.to_string(),
                detected_version: Some("tamarin-prover 1.12.0".to_string()),
                status: ToolchainPinStatus::PinnedMatch,
            }
        );

        let mismatch_rec = availability_to_toolchain_record(
            tamarin,
            &EngineAvailability::VersionMismatch {
                path: PathBuf::from("/usr/local/bin/tamarin-prover"),
                detected_version: "tamarin-prover 1.4.0".to_string(),
                required_version: ">= 1.12.0".to_string(),
                install_hint: tamarin.install_hint.to_string(),
            },
        );
        assert_eq!(
            mismatch_rec,
            ToolchainRecord {
                tool_id: "tamarin".to_string(),
                binary: Some("/usr/local/bin/tamarin-prover".to_string()),
                required_pin: tamarin.version_pin.to_string(),
                detected_version: Some("tamarin-prover 1.4.0".to_string()),
                status: ToolchainPinStatus::VersionMismatch {
                    required: ">= 1.12.0".to_string(),
                    detected: "tamarin-prover 1.4.0".to_string(),
                },
            }
        );

        let unavail_rec = availability_to_toolchain_record(
            tamarin,
            &EngineAvailability::Unavailable {
                binary: "tamarin-prover".to_string(),
                install_hint: tamarin.install_hint.to_string(),
            },
        );
        assert_eq!(
            unavail_rec,
            ToolchainRecord {
                tool_id: "tamarin".to_string(),
                binary: Some("tamarin-prover".to_string()),
                required_pin: tamarin.version_pin.to_string(),
                detected_version: None,
                status: ToolchainPinStatus::Unavailable,
            }
        );

        let builtin_rec =
            availability_to_toolchain_record(builtin_desc, &EngineAvailability::BuiltIn);
        assert_eq!(
            builtin_rec,
            ToolchainRecord {
                tool_id: "estimator-tables".to_string(),
                binary: None,
                required_pin: builtin_desc.version_pin.to_string(),
                detected_version: None,
                status: ToolchainPinStatus::BuiltIn,
            }
        );
    }

    #[test]
    fn toolchain_audit_fails_closed_on_maude_version_mismatch() {
        let maude_desc = EngineDescriptor {
            id: "maude",
            version_pin: "<= 3.5.1",
            model: EngineModel::SymbolicDolevYao,
            fragment: "AC rewriting backend for Tamarin",
            trust_level: TrustLevel::Reference,
            license: "GPL-2.0+",
            invocation_mode: InvocationMode::Subprocess,
            role: "Subprocess backend for tamarin-prover",
            binary_name: Some("maude"),
            install_hint: "Install Maude <= 3.5.1.",
        };
        let maude_mismatch = availability_to_toolchain_record(
            &maude_desc,
            &EngineAvailability::VersionMismatch {
                path: PathBuf::from("/usr/local/bin/maude"),
                detected_version: "3.6.0".to_string(),
                required_version: "<= 3.5.1".to_string(),
                install_hint: maude_desc.install_hint.to_string(),
            },
        );
        let reg = EngineRegistry::new();
        let proverif = reg.get("proverif").unwrap();
        let proverif_ok = availability_to_toolchain_record(
            proverif,
            &EngineAvailability::Available {
                path: PathBuf::from("/usr/local/bin/proverif"),
                detected_version: "Proverif 2.05".to_string(),
            },
        );

        let audit = ToolchainAudit::from_records(vec![proverif_ok, maude_mismatch]);
        assert!(!audit.all_active_pinned);
        assert_eq!(audit.warnings.len(), 1);
        assert!(audit.warnings[0].contains("maude"));
        assert!(audit.warnings[0].contains("<= 3.5.1"));
        assert!(audit.warnings[0].contains("3.6.0"));
    }

    #[test]
    fn unknown_version_fails_closed_for_pinned_core_backends() {
        use std::os::unix::fs::PermissionsExt;
        let reg = EngineRegistry::new();
        for (tag, id, bin_name) in [
            ("lean_unk", "kernel-v3-lean", "lean"),
            ("z3_unk", "z3-smt2", "z3"),
        ] {
            let desc = reg.get(id).unwrap();
            let dir = std::env::temp_dir().join(format!(
                "proofoven_unk_ver_{tag}_{}",
                std::process::id()
            ));
            let _ = std::fs::remove_dir_all(&dir);
            std::fs::create_dir_all(&dir).unwrap();
            let bin = dir.join(bin_name);
            std::fs::write(&bin, "#!/bin/sh\nexit 0\n").unwrap();
            let mut perms = std::fs::metadata(&bin).unwrap().permissions();
            perms.set_mode(0o755);
            std::fs::set_permissions(&bin, perms).unwrap();

            let avail = reg.probe_tool_in_dirs(id, &[dir.clone()]);
            let _ = std::fs::remove_dir_all(&dir);

            assert!(
                matches!(
                    avail,
                    EngineAvailability::VersionMismatch {
                        ref detected_version,
                        ref required_version,
                        ..
                    } if detected_version == "unknown" && required_version == desc.version_pin
                ),
                "expected VersionMismatch(unknown) for `{id}`, got {avail:?}"
            );

            let rec = availability_to_toolchain_record(desc, &avail);
            let audit = ToolchainAudit::from_records(vec![rec]);
            assert!(
                !audit.all_active_pinned,
                "audit.all_active_pinned must be false for unknown `{id}` version"
            );
        }

        // Maude descriptor may not be registered directly in EngineRegistry; verify mapping too.
        let maude_desc = EngineDescriptor {
            id: "maude",
            version_pin: "<= 3.5.1",
            model: EngineModel::SymbolicDolevYao,
            fragment: "AC rewriting backend for Tamarin",
            trust_level: TrustLevel::Reference,
            license: "GPL-2.0+",
            invocation_mode: InvocationMode::Subprocess,
            role: "Subprocess backend for tamarin-prover",
            binary_name: Some("maude"),
            install_hint: "Install Maude <= 3.5.1.",
        };
        let maude_rec = availability_to_toolchain_record(
            &maude_desc,
            &EngineAvailability::Available {
                path: PathBuf::from("/usr/local/bin/maude"),
                detected_version: "unknown".to_string(),
            },
        );
        assert!(matches!(
            maude_rec.status,
            ToolchainPinStatus::VersionMismatch { ref detected, .. } if detected == "unknown"
        ));
        let audit = ToolchainAudit::from_records(vec![maude_rec]);
        assert!(!audit.all_active_pinned);
    }
}

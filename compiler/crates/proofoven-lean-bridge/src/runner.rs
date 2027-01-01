use crate::LeanCertResult;
use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::{Mutex, OnceLock};
use std::time::Instant;

/// Strict Lean 4 foundation axiom whitelist permitted under `StrictClassical`.
pub const ALLOWED_AXIOMS: &[&str] = &["propext", "Classical.choice", "Quot.sound"];

static CERT_CACHE: OnceLock<Mutex<BTreeMap<String, LeanCertResult>>> = OnceLock::new();

fn cert_cache() -> &'static Mutex<BTreeMap<String, LeanCertResult>> {
    CERT_CACHE.get_or_init(|| Mutex::new(BTreeMap::new()))
}

/// Compute the BLAKE3 cache key for a Lean 4 source file.
pub fn source_blake3(lean_source: &str) -> String {
    blake3::hash(lean_source.as_bytes()).to_hex().to_string()
}

/// Hash all Lean sources under `ProofOven/` (and the Lake/toolchain config) so the
/// certificate cache is invalidated whenever an imported kernel/metatheory module changes.
pub fn lean_sources_fingerprint(lean_root: &Path) -> String {
    fn collect(dir: &Path, out: &mut Vec<PathBuf>) {
        let Ok(entries) = std::fs::read_dir(dir) else {
            return;
        };
        let mut paths: Vec<PathBuf> = entries.filter_map(|e| e.ok().map(|x| x.path())).collect();
        paths.sort();
        for path in paths {
            if path.is_dir() {
                collect(&path, out);
            } else if path.extension().is_some_and(|ext| ext == "lean") {
                out.push(path);
            }
        }
    }

    let mut files = Vec::new();
    collect(&lean_root.join("ProofOven"), &mut files);
    for rel in ["lakefile.toml", "lakefile.lean", "lean-toolchain"] {
        let p = lean_root.join(rel);
        if p.is_file() {
            files.push(p);
        }
    }
    files.sort();

    let mut hasher = blake3::Hasher::new();
    hasher.update(b"ProofOven.LeanSources.Fingerprint:");
    for path in files {
        let rel = path
            .strip_prefix(lean_root)
            .unwrap_or(&path)
            .to_string_lossy();
        hasher.update(rel.as_bytes());
        hasher.update(&[0u8]);
        match std::fs::read(&path) {
            Ok(bytes) => {
                hasher.update(&(bytes.len() as u64).to_le_bytes());
                hasher.update(&bytes);
            }
            Err(_) => {
                hasher.update(b"<unreadable>");
            }
        }
        hasher.update(&[0xffu8]);
    }
    hasher.finalize().to_hex().to_string()
}

/// Clear the in-memory certificate verification cache.
pub fn clear_cache() {
    if let Ok(mut guard) = cert_cache().lock() {
        guard.clear();
    }
}

/// Locate the `lake` binary on `PATH` or under `$HOME/.elan/bin`.
pub fn find_lake() -> Result<PathBuf, String> {
    if let Some(paths) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&paths) {
            let candidate = dir.join("lake");
            if candidate.is_file() {
                return Ok(candidate);
            }
        }
    }
    if let Some(home) = std::env::var_os("HOME") {
        let candidate = PathBuf::from(home).join(".elan").join("bin").join("lake");
        if candidate.is_file() {
            return Ok(candidate);
        }
    }
    Err("E_LEAN_TOOLCHAIN_MISSING: could not locate `lake` on PATH or in $HOME/.elan/bin".to_string())
}

/// Build a `PATH` value that includes the directory containing `lake_bin`.
pub(crate) fn path_with_lake_dir(lake_bin: &Path) -> String {
    let mut entries = Vec::new();
    if let Some(parent) = lake_bin.parent() {
        entries.push(parent.to_path_buf());
    }
    if let Some(existing) = std::env::var_os("PATH") {
        entries.extend(std::env::split_paths(&existing));
    }
    std::env::join_paths(entries)
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_default()
}

/// Ensure `lean_root` looks like a valid Lake workspace.
pub(crate) fn validate_lean_root(lean_root: &Path) -> Result<(), String> {
    if !lean_root.is_dir() {
        return Err(format!(
            "E_LEAN_ROOT_INVALID: Lean root directory does not exist: {}",
            lean_root.display()
        ));
    }
    if !lean_root.join("lakefile.toml").is_file() && !lean_root.join("lakefile.lean").is_file() {
        return Err(format!(
            "E_LEAN_ROOT_INVALID: missing lakefile.toml/lakefile.lean in {}",
            lean_root.display()
        ));
    }
    Ok(())
}

/// Execute `lake env lean --stdin` inside `lean_root` and return `(success, stdout, stderr, elapsed_ms)`.
pub(crate) fn run_lake_env_lean_stdin(
    lean_root: &Path,
    lean_source: &str,
) -> Result<(bool, String, String, u64), String> {
    validate_lean_root(lean_root)?;
    let lake_bin = find_lake()?;
    let path_env = path_with_lake_dir(&lake_bin);
    let start = Instant::now();

    let mut child = Command::new(&lake_bin)
        .args(["env", "lean", "--stdin"])
        .current_dir(lean_root)
        .env("PATH", path_env)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("E_LEAN_SPAWN_FAILED: failed to spawn `lake env lean --stdin`: {e}"))?;

    let stdin_handle = child.stdin.take();
    let write_res = std::thread::scope(|scope| {
        let writer = scope.spawn(move || {
            if let Some(mut stdin) = stdin_handle {
                stdin.write_all(lean_source.as_bytes())?;
                stdin.flush()?;
            }
            Ok::<(), std::io::Error>(())
        });
        let output = child.wait_with_output();
        let w = writer.join().map_err(|_| "stdin writer panicked".to_string());
        (w, output)
    });

    let elapsed_ms = start.elapsed().as_millis() as u64;
    let output = write_res
        .1
        .map_err(|e| format!("E_LEAN_WAIT_FAILED: failed waiting on Lean kernel: {e}"))?;

    // Ignore BrokenPipe if Lean exited early due to a syntax/import error.
    if let Ok(Err(e)) = write_res.0 {
        if e.kind() != std::io::ErrorKind::BrokenPipe && output.status.success() {
            return Err(format!("E_LEAN_STDIN_FAILED: failed piping Lean source: {e}"));
        }
    }

    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    Ok((output.status.success(), stdout, stderr, elapsed_ms))
}

/// Parse `#print axioms` output (plus `declaration uses 'sorry'` warnings) into `(axioms_used, per_theorem_axioms)`.
pub fn parse_printed_axioms(output: &str) -> (Vec<String>, Vec<(String, Vec<String>)>) {
    let mut all_axioms = BTreeSet::new();
    let mut per_theorem = Vec::new();
    let mut remaining = output;

    while let Some(pos) = remaining.find("depends on axioms:") {
        let line_start = remaining[..pos].rfind('\n').map(|i| i + 1).unwrap_or(0);
        let prefix = remaining[line_start..pos].trim();
        let thm_name = prefix
            .trim_matches('\'')
            .trim()
            .to_string();

        let after = &remaining[pos + "depends on axioms:".len()..];
        if let Some(open) = after.find('[') {
            let list_tail = &after[open + 1..];
            if let Some(close) = list_tail.find(']') {
                let items: Vec<String> = list_tail[..close]
                    .split(',')
                    .map(str::trim)
                    .filter(|s| !s.is_empty())
                    .map(ToOwned::to_owned)
                    .collect();
                for ax in &items {
                    all_axioms.insert(ax.clone());
                }
                per_theorem.push((thm_name, items));
                remaining = &list_tail[close + 1..];
                continue;
            }
        }
        remaining = after;
    }

    for line in output.lines() {
        let trimmed = line.trim();
        if let Some(pos) = trimmed.find("does not depend on any axioms") {
            let thm_name = trimmed[..pos].trim().trim_matches('\'').to_string();
            per_theorem.push((thm_name, Vec::new()));
        }
    }

    if output.contains("declaration uses 'sorry'") {
        all_axioms.insert("sorryAx".to_string());
    }

    (all_axioms.into_iter().collect(), per_theorem)
}

/// Partition used axioms into forbidden axioms outside [`ALLOWED_AXIOMS`].
pub fn find_forbidden_axioms(axioms_used: &[String]) -> Vec<String> {
    axioms_used
        .iter()
        .filter(|ax| !ALLOWED_AXIOMS.contains(&ax.as_str()))
        .cloned()
        .collect()
}

/// Extract all explicit `#print axioms <ident>` targets declared outside comments/strings.
fn extract_print_axiom_targets(lean_source: &str) -> Vec<String> {
    let cleaned = crate::audit::strip_comments_and_strings(lean_source);
    let mut targets = Vec::new();
    for line in cleaned.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("#print") {
            let mut toks = rest.split_whitespace();
            if toks.next() == Some("axioms") {
                if let Some(raw) = toks.next() {
                    let name: String = raw
                        .chars()
                        .take_while(|c| c.is_alphanumeric() || *c == '_' || *c == '.' || *c == '\'')
                        .collect();
                    if !name.is_empty() {
                        targets.push(name);
                    }
                }
            }
        }
    }
    targets
}

/// Verify an arbitrary Lean 4 source snippet against `lean_root` via `lake env lean --stdin`,
/// parsing `#print axioms` output and caching clean verified results in memory by `BLAKE3(lean_source)`.
///
/// S17-A-12: Fails closed (`axiom_audit_clean = false`) unless `#print axioms <target>` output
/// actually appeared in Lean's output for every target (and at least one audited theorem exists).
pub fn verify_lean_source(
    module_name: &str,
    lean_source: &str,
    lean_root: &Path,
) -> Result<LeanCertResult, String> {
    let cache_key = format!(
        "{}::{}::{}",
        lean_root.display(),
        lean_sources_fingerprint(lean_root),
        source_blake3(lean_source)
    );
    let start = Instant::now();
    if let Ok(guard) = cert_cache().lock() {
        if let Some(cached) = guard.get(&cache_key) {
            let mut hit = cached.clone();
            hit.module_name = module_name.to_string();
            hit.elapsed_ms = start.elapsed().as_millis() as u64;
            return Ok(hit);
        }
    }

    let (exit_ok, stdout, raw_stderr, elapsed_ms) = run_lake_env_lean_stdin(lean_root, lean_source)?;
    let combined = if raw_stderr.is_empty() {
        stdout.clone()
    } else if stdout.is_empty() {
        raw_stderr.clone()
    } else {
        format!("{stdout}\n{raw_stderr}")
    };

    let expected_targets = extract_print_axiom_targets(lean_source);
    let (axioms_used, per_theorem) = parse_printed_axioms(&combined);
    let forbidden = find_forbidden_axioms(&axioms_used);
    let missing_targets: Vec<String> = expected_targets
        .iter()
        .filter(|target| {
            let suffix = format!(".{target}");
            !per_theorem
                .iter()
                .any(|(printed, _)| printed == *target || printed.ends_with(&suffix))
        })
        .cloned()
        .collect();
    let has_audit_confirmation = !per_theorem.is_empty() && missing_targets.is_empty();
    let axiom_audit_clean = forbidden.is_empty() && has_audit_confirmation;
    let verified = exit_ok && axiom_audit_clean;

    let mut diag_stderr = String::new();
    if !raw_stderr.trim().is_empty() {
        diag_stderr.push_str(raw_stderr.trim_end());
    }
    if !exit_ok && !stdout.trim().is_empty() {
        if !diag_stderr.is_empty() {
            diag_stderr.push('\n');
        }
        diag_stderr.push_str(stdout.trim_end());
    }
    if !forbidden.is_empty() {
        if !diag_stderr.is_empty() {
            diag_stderr.push('\n');
        }
        diag_stderr.push_str(&format!(
            "E_LEAN_AXIOM_AUDIT_FAIL: forbidden axioms detected: [{}]",
            forbidden.join(", ")
        ));
    }
    if !has_audit_confirmation {
        if !diag_stderr.is_empty() {
            diag_stderr.push('\n');
        }
        if per_theorem.is_empty() {
            diag_stderr.push_str(
                "E_LEAN_AXIOM_AUDIT_FAIL: missing `#print axioms` confirmation in Lean output (fail closed)",
            );
        } else {
            diag_stderr.push_str(&format!(
                "E_LEAN_AXIOM_AUDIT_FAIL: missing `#print axioms` output for target(s): [{}]",
                missing_targets.join(", ")
            ));
        }
    }

    let result = LeanCertResult {
        module_name: module_name.to_string(),
        lean_source: lean_source.to_string(),
        verified,
        axioms_used,
        axiom_audit_clean,
        elapsed_ms,
        stderr: diag_stderr,
    };

    if result.verified {
        if let Ok(mut guard) = cert_cache().lock() {
            guard.insert(cache_key, result.clone());
        }
    }

    Ok(result)
}


#[cfg(test)]
mod runner_cache_tests {
    use super::*;

    #[test]
    fn cache_fingerprint_changes_with_kernel_source_edits() {
        let base = std::env::temp_dir().join(format!(
            "proofoven_runner_fp_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        let kernel = base.join("ProofOven/Kernel");
        std::fs::create_dir_all(&kernel).unwrap();
        let f = kernel.join("Kernel.lean");
        std::fs::write(&f, "theorem a : True := trivial\n").unwrap();
        let fp1 = lean_sources_fingerprint(&base);
        std::fs::write(&f, "theorem a : True := trivial\n-- changed\n").unwrap();
        let fp2 = lean_sources_fingerprint(&base);
        assert_ne!(fp1, fp2, "fingerprint must change when kernel source changes");
        let _ = std::fs::remove_dir_all(&base);
    }
}

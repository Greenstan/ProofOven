use std::io::{ErrorKind, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::thread;
use std::time::{Duration, Instant};

const DEFAULT_Z3_TIMEOUT: Duration = Duration::from_secs(10);
const MAX_Z3_OUTPUT_BYTES: usize = 16 * 1024 * 1024;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SmtOutcome {
    Sat(String),
    Unsat,
    Unknown(String),
}

/// Locate the `z3` binary on `PATH` or in `$HOME/.local/bin/z3`.
pub fn find_z3_binary() -> Option<PathBuf> {
    if let Ok(out) = Command::new("z3").arg("--version").output() {
        if out.status.success() {
            return Some(PathBuf::from("z3"));
        }
    }
    if let Ok(home) = std::env::var("HOME") {
        let local = PathBuf::from(home).join(".local/bin/z3");
        if local.is_file() {
            if let Ok(out) = Command::new(&local).arg("--version").output() {
                if out.status.success() {
                    return Some(local);
                }
            }
        }
    }
    None
}

fn read_pipe_bounded<R: Read>(mut reader: R, cap: usize) -> (Vec<u8>, bool) {
    let mut buf = Vec::new();
    let mut chunk = [0u8; 8192];
    let mut truncated = false;
    loop {
        match reader.read(&mut chunk) {
            Ok(0) => break,
            Ok(n) => {
                if buf.len().saturating_add(n) > cap {
                    let keep = cap.saturating_sub(buf.len());
                    buf.extend_from_slice(&chunk[..keep]);
                    truncated = true;
                    break;
                }
                buf.extend_from_slice(&chunk[..n]);
            }
            Err(e) if e.kind() == ErrorKind::Interrupted => continue,
            Err(_) => break,
        }
    }
    (buf, truncated)
}

/// Parse SMT-LIB 2.6 stdout/stderr strictly and fail closed on errors, non-zero
/// exit status, stderr diagnostics, unexpected output, or ambiguous multi-verdict
/// output (`AUD-SLV-66`, `Kimi:RT-6-13`).
fn parse_smt_outcome(
    success: bool,
    status_desc: &str,
    stdout: &str,
    stderr: &str,
    truncated: bool,
) -> Result<SmtOutcome, String> {
    if truncated {
        return Err("z3 output exceeded safety cap".to_string());
    }
    if !success {
        let mut detail = String::new();
        if !stderr.is_empty() {
            detail.push_str(stderr);
        }
        if !stdout.is_empty() {
            if !detail.is_empty() {
                detail.push_str(" | stdout: ");
            }
            detail.push_str(stdout.lines().next().unwrap_or(stdout));
        }
        return Err(format!("z3 exited {status_desc}: {detail}"));
    }

    let mut statuses: Vec<&str> = Vec::new();
    let mut error_lines: Vec<&str> = Vec::new();
    let mut other_lines: Vec<&str> = Vec::new();
    for raw in stdout.lines() {
        let line = raw.trim();
        if line.is_empty() {
            continue;
        }
        let lower = line.to_ascii_lowercase();
        if lower.starts_with("(error")
            || lower.starts_with("error:")
            || lower.starts_with("error ")
            || lower == "error"
            || lower.contains("parse error")
            || lower.starts_with("unsupported")
            || lower.starts_with("warning:")
            || lower.starts_with("warning ")
        {
            error_lines.push(line);
        } else if matches!(line, "sat" | "unsat" | "unknown") {
            statuses.push(line);
        } else {
            other_lines.push(line);
        }
    }

    if !error_lines.is_empty() {
        return Err(format!(
            "solver reported error: {}",
            error_lines.join("; ")
        ));
    }
    if !stderr.is_empty() {
        return Err(format!("solver emitted stderr diagnostic: {stderr}"));
    }

    if statuses.len() != 1 {
        return Err(format!(
            "solver returned ambiguous or missing status (expected exactly 1, got {}): {stdout}",
            statuses.len()
        ));
    }

    match statuses[0] {
        "sat" => Ok(SmtOutcome::Sat(stdout.to_string())),
        "unsat" => {
            if !other_lines.is_empty() {
                return Err(format!(
                    "solver emitted unexpected output after unsat: {}",
                    other_lines.join("; ")
                ));
            }
            Ok(SmtOutcome::Unsat)
        }
        _ => {
            if !other_lines.is_empty() {
                return Err(format!(
                    "solver emitted unexpected output with unknown: {}",
                    other_lines.join("; ")
                ));
            }
            Ok(SmtOutcome::Unknown(stdout.to_string()))
        }
    }
}

/// Execute an SMT-LIB 2.6 query against an explicit solver binary with concurrent
/// stdin/stdout/stderr piping and a hard wall-clock deadline (`AUD-SLV-66`, `AUD-SLV-67`).
pub fn run_z3_smt2_with_binary(
    bin: &Path,
    script: &str,
    timeout: Duration,
) -> Result<SmtOutcome, String> {
    let t_secs = timeout.as_secs().max(1);
    let mut child = Command::new(bin)
        .args(["-in", "-smt2", &format!("-T:{t_secs}")])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("failed to spawn z3: {e}"))?;

    // Drain stdout and stderr concurrently while writing stdin on a dedicated thread
    // to prevent pipe deadlocks on large SMT-LIB 2.6 scripts.
    let writer_handle = child.stdin.take().map(|mut stdin| {
        let bytes = script.as_bytes().to_vec();
        thread::spawn(move || -> Result<(), String> {
            let mut offset = 0usize;
            while offset < bytes.len() {
                match stdin.write(&bytes[offset..]) {
                    Ok(0) => break,
                    Ok(n) => offset += n,
                    Err(e) if e.kind() == ErrorKind::Interrupted => continue,
                    // Child may exit early on syntax error before consuming full stdin.
                    Err(e) if e.kind() == ErrorKind::BrokenPipe => break,
                    Err(e) => return Err(format!("failed to write SMT2 to z3 stdin: {e}")),
                }
            }
            let _ = stdin.flush();
            Ok(())
        })
    });

    let stdout_handle = child
        .stdout
        .take()
        .map(|stdout| thread::spawn(move || read_pipe_bounded(stdout, MAX_Z3_OUTPUT_BYTES)));
    let stderr_handle = child
        .stderr
        .take()
        .map(|stderr| thread::spawn(move || read_pipe_bounded(stderr, MAX_Z3_OUTPUT_BYTES)));

    let deadline = Instant::now() + timeout;
    let mut timed_out = false;
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) => {
                if Instant::now() >= deadline {
                    timed_out = true;
                    let _ = child.kill();
                    match child.wait() {
                        Ok(st) => break st,
                        Err(e) => return Err(format!("z3 wait after timeout failed: {e}")),
                    }
                }
                let remaining = deadline.saturating_duration_since(Instant::now());
                thread::sleep(remaining.min(Duration::from_millis(5)));
            }
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                return Err(format!("z3 execution error: {e}"));
            }
        }
    };

    if timed_out {
        // Return immediately without blocking on reader/writer joins in case a
        // killed child left a grandchild holding inherited stdout/stderr pipe FDs.
        return Ok(SmtOutcome::Unknown(format!(
            "z3 timed out after {}ms",
            timeout.as_millis()
        )));
    }

    let write_res = writer_handle
        .and_then(|h| h.join().ok())
        .unwrap_or(Ok(()));
    let (stdout_bytes, stdout_trunc) = stdout_handle
        .and_then(|h| h.join().ok())
        .unwrap_or_default();
    let (stderr_bytes, stderr_trunc) = stderr_handle
        .and_then(|h| h.join().ok())
        .unwrap_or_default();
    write_res?;

    let stdout = String::from_utf8_lossy(&stdout_bytes).trim().to_string();
    let stderr = String::from_utf8_lossy(&stderr_bytes).trim().to_string();
    parse_smt_outcome(
        status.success(),
        &status.to_string(),
        &stdout,
        &stderr,
        stdout_trunc || stderr_trunc,
    )
}

/// Execute an SMT-LIB 2.6 query against the supervised `z3` process with an explicit timeout.
pub fn run_z3_smt2_with_timeout(script: &str, timeout: Duration) -> Result<SmtOutcome, String> {
    let z3 = find_z3_binary().ok_or_else(|| "z3 binary not found".to_string())?;
    run_z3_smt2_with_binary(&z3, script, timeout)
}

/// Execute an SMT-LIB 2.6 query against the supervised `z3` process over stdin/stdout.
pub fn run_z3_smt2(script: &str) -> Result<SmtOutcome, String> {
    run_z3_smt2_with_timeout(script, DEFAULT_Z3_TIMEOUT)
}

/// Run a two-step SMT-LIB query that checks satisfiability first and only requests
/// `(get-value ...)` when the solver returns `sat` (`Kimi:RT-6-18`).
///
/// Never appends `(get-value ...)` unconditionally after `(check-sat)`, avoiding
/// Z3 exit status 1 with `(error "model is not available")` on `unsat`.
fn run_z3_check_sat_with_model(base_script: &str, model_vars: &[&str]) -> Result<SmtOutcome, String> {
    let check_script = format!("{base_script}\n(check-sat)\n");
    match run_z3_smt2(&check_script)? {
        SmtOutcome::Sat(_) if !model_vars.is_empty() => {
            let model_script = format!(
                "{base_script}\n(check-sat)\n(get-value ({}))\n",
                model_vars.join(" ")
            );
            run_z3_smt2(&model_script)
        }
        other => Ok(other),
    }
}

/// Bounded 2-round SMT replay check in `QF_LIA`:
/// asks whether an adversary can send a replayed round tag `r2 <= last_round_1`
/// and still have the honest receiver accept (`accepted = true`).
pub fn smt_check_replay(has_replay_guard: bool) -> Result<SmtOutcome, String> {
    let guard_assert = if has_replay_guard {
        "(assert (= accepted (= r2 (+ last_round_1 1))))"
    } else {
        "(assert (= accepted true))"
    };
    let base = format!(
        r#"(set-logic QF_LIA)
(declare-const last_round_0 Int)
(declare-const r1 Int)
(declare-const last_round_1 Int)
(declare-const r2 Int)
(declare-const accepted Bool)
(assert (= last_round_0 0))
(assert (= r1 1))
(assert (= last_round_1 r1))
; Replay condition: adversary replays an earlier round tag (r2 <= last_round_1)
(assert (and (>= r2 1) (<= r2 last_round_1)))
{guard_assert}
(assert accepted)"#
    );
    run_z3_check_sat_with_model(&base, &["r1", "last_round_1", "r2", "accepted"])
}

/// Exact rational reduction bound violation check in `QF_LRA`:
/// checks whether `obs_num / obs_den > claimed_num / claimed_den`.
pub fn smt_check_bound_violation(
    obs_num: u64,
    obs_den: u64,
    claimed_num: u64,
    claimed_den: u64,
) -> Result<SmtOutcome, String> {
    if obs_den == 0 || claimed_den == 0 {
        return Err("zero denominator in SMT rational check".to_string());
    }
    let base = format!(
        r#"(set-logic QF_LRA)
(declare-const adv Real)
(declare-const bound Real)
(assert (= adv (/ {obs_num}.0 {obs_den}.0)))
(assert (= bound (/ {claimed_num}.0 {claimed_den}.0)))
(assert (> adv bound))"#
    );
    run_z3_check_sat_with_model(&base, &["adv", "bound"])
}

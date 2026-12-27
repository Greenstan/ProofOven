use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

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

/// Execute an SMT-LIB 2.6 query against the supervised `z3` process over stdin/stdout.
pub fn run_z3_smt2(script: &str) -> Result<SmtOutcome, String> {
    let z3 = find_z3_binary().ok_or_else(|| "z3 binary not found".to_string())?;
    let mut child = Command::new(&z3)
        .args(["-in", "-smt2", "-T:5"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("failed to spawn z3: {e}"))?;

    if let Some(mut stdin) = child.stdin.take() {
        stdin
            .write_all(script.as_bytes())
            .map_err(|e| format!("failed to write SMT2 to z3 stdin: {e}"))?;
    }
    let output = child
        .wait_with_output()
        .map_err(|e| format!("z3 execution error: {e}"))?;
    let stdout = String::from_utf8_lossy(&output.stdout).trim().to_string();
    let stderr = String::from_utf8_lossy(&output.stderr).trim().to_string();
    if !output.status.success() && stdout.is_empty() {
        return Err(format!("z3 exited {}: {stderr}", output.status));
    }

    let first_line = stdout.lines().next().unwrap_or("").trim();
    match first_line {
        "sat" => Ok(SmtOutcome::Sat(stdout)),
        "unsat" => Ok(SmtOutcome::Unsat),
        _ => Ok(SmtOutcome::Unknown(stdout)),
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
    let smt = format!(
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
(assert accepted)
(check-sat)
(get-value (r1 last_round_1 r2 accepted))
"#
    );
    run_z3_smt2(&smt)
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
    let smt = format!(
        r#"(set-logic QF_LRA)
(declare-const adv Real)
(declare-const bound Real)
(assert (= adv (/ {obs_num}.0 {obs_den}.0)))
(assert (= bound (/ {claimed_num}.0 {claimed_den}.0)))
(assert (> adv bound))
(check-sat)
(get-value (adv bound))
"#
    );
    run_z3_smt2(&smt)
}

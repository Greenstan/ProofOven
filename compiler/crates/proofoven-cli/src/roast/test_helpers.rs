use crate::kitchen::ResolvedConfig;
use std::fs;
use std::path::{Path, PathBuf};


/// Resolve `exec.property_trials` (with optional profile override) from the nearest
/// `ProofOven.kitchen` manifest for `file` (`TOOL-01`).
///
/// Precedence: `@auto_test(trials)` > `kitchen.exec.property_trials` > default `256`.
/// Returns `None` when no manifest explicitly configures `property_trials`.
pub(super) fn resolve_kitchen_property_trials(
    file: &Path,
    resolved: &ResolvedConfig,
    manifest_dir: Option<&Path>,
) -> Option<usize> {
    let extract_from_manifest = |manifest_path: &Path| -> Option<usize> {
        let raw = fs::read_to_string(manifest_path).ok()?;
        let manifest = crate::kitchen::KitchenManifest::parse_toml(&raw).ok()?;
        let prof_trials = resolved
            .profile_name
            .as_deref()
            .and_then(|p| manifest.profile.get(p))
            .and_then(|p| p.property_trials);
        prof_trials.or(manifest.exec.property_trials)
    };

    // 1. Walk ancestors of `file` first so a file inside a workspace with its own
    //    `ProofOven.kitchen` picks up that workspace's `exec.property_trials` even when
    //    `oven test <path>` is invoked from another directory.
    let start_dir = if file.is_absolute() {
        file.parent().map(PathBuf::from)
    } else {
        std::env::current_dir()
            .ok()
            .map(|cwd| cwd.join(file))
            .and_then(|p| p.parent().map(PathBuf::from))
    };
    if let Some(mut cur) = start_dir {
        loop {
            let candidate = cur.join("ProofOven.kitchen");
            if candidate.is_file() {
                return extract_from_manifest(&candidate);
            }
            if !cur.pop() {
                break;
            }
        }
    }

    // 2. Fallback to the CLI-discovered `manifest_dir` (e.g. `--manifest` or cwd manifest).
    if let Some(dir) = manifest_dir {
        let candidate = dir.join("ProofOven.kitchen");
        if candidate.is_file() {
            if let Some(n) = extract_from_manifest(&candidate) {
                return Some(n);
            }
        }
        if resolved.property_trials != ResolvedConfig::default().property_trials {
            return Some(resolved.property_trials);
        }
    }

    if resolved.property_trials != ResolvedConfig::default().property_trials {
        return Some(resolved.property_trials);
    }
    None
}


/// AUD-TEST-1: When a `test` or `property` block stops early on an inconclusive
/// statistical assertion (`ControlFlow::Inconclusive`), continue checking the
/// remaining statements in that block so a subsequent definite failure
/// (e.g., `assert(1 == 2)`) is NEVER masked as `inconclusive`.
fn eval_block_checking_failures_after_inconclusive(
    s: &mut proofoven_eval::EvalSession,
    stmts: &[proofoven_syntax::Spanned<proofoven_syntax::Stmt>],
) -> Result<(), proofoven_eval::eval::ControlFlow> {
    use proofoven_eval::eval::ControlFlow;
    let mut first_inconclusive: Option<String> = None;
    for st in stmts {
        // RT-TEST-01: Recurse into `Stmt::If` branches so an inconclusive assertion inside
        // a conditional block does not mask a subsequent definite failure (e.g. `assert(1 == 2)`).
        if let proofoven_syntax::Stmt::If {
            cond,
            then_branch,
            else_branch,
        } = &st.node
        {
            match s.eval_expr_cf(cond) {
                Ok(val) => {
                    let branch = match val.as_bool() {
                        Ok(true) => Some(then_branch.as_slice()),
                        Ok(false) => else_branch.as_deref(),
                        Err(msg) => return Err(ControlFlow::Error(msg)),
                    };
                    if let Some(b) = branch {
                        s.push_scope();
                        let res = eval_block_checking_failures_after_inconclusive(s, b);
                        s.pop_scope();
                        match res {
                            Ok(()) => {}
                            Err(ControlFlow::Inconclusive(msg)) => {
                                if first_inconclusive.is_none() {
                                    first_inconclusive = Some(msg);
                                }
                            }
                            Err(other) => return Err(other),
                        }
                    }
                    continue;
                }
                Err(ControlFlow::Inconclusive(msg)) => {
                    if first_inconclusive.is_none() {
                        first_inconclusive = Some(msg);
                    }
                    continue;
                }
                Err(other) => return Err(other),
            }
        }
        match s.eval_stmt_cf(&st.node) {
            Ok(_) => {}
            Err(ControlFlow::Inconclusive(msg)) => {
                if first_inconclusive.is_none() {
                    first_inconclusive = Some(msg);
                }
            }
            Err(ControlFlow::Return(_)) => break,
            Err(other) => return Err(other),
        }
    }
    if let Some(msg) = first_inconclusive {
        Err(ControlFlow::Inconclusive(msg))
    } else {
        Ok(())
    }
}

pub(super) fn refine_inconclusive_test_outcomes(
    ast: &proofoven_syntax::SourceFile,
    opts: &proofoven_eval::EvalOptions,
    outcomes: &mut [proofoven_eval::TestOutcome],
) {
    if !outcomes.iter().any(|o| !o.passed && o.inconclusive) {
        return;
    }
    let mut base = proofoven_eval::EvalSession::new(opts.clone());
    if base.load_file(ast).is_err() {
        return;
    }
    let defs = base.tests.clone();
    for (idx, td) in defs.iter().enumerate() {
        let Some(outcome) = outcomes.get_mut(idx) else {
            break;
        };
        if outcome.passed || !outcome.inconclusive || outcome.name != td.name {
            continue;
        }
        let seed = opts
            .seed
            .wrapping_add((idx as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let mut s = base.fork_with_seed(seed);
        if !td.is_property {
            s.reset_for_trial(seed);
            s.push_scope();
            let res = eval_block_checking_failures_after_inconclusive(&mut s, &td.body);
            s.pop_scope();
            if let Err(cf) = res
                && !matches!(cf, proofoven_eval::eval::ControlFlow::Inconclusive(_))
            {
                let prev_inconc = outcome.error.clone();
                let fail_msg = cf.into_error_string();
                outcome.inconclusive = false;
                outcome.passed = false;
                outcome.error = Some(match prev_inconc {
                    Some(inc) => format!("{fail_msg} (after {inc})"),
                    None => fail_msg,
                });
            }
        } else {
            s.suppress_logs = true;
            for t in 0..td.trials {
                let trial_seed =
                    seed.wrapping_add((t as u64).wrapping_mul(0xBF58_476D_1CE4_E5B9));
                s.reset_for_trial(trial_seed);
                s.push_scope();
                let res = eval_block_checking_failures_after_inconclusive(&mut s, &td.body);
                s.pop_scope();
                if let Err(cf) = res
                    && !matches!(cf, proofoven_eval::eval::ControlFlow::Inconclusive(_))
                {
                    let prev_inconc = outcome.error.clone();
                    let fail_msg = cf.into_error_string();
                    outcome.inconclusive = false;
                    outcome.passed = false;
                    outcome.trials = t + 1;
                    outcome.error = Some(match prev_inconc {
                        Some(inc) => format!("{fail_msg} (after {inc})"),
                        None => fail_msg,
                    });
                    break;
                }
            }
        }
    }
}

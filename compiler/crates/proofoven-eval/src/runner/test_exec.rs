use super::scheme_auto::run_scheme_auto_properties;
use crate::eval::{ControlFlow, EvalSession, TestDef};
use crate::value::{EvalOptions, TestOutcome, Value};
use proofoven_syntax::SourceFile;
use std::collections::VecDeque;
use web_time::Instant;

pub fn execute_tests(ast: &SourceFile, opts: EvalOptions) -> Result<Vec<TestOutcome>, String> {
    let mut base = EvalSession::new(opts.clone());
    base.load_file(ast)?;
    let defs = base.tests.clone();
    let mut outcomes = Vec::with_capacity(defs.len());
    for (idx, td) in defs.iter().enumerate() {
        let seed = opts
            .seed
            .wrapping_add((idx as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        outcomes.push(run_single_test(&base, td, seed));
    }
    let (auto_outcomes, untestable_notes) = run_scheme_auto_properties(&base, ast, &opts);
    outcomes.extend(auto_outcomes);
    for note in untestable_notes {
        let name = extract_untestable_scheme_name(&note)
            .map(|s| format!("{s}: auto-correctness (untestable)"))
            .unwrap_or_else(|| "auto-correctness (untestable)".to_string());
        outcomes.push(TestOutcome {
            name,
            is_property: true,
            trials: 0,
            passed: false,
            inconclusive: true,
            error: Some(note),
            shrunk_counterexample: None,
            duration_ms: 0.0,
            prints: Vec::new(),
            logs: Vec::new(),
        });
    }
    Ok(outcomes)
}

fn extract_untestable_scheme_name(note: &str) -> Option<&str> {
    note.split_once("scheme `")
        .and_then(|(_, rest)| rest.split_once('`'))
        .map(|(name, _)| name)
}

/// Execute auto-generated scheme correctness properties for all testable schemes in `ast`
/// (Spec 13 Step 3, §6.1–6.3; Spec 14 G04/G05/G10/EVL-07/TOOL-01).
///
/// Returns `(outcomes, untestable_notes)` where `untestable_notes` carries
/// `W_SCHEME_ROUNDTRIP_UNTESTABLE` diagnostic messages for skipped schemes.
pub fn execute_scheme_auto_properties(
    ast: &SourceFile,
    opts: EvalOptions,
) -> Result<(Vec<TestOutcome>, Vec<String>), String> {
    let mut base = EvalSession::new(opts.clone());
    base.load_file(ast)?;
    Ok(run_scheme_auto_properties(&base, ast, &opts))
}

fn run_single_test(base: &EvalSession, td: &TestDef, seed: u64) -> TestOutcome {
    let start = Instant::now();
    let mut s = base.fork_with_seed(seed);
    let snap = base.snapshot_trial_state();
    let replay_hint = opts_replay_label(base);
    if !td.is_property {
        s.restore_trial_state(seed, &snap);
        s.push_scope();
        let res = s.eval_block_cf(&td.body);
        s.pop_scope();
        let duration_ms = start.elapsed().as_secs_f64() * 1000.0;
        return match res {
            Ok(_) => TestOutcome {
                name: td.name.clone(),
                is_property: false,
                trials: 1,
                passed: true,
                inconclusive: false,
                error: None,
                shrunk_counterexample: None,
                duration_ms,
                prints: s.prints,
                logs: s.logs,
            },
            Err(cf) => {
                let inconclusive = matches!(cf, ControlFlow::Inconclusive(_));
                let mut err_msg = cf.into_error_string();
                if let Some(ref hint) = replay_hint {
                    err_msg = format!("{err_msg} ({hint})");
                }
                TestOutcome {
                    name: td.name.clone(),
                    is_property: false,
                    trials: 1,
                    passed: false,
                    inconclusive,
                    error: Some(err_msg),
                    shrunk_counterexample: replay_hint.clone(),
                    duration_ms,
                    prints: s.prints,
                    logs: s.logs,
                }
            }
        };
    }

    // Property test: reuse the single EvalSession across trials while cleanly restoring
    // root-scope globals, RO tables, and functionality state (AUD-EVL-30, DS:EXT-GW5-150).
    s.suppress_logs = true;
    let mut passed_trials = 0usize;
    for t in 0..td.trials {
        let trial_seed = seed.wrapping_add((t as u64).wrapping_mul(0xBF58_476D_1CE4_E5B9));
        s.restore_trial_state(trial_seed, &snap);
        s.sample_log = Some(Vec::new());
        s.push_scope();
        let res = s.eval_block_cf(&td.body);
        s.pop_scope();
        if let Err(cf) = res {
            let inconclusive = matches!(cf, ControlFlow::Inconclusive(_));
            let err_msg = cf.into_error_string();
            if inconclusive {
                let _ = s.sample_log.take();
                return TestOutcome {
                    name: td.name.clone(),
                    is_property: true,
                    trials: t + 1,
                    passed: false,
                    inconclusive: true,
                    error: Some(err_msg),
                    shrunk_counterexample: None,
                    duration_ms: start.elapsed().as_secs_f64() * 1000.0,
                    prints: Vec::new(),
                    logs: Vec::new(),
                };
            }
            let orig_samples = s.sample_log.take().unwrap_or_default();
            let shrunk = shrink_counterexample(base, &snap, td, trial_seed, &orig_samples);
            let final_err = match &replay_hint {
                Some(hint) => format!("{err_msg} ({hint})"),
                None => err_msg,
            };
            let final_shrunk = match &replay_hint {
                Some(hint) => format!("{hint} | {shrunk}"),
                None => shrunk,
            };
            return TestOutcome {
                name: td.name.clone(),
                is_property: true,
                trials: t + 1,
                passed: false,
                inconclusive: false,
                error: Some(final_err),
                shrunk_counterexample: Some(final_shrunk),
                duration_ms: start.elapsed().as_secs_f64() * 1000.0,
                prints: Vec::new(),
                logs: Vec::new(),
            };
        }
        passed_trials += 1;
    }

    TestOutcome {
        name: td.name.clone(),
        is_property: true,
        trials: passed_trials,
        passed: true,
        inconclusive: false,
        error: None,
        shrunk_counterexample: None,
        duration_ms: start.elapsed().as_secs_f64() * 1000.0,
        prints: Vec::new(),
        logs: Vec::new(),
    }
}

fn shrink_candidates(v: &Value) -> Vec<Value> {
    match v {
        Value::Byte(b) => {
            if *b == 0 {
                Vec::new()
            } else {
                vec![Value::Byte(0), Value::Byte(b / 2), Value::Byte(b - 1)]
            }
        }
        Value::Int(n) => {
            if *n == 0 {
                Vec::new()
            } else if *n > 0 {
                vec![Value::Int(0), Value::Int(n / 2), Value::Int(n - 1)]
            } else {
                vec![Value::Int(0), Value::Int(-n), Value::Int(n / 2)]
            }
        }
        Value::List(xs) => {
            let mut out = Vec::new();
            if !xs.is_empty() {
                out.push(Value::List(Vec::new()));
                out.push(Value::List(xs[..xs.len() / 2].to_vec()));
                if xs.len() > 1 {
                    out.push(Value::List(xs[..xs.len() - 1].to_vec()));
                }
            }
            out
        }
        Value::Bytes(bs) => {
            if bs.iter().all(|b| *b == 0) {
                Vec::new()
            } else {
                let mut zeroed = vec![0u8; bs.len()];
                let mut out = vec![Value::Bytes(zeroed.clone())];
                zeroed = bs.clone();
                if let Some(last) = zeroed.iter_mut().rev().find(|b| **b != 0) {
                    *last = 0;
                    out.push(Value::Bytes(zeroed));
                }
                out
            }
        }
        _ => Vec::new(),
    }
}

/// AUD-TEST-2: Emit exact replayable `--seed-bytes <hex>` whenever OS entropy is active.
fn opts_replay_label(session: &EvalSession) -> Option<String> {
    if session.opts.seed_bytes.is_some() {
        Some(session.opts.replay_seed_flag())
    } else {
        None
    }
}

fn shrink_counterexample(
    base: &EvalSession,
    snap: &crate::eval::TrialSnapshot,
    td: &TestDef,
    trial_seed: u64,
    samples: &[Value],
) -> String {
    let mut best = samples.to_vec();
    let mut s = base.fork_with_seed(trial_seed);
    for _round in 0..32 {
        let mut improved = false;
        for i in 0..best.len() {
            for cand in shrink_candidates(&best[i]) {
                let mut trial_samples = best.clone();
                trial_samples[i] = cand;
                s.restore_trial_state(trial_seed, snap);
                s.sample_replay = Some(VecDeque::from(trial_samples.clone()));
                s.push_scope();
                let res = s.eval_block_cf(&td.body);
                s.pop_scope();
                if res.is_err() {
                    best = trial_samples;
                    improved = true;
                    break;
                }
            }
            if improved {
                break;
            }
        }
        if !improved {
            break;
        }
    }
    let parts: Vec<String> = best.iter().map(|v| v.to_display_string()).collect();
    format!("[{}]", parts.join(", "))
}

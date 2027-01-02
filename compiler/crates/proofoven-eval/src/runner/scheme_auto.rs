use super::probe_common::run_scheme_negative_probes;
use super::scheme_helpers::format_bound_trace;
use super::scheme_precheck::precheck_scheme_testability;
use super::scheme_trial::run_scheme_trial;
use crate::eval::EvalSession;
use crate::value::{EvalOptions, TestOutcome, Value};
use proofoven_ir::schemes::{analyze_all_schemes, SchemeInfo, SchemeKind};
use proofoven_syntax::SourceFile;
use web_time::Instant;

// ===========================================================================
// Auto-Generated Scheme Correctness Properties (Spec 13 Step 3, §6.1–6.3)
// ===========================================================================

pub(super) fn run_scheme_auto_properties(
    base: &EvalSession,
    ast: &SourceFile,
    opts: &EvalOptions,
) -> (Vec<TestOutcome>, Vec<String>) {
    // Auto-generated scheme methods may be stdlib `.oven` declarations that rely on the
    // Layer-0 internal helper builtins (`__l0_*`) injected into normal stdlib module sessions.
    // Use a dedicated fork so explicit user tests never see these internal helpers.
    let mut auto_base = base.fork_with_seed(base.opts.seed);
    auto_base.using_stack = base.using_stack.clone();
    crate::stdlib::self_hosted::inject_l0_helpers(&mut auto_base);
    let schemes = analyze_all_schemes(ast);
    let mut outcomes = Vec::new();
    let mut untestable_notes = Vec::new();

    for (s_idx, scheme) in schemes.iter().enumerate() {
        let Some(kind) = scheme.effective_kind else {
            continue;
        };
        if scheme.no_auto_test {
            continue;
        }
        // Skip schemes with blocking static contract errors.
        if scheme.contract_diags.iter().any(|d| d.is_error) {
            continue;
        }
        let scheme_seed = opts
            .seed
            .wrapping_add(((s_idx as u64) + 1).wrapping_mul(0x517C_C1B7_2722_0A95));
        match run_single_scheme_auto_property(&auto_base, scheme, kind, opts, scheme_seed) {
            SchemeAutoResult::Outcome(outcome) => outcomes.push(outcome),
            SchemeAutoResult::SkipUntestable(note) => untestable_notes.push(note),
            SchemeAutoResult::SkipSilent => {}
        }
    }

    (outcomes, untestable_notes)
}

pub(super) enum SchemeAutoResult {
    Outcome(TestOutcome),
    SkipUntestable(String),
    SkipSilent,
}


fn run_single_scheme_auto_property(
    base: &EvalSession,
    scheme: &SchemeInfo,
    kind: SchemeKind,
    opts: &EvalOptions,
    scheme_seed: u64,
) -> SchemeAutoResult {
    let Some(roles) = scheme.roles.as_ref() else {
        return SchemeAutoResult::SkipUntestable(format!(
            "W_SCHEME_ROUNDTRIP_UNTESTABLE: scheme `{}` ({kind}) has unresolved parameter roles",
            scheme.qualified_name
        ));
    };

    // Check required partner methods exist, are non-alias (skip `decrypt = encrypt^-1` etc.),
    // are callable in `base`, and have sampleable input parameter types.
    let precheck = precheck_scheme_testability(base, scheme, kind, roles);
    if let Err(skip_res) = precheck {
        return skip_res;
    }

    // Precedence (TOOL-01): @auto_test(trials) > kitchen.exec.property_trials > default 256
    let trials = scheme
        .auto_test_trials
        .or(opts.default_property_trials)
        .unwrap_or(256)
        .max(1);

    let prop_name = format!("{}: {} correctness (auto)", scheme.qualified_name, kind.name());
    let delta_opt = match validate_correctness_delta(scheme) {
        Ok(d) => d,
        Err(reason) => {
            return SchemeAutoResult::Outcome(TestOutcome {
                name: prop_name,
                is_property: true,
                trials: 0,
                passed: false,
                inconclusive: false,
                error: Some(format!(
                    "E_ATTR_INVALID_ARG: {} has invalid @correctness(delta): {reason}",
                    scheme.qualified_name
                )),
                shrunk_counterexample: None,
                duration_ms: 0.0,
                prints: Vec::new(),
                logs: Vec::new(),
            });
        }
    };

    let start = Instant::now();
    let mut session = base.fork_with_seed(scheme_seed);
    let snap = base.snapshot_trial_state();
    let seed_bytes_hint = opts.seed_bytes_hex().map(|h| format!(" --seed-bytes {h}")).unwrap_or_default();
    session.suppress_logs = true;

    let mut failures = 0usize;
    let mut first_failure: Option<(usize, u64, String, String)> = None;

    for t in 0..trials {
        let trial_seed = scheme_seed.wrapping_add((t as u64).wrapping_mul(0xBF58_476D_1CE4_E5B9));
        session.restore_trial_state(trial_seed, &snap);

        let mut trace_vars: Vec<(String, Value)> = Vec::new();
        let trial_res = run_scheme_trial(&mut session, scheme, kind, roles, &mut trace_vars);

        if let Err(reason) = trial_res {
            let bound = format_bound_trace(&trace_vars);
            if delta_opt.is_none() {
                let err_msg = format!(
                    "E_SCHEME_ROUNDTRIP_FAILED: {} round-trip check failed on trial {} (--seed 0x{trial_seed:016x}{seed_bytes_hint}): {reason} | {bound}",
                    scheme.qualified_name,
                    t + 1
                );
                return SchemeAutoResult::Outcome(TestOutcome {
                    name: prop_name,
                    is_property: true,
                    trials: t + 1,
                    passed: false,
                    inconclusive: false,
                    error: Some(err_msg),
                    shrunk_counterexample: Some(format!("--seed 0x{trial_seed:016x}{seed_bytes_hint} | {bound}")),
                    duration_ms: start.elapsed().as_secs_f64() * 1000.0,
                    prints: Vec::new(),
                    logs: Vec::new(),
                });
            }
            failures += 1;
            if first_failure.is_none() {
                first_failure = Some((t + 1, trial_seed, reason, bound));
            }
        }
    }

    let mut prints = Vec::new();
    if let Some(delta) = delta_opt {
        let n = trials as f64;
        let rate = (failures as f64) / n;
        let (rejected, p_value) = correctness_delta_rejected(failures, trials, delta);
        if rejected {
            let (first_t, first_seed, first_reason, first_bound) = first_failure
                .unwrap_or_else(|| (1, scheme_seed, "failure rate exceeded".to_string(), String::new()));
            let detail = if failures == trials {
                format!("all {failures}/{trials} trials failed")
            } else if delta == 0.0 {
                format!("observed {failures}/{trials} failure(s) against delta = 0")
            } else {
                format!("exact one-sided binomial p = {p_value:.4e} < 0.05")
            };
            let err_msg = format!(
                "E_SCHEME_ROUNDTRIP_FAILED: {} empirical failure rate {:.4} ({failures}/{trials}) violates @correctness(delta = {:.6}) ({detail}); first failure on trial {first_t} (--seed 0x{first_seed:016x}{seed_bytes_hint}): {first_reason} | {first_bound}",
                scheme.qualified_name, rate, delta
            );
            return SchemeAutoResult::Outcome(TestOutcome {
                name: prop_name,
                is_property: true,
                trials,
                passed: false,
                inconclusive: false,
                error: Some(err_msg),
                shrunk_counterexample: Some(format!("--seed 0x{first_seed:016x}{seed_bytes_hint} | {first_bound}")),
                duration_ms: start.elapsed().as_secs_f64() * 1000.0,
                prints: Vec::new(),
                logs: Vec::new(),
            });
        }
        if delta < 1e-6 && failures == 0 {
            prints.push(format!(
                "0 failures observed in {trials} trials (delta = {delta:.3e} not empirically measured at tiny scale)"
            ));
        } else if failures > 0 {
            prints.push(format!(
                "{failures}/{trials} failures ({rate:.4}) consistent with @correctness(delta = {delta:.6}) (exact one-sided binomial p = {p_value:.4})"
            ));
        }
    }

    // Run negative / forgery / tampering / collision / key-independence probes across all
    // cryptographic scheme kinds so broken schemes (e.g., AAD-ignoring AEAD, always-true MAC/Sig,
    // key-independent SymEnc/PKE/KEM, constant Hash) fail auto-properties alongside round-trip.
    let neg_seed = scheme_seed ^ 0xA24B_AED4_963E_E407;
    session.restore_trial_state(neg_seed, &snap);
    if let Err((fail_seed, reason, trace_vars)) = run_scheme_negative_probes(
        &mut session,
        scheme,
        kind,
        roles,
        delta_opt.is_some(),
        neg_seed,
    ) {
        let bound = format_bound_trace(&trace_vars);
        let err_msg = format!(
            "E_SCHEME_ROUNDTRIP_FAILED: {} negative security probe failed (--seed 0x{fail_seed:016x}{seed_bytes_hint}): {reason} | {bound}",
            scheme.qualified_name
        );
        return SchemeAutoResult::Outcome(TestOutcome {
            name: prop_name,
            is_property: true,
            trials,
            passed: false,
            inconclusive: false,
            error: Some(err_msg),
            shrunk_counterexample: Some(format!("--seed 0x{fail_seed:016x}{seed_bytes_hint} | {bound}")),
            duration_ms: start.elapsed().as_secs_f64() * 1000.0,
            prints: Vec::new(),
            logs: Vec::new(),
        });
    }

    let duration_ms = start.elapsed().as_secs_f64() * 1000.0;
    SchemeAutoResult::Outcome(TestOutcome {
        name: prop_name,
        is_property: true,
        trials,
        passed: true,
        inconclusive: false,
        error: None,
        shrunk_counterexample: None,
        duration_ms,
        prints,
        logs: Vec::new(),
    })
}

/// Exact log binomial coefficient `ln C(n, k)` computed without overflow.
fn log_binom(n: usize, k: usize) -> f64 {
    let m = k.min(n - k);
    let mut acc = 0.0f64;
    for j in 0..m {
        acc += ((n - j) as f64).ln() - ((j + 1) as f64).ln();
    }
    acc
}

/// Exact one-sided binomial upper-tail p-value `P(Bin(n, p) >= k)`.
fn binomial_upper_tail_p_value(n: usize, k: usize, p: f64) -> f64 {
    if k == 0 {
        return 1.0;
    }
    if k > n {
        return 0.0;
    }
    if p <= 0.0 {
        return 0.0;
    }
    if p >= 1.0 {
        return 1.0;
    }
    let ln_p = p.ln();
    let ln_q = (1.0 - p).ln();
    let mode_bound = ((n as f64) + 1.0) * p;
    if (k as f64) >= mode_bound {
        let log_start = log_binom(n, k) + (k as f64) * ln_p + ((n - k) as f64) * ln_q;
        let mut log_pmf = log_start;
        let mut scaled_sum = 1.0f64;
        for i in k..n {
            log_pmf += ((n - i) as f64).ln() - ((i + 1) as f64).ln() + ln_p - ln_q;
            let diff = log_pmf - log_start;
            if diff < -60.0 {
                break;
            }
            scaled_sum += diff.exp();
        }
        (log_start + scaled_sum.ln()).exp().clamp(0.0, 1.0)
    } else {
        let start = k - 1;
        let log_start = log_binom(n, start) + (start as f64) * ln_p + ((n - start) as f64) * ln_q;
        let mut log_pmf = log_start;
        let mut scaled_sum = 1.0f64;
        for i in (1..=start).rev() {
            log_pmf += (i as f64).ln() - ((n - i + 1) as f64).ln() + ln_q - ln_p;
            let diff = log_pmf - log_start;
            if diff < -60.0 {
                break;
            }
            scaled_sum += diff.exp();
        }
        let lower = (log_start + scaled_sum.ln()).exp().clamp(0.0, 1.0);
        (1.0 - lower).clamp(0.0, 1.0)
    }
}

/// Single exact statistical invariant for `@correctness(delta)` empirical checks:
/// - `failures == trials` (for any `trials >= 1`) ALWAYS fails (no small-sample loophole).
/// - `delta == 0.0` fails on any failure (`failures > 0`).
/// - Otherwise fails when the exact one-sided binomial test rejects `H0: p <= delta` at `alpha = 0.05`.
pub(super) fn correctness_delta_rejected(failures: usize, trials: usize, delta: f64) -> (bool, f64) {
    if trials == 0 || failures == 0 {
        return (false, 1.0);
    }
    let p_value = binomial_upper_tail_p_value(trials, failures, delta);
    let rejected = failures == trials || delta == 0.0 || p_value < 0.05;
    (rejected, p_value)
}

/// Strictly validate `@correctness(delta = ...)` as a finite probability in `[0.0, 1.0)`.
/// Never clamps values `>= 1.0` to `1.0`.
fn validate_correctness_delta(scheme: &SchemeInfo) -> Result<Option<f64>, String> {
    let Some((num_str, den_str)) = scheme.correctness_delta.as_ref() else {
        return Ok(None);
    };
    if num_str.starts_with('-') {
        return Err(format!(
            "delta = {num_str}/{den_str} is negative; failure probability delta must satisfy 0 <= delta < 1"
        ));
    }
    let Some(val) = scheme.correctness_delta_f64() else {
        return Err(format!(
            "delta = {num_str}/{den_str} is not a valid finite probability in [0, 1)"
        ));
    };
    if !val.is_finite() || val < 0.0 || val >= 1.0 {
        return Err(format!(
            "delta = {val} ({num_str}/{den_str}) is out of range; failure probability delta must satisfy 0 <= delta < 1"
        ));
    }
    // Exact integer ratio check so huge rationals >= 1 never slip past f64 rounding.
    if !num_str.contains('.')
        && !num_str.contains('e')
        && !num_str.contains('E')
        && is_decimal_ratio_ge_one(num_str, den_str)
    {
        return Err(format!(
            "delta = {num_str}/{den_str} is >= 1; failure probability delta must satisfy 0 <= delta < 1"
        ));
    }
    Ok(Some(val))
}

fn is_decimal_ratio_ge_one(num_str: &str, den_str: &str) -> bool {
    let n = num_str.trim_start_matches('0');
    let d = den_str.trim_start_matches('0');
    if d.is_empty() {
        return true;
    }
    if n.is_empty() {
        return false;
    }
    n.len() > d.len() || (n.len() == d.len() && n >= d)
}

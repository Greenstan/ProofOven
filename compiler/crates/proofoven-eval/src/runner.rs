use crate::eval::{BenchDef, EvalSession, TestDef, ControlFlow};
use crate::stdlib::{self, dist};
use crate::value::{BenchOutcome, EvalOptions, SweepReport, TestOutcome, Value};
use num_bigint::{BigInt, Sign};
use proofoven_ir::bigo::{MAX_BIGO_INPUT_VALUE, MAX_VARY_SPAN};
use proofoven_ir::schemes::{
    analyze_all_schemes, InferredRoles, SchemeInfo, SchemeKind, SchemeMethodInfo,
};
use proofoven_ir::type_canon::{CanonType, ModSpec};
use proofoven_syntax::{CallArg, Expr, SourceFile, Spanned, Stmt};
use rand::{Rng, RngCore};
#[cfg(feature = "parallel")]
use rayon::prelude::*;
use std::collections::{BTreeMap, VecDeque};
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
    if !td.is_property {
        s.reset_for_trial(seed);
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
                TestOutcome {
                    name: td.name.clone(),
                    is_property: false,
                    trials: 1,
                    passed: false,
                    inconclusive,
                    error: Some(cf.into_error_string()),
                    shrunk_counterexample: None,
                    duration_ms,
                    prints: s.prints,
                    logs: s.logs,
                }
            }
        };
    }

    // Property test: reuse the single EvalSession across trials (zero stdlib re-cloning!)
    s.suppress_logs = true;
    let mut passed_trials = 0usize;
    for t in 0..td.trials {
        let trial_seed = seed.wrapping_add((t as u64).wrapping_mul(0xBF58_476D_1CE4_E5B9));
        s.reset_for_trial(trial_seed);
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
            let shrunk = shrink_counterexample(base, td, trial_seed, &orig_samples);
            return TestOutcome {
                name: td.name.clone(),
                is_property: true,
                trials: t + 1,
                passed: false,
                inconclusive: false,
                error: Some(err_msg),
                shrunk_counterexample: Some(shrunk),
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

fn shrink_counterexample(
    base: &EvalSession,
    td: &TestDef,
    trial_seed: u64,
    samples: &[Value],
) -> String {
    let mut best = samples.to_vec();
    let mut s = base.fork_with_seed(trial_seed);
    for _round in 0..8 {
        let mut improved = false;
        for i in 0..best.len() {
            for cand in shrink_candidates(&best[i]) {
                let mut trial_samples = best.clone();
                trial_samples[i] = cand;
                s.reset_for_trial(trial_seed);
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

// ===========================================================================
// Auto-Generated Scheme Correctness Properties (Spec 13 Step 3, §6.1–6.3)
// ===========================================================================

fn run_scheme_auto_properties(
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

enum SchemeAutoResult {
    Outcome(TestOutcome),
    SkipUntestable(String),
    SkipSilent,
}

fn find_method_by_role<'a>(
    scheme: &'a SchemeInfo,
    role: &str,
) -> Option<&'a SchemeMethodInfo> {
    scheme
        .methods
        .iter()
        .find(|m| m.role_key.as_deref() == Some(role))
}

fn resolve_symbolic_modulus(sym: &str, session: &EvalSession) -> Option<BigInt> {
    match session.lookup_var(sym)? {
        Value::Int(k) if k > 0 => Some(BigInt::from(k)),
        Value::BigInt(b) if b > BigInt::from(0) => Some(b),
        _ => None,
    }
}

fn can_sample_canon_type(ty: &CanonType, session: &EvalSession) -> bool {
    match ty {
        CanonType::Int
        | CanonType::Nat
        | CanonType::Bool
        | CanonType::Byte
        | CanonType::Bytes
        | CanonType::Str
        | CanonType::Unit
        | CanonType::Bits(None)
        | CanonType::Word(None) => true,
        CanonType::Bits(Some(w)) | CanonType::Word(Some(w)) => *w > 0 && *w <= 65_536,
        CanonType::ZMod(ModSpec::Const(n)) | CanonType::Field(ModSpec::Const(n)) => *n > 0,
        CanonType::ZMod(ModSpec::Symbolic(sym)) | CanonType::Field(ModSpec::Symbolic(sym)) => {
            resolve_symbolic_modulus(sym, session).is_some()
        }
        CanonType::Array(elem, Some(len)) => *len <= 4096 && can_sample_canon_type(elem, session),
        CanonType::Array(elem, None) => can_sample_canon_type(elem, session),
        CanonType::Tuple(elems) => elems.iter().all(|e| can_sample_canon_type(e, session)),
        _ => false,
    }
}

fn sample_canon_type(ty: &CanonType, session: &mut EvalSession) -> Result<Value, String> {
    match ty {
        CanonType::ZMod(ModSpec::Const(n)) | CanonType::Field(ModSpec::Const(n)) => {
            if *n == 0 {
                return Err("cannot sample from modulus 0".to_string());
            }
            let modulus = BigInt::from(*n);
            let val = dist::sample_bigint_below(&modulus, session);
            Ok(Value::ModInt { val, modulus })
        }
        CanonType::ZMod(ModSpec::Symbolic(sym)) | CanonType::Field(ModSpec::Symbolic(sym)) => {
            let modulus = resolve_symbolic_modulus(sym, session)
                .ok_or_else(|| format!("uninstantiated symbolic modulus `{sym}`"))?;
            let val = dist::sample_bigint_below(&modulus, session);
            Ok(Value::ModInt { val, modulus })
        }
        CanonType::Byte | CanonType::Bits(Some(8)) => Ok(Value::Byte(session.rng.r#gen::<u8>())),
        CanonType::Bits(Some(w)) => {
            let bits = *w as usize;
            let nbytes = (bits + 7) / 8;
            let mut buf = vec![0u8; nbytes];
            session.rng.fill_bytes(&mut buf);
            let rem = bits % 8;
            if rem != 0 && !buf.is_empty() {
                buf[0] &= (1u8 << rem) - 1;
            }
            Ok(Value::Bytes(buf))
        }
        CanonType::Bits(None) => {
            let mut buf = vec![0u8; 16];
            session.rng.fill_bytes(&mut buf);
            Ok(Value::Bytes(buf))
        }
        CanonType::Word(Some(w)) => {
            let bits = *w as usize;
            let nbytes = (bits + 7) / 8;
            let mut buf = vec![0u8; nbytes];
            session.rng.fill_bytes(&mut buf);
            let rem = bits % 8;
            if rem != 0 && !buf.is_empty() {
                buf[0] &= (1u8 << rem) - 1;
            }
            Ok(stdlib::bigint_to_value(BigInt::from_bytes_be(
                Sign::Plus,
                &buf,
            )))
        }
        CanonType::Word(None) => Ok(Value::Int(session.rng.next_u64() as i128)),
        CanonType::Bytes => {
            let len = (dist::sample_u32_below(32, session) as usize) + 1;
            let mut buf = vec![0u8; len];
            session.rng.fill_bytes(&mut buf);
            Ok(Value::Bytes(buf))
        }
        CanonType::Array(elem, Some(len)) if elem.is_byte_like() => {
            // Uniform sampling of `Byte[n]` produces the same `Value::Bytes`
            // representation returned by stdlib byte-slice primitives, avoiding
            // false-positive List-vs-Bytes auto-correctness mismatches.
            let n = *len as usize;
            let mut buf = vec![0u8; n];
            session.rng.fill_bytes(&mut buf);
            Ok(Value::Bytes(buf))
        }
        CanonType::Array(elem, Some(len)) => {
            let n = *len as usize;
            // Byte[n] values are represented as Value::Bytes so they match
            // stdlib byte-slice primitives (e.g. AES128.decrypt -> Bytes).
            if elem.is_byte_like() {
                let mut buf = vec![0u8; n];
                session.rng.fill_bytes(&mut buf);
                return Ok(Value::Bytes(buf));
            }
            let mut out = Vec::with_capacity(n);
            for _ in 0..n {
                out.push(sample_canon_type(elem, session)?);
            }
            Ok(Value::List(out))
        }
        CanonType::Array(elem, None) => {
            let n = (dist::sample_u32_below(16, session) as usize) + 1;
            if elem.is_byte_like() {
                let mut buf = vec![0u8; n];
                session.rng.fill_bytes(&mut buf);
                return Ok(Value::Bytes(buf));
            }
            let mut out = Vec::with_capacity(n);
            for _ in 0..n {
                out.push(sample_canon_type(elem, session)?);
            }
            Ok(Value::List(out))
        }
        CanonType::Bool => Ok(Value::Bool(session.rng.r#gen::<bool>())),
        // Keep generated Int/Nat samples within the common small-domain decrypt
        // bound (256) used by stdlib schemes such as ElGamal.
        CanonType::Nat | CanonType::Int => Ok(Value::Int((session.rng.next_u64() % 256) as i128)),
        CanonType::Str => {
            let n = (dist::sample_u32_below(16, session) as usize) + 1;
            let mut s = String::with_capacity(n);
            for _ in 0..n {
                let ch = (b'a' + dist::sample_u32_below(26, session) as u8) as char;
                s.push(ch);
            }
            Ok(Value::Str(s))
        }
        CanonType::Tuple(elems) => {
            let mut out = Vec::with_capacity(elems.len());
            for elem in elems {
                out.push(sample_canon_type(elem, session)?);
            }
            Ok(Value::Tuple(out))
        }
        CanonType::Unit => Ok(Value::Unit),
        other => Err(format!("cannot sample from abstract/untyped domain `{other}`")),
    }
}

fn check_params_sampleable(
    scheme: &SchemeInfo,
    method: &SchemeMethodInfo,
    skip_names: &[&str],
    session: &EvalSession,
) -> Result<(), String> {
    for p in &method.params {
        if p.has_default || skip_names.contains(&p.name.as_str()) {
            continue;
        }
        if !can_sample_canon_type(&p.canon_ty, session) {
            return Err(format!(
                "W_SCHEME_ROUNDTRIP_UNTESTABLE: scheme `{}` method `{}` parameter `{}: {}` has untyped or abstract domain (skipped auto-correctness check)",
                scheme.qualified_name, method.name, p.name, p.canon_ty
            ));
        }
    }
    Ok(())
}

fn sample_missing_params(
    method: &SchemeMethodInfo,
    bindings: &mut BTreeMap<String, Value>,
    trace_vars: &mut Vec<(String, Value)>,
    session: &mut EvalSession,
) -> Result<(), String> {
    for p in &method.params {
        if p.has_default || bindings.contains_key(&p.name) {
            continue;
        }
        let val = sample_canon_type(&p.canon_ty, session)?;
        bindings.insert(p.name.clone(), val.clone());
        trace_vars.push((p.name.clone(), val));
    }
    Ok(())
}

fn build_method_args(
    method: &SchemeMethodInfo,
    bindings: &BTreeMap<String, Value>,
) -> Result<Vec<Value>, String> {
    let last_needed = method
        .params
        .iter()
        .rposition(|p| !p.has_default || bindings.contains_key(&p.name));
    let Some(last_idx) = last_needed else {
        return Ok(Vec::new());
    };
    let mut args = Vec::with_capacity(last_idx + 1);
    for p in &method.params[..=last_idx] {
        let v = bindings
            .get(&p.name)
            .ok_or_else(|| format!("missing bound argument `{}` for `{}`", p.name, method.name))?;
        args.push(v.clone());
    }
    Ok(args)
}

fn bind_output_into_params(
    out_val: &Value,
    param_names: &[String],
    bindings: &mut BTreeMap<String, Value>,
) -> Result<(), String> {
    if param_names.is_empty() {
        return Err("partner method has no parameter bound for output".to_string());
    }
    if param_names.len() == 1 {
        bindings.insert(param_names[0].clone(), out_val.clone());
        return Ok(());
    }
    match out_val {
        Value::Tuple(elems) if elems.len() == param_names.len() => {
            for (name, elem) in param_names.iter().zip(elems.iter()) {
                bindings.insert(name.clone(), elem.clone());
            }
            Ok(())
        }
        other => Err(format!(
            "expected {}-tuple for destructured parameters ({}), got {} ({})",
            param_names.len(),
            param_names.join(", "),
            other.to_display_string(),
            other.type_name()
        )),
    }
}

fn method_is_callable(
    session: &EvalSession,
    scheme: &SchemeInfo,
    method: &SchemeMethodInfo,
) -> bool {
    let qname = format!("{}.{}", scheme.qualified_name, method.name);
    session.has_callable(&qname)
        || method
            .alias_target
            .as_deref()
            .is_some_and(|t| session.has_callable(t))
}

fn call_scheme_method(
    session: &mut EvalSession,
    scheme: &SchemeInfo,
    method: &SchemeMethodInfo,
    bindings: &BTreeMap<String, Value>,
) -> Result<Value, String> {
    let args = build_method_args(method, bindings)?;
    let qname = format!("{}.{}", scheme.qualified_name, method.name);
    if session.has_callable(&qname) {
        session.call_fn(&qname, args)
    } else if let Some(target) = method.alias_target.as_deref() {
        session.call_fn(target, args)
    } else {
        session.call_fn(&qname, args)
    }
}

fn check_hash_fixed_width(ret_ty: &CanonType, digest: &Value) -> Result<(), String> {
    match ret_ty {
        CanonType::Bits(Some(bits)) => {
            let expected_bytes = ((*bits as usize) + 7) / 8;
            let ok = match digest {
                Value::Byte(_) => *bits == 8,
                Value::Bytes(bs) => bs.len() == expected_bytes,
                Value::List(xs) => xs.len() == expected_bytes,
                _ => false,
            };
            if !ok {
                return Err(format!(
                    "hash output width mismatch: expected {expected_bytes} byte(s) for {ret_ty}, got {} ({})",
                    digest.to_display_string(),
                    digest.type_name()
                ));
            }
            Ok(())
        }
        CanonType::Array(elem, Some(len)) if elem.is_byte_like() => {
            let expected = *len as usize;
            let ok = match digest {
                Value::Bytes(bs) => bs.len() == expected,
                Value::List(xs) => xs.len() == expected,
                _ => false,
            };
            if !ok {
                return Err(format!(
                    "hash output length mismatch: expected {expected} byte(s) for {ret_ty}, got {} ({})",
                    digest.to_display_string(),
                    digest.type_name()
                ));
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

fn collect_verify_aux_params(
    verify: &SchemeMethodInfo,
    excluded: &[&str],
    fallback: Option<&str>,
) -> Vec<String> {
    let mut out: Vec<String> = verify
        .params
        .iter()
        .filter(|p| !p.has_default && !excluded.contains(&p.name.as_str()))
        .map(|p| p.name.clone())
        .collect();
    if out.is_empty() {
        if let Some(fb) = fallback {
            out.push(fb.to_string());
        }
    }
    out
}

fn format_bound_trace(trace_vars: &[(String, Value)]) -> String {
    trace_vars
        .iter()
        .map(|(k, v)| format!("{k} = {}", v.to_display_string()))
        .collect::<Vec<_>>()
        .join(", ")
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
    session.suppress_logs = true;

    let mut failures = 0usize;
    let mut first_failure: Option<(usize, u64, String, String)> = None;

    for t in 0..trials {
        let trial_seed = scheme_seed.wrapping_add((t as u64).wrapping_mul(0xBF58_476D_1CE4_E5B9));
        session.reset_for_trial(trial_seed);

        let mut trace_vars: Vec<(String, Value)> = Vec::new();
        let trial_res = run_scheme_trial(&mut session, scheme, kind, roles, &mut trace_vars);

        if let Err(reason) = trial_res {
            let bound = format_bound_trace(&trace_vars);
            if delta_opt.is_none() {
                let err_msg = format!(
                    "E_SCHEME_ROUNDTRIP_FAILED: {} round-trip check failed on trial {} (--seed 0x{trial_seed:016x}): {reason} | {bound}",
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
                    shrunk_counterexample: Some(format!("--seed 0x{trial_seed:016x} | {bound}")),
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
                "E_SCHEME_ROUNDTRIP_FAILED: {} empirical failure rate {:.4} ({failures}/{trials}) violates @correctness(delta = {:.6}) ({detail}); first failure on trial {first_t} (--seed 0x{first_seed:016x}): {first_reason} | {first_bound}",
                scheme.qualified_name, rate, delta
            );
            return SchemeAutoResult::Outcome(TestOutcome {
                name: prop_name,
                is_property: true,
                trials,
                passed: false,
                inconclusive: false,
                error: Some(err_msg),
                shrunk_counterexample: Some(format!("--seed 0x{first_seed:016x} | {first_bound}")),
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
            "E_SCHEME_ROUNDTRIP_FAILED: {} negative security probe failed (--seed 0x{fail_seed:016x}): {reason} | {bound}",
            scheme.qualified_name
        );
        return SchemeAutoResult::Outcome(TestOutcome {
            name: prop_name,
            is_property: true,
            trials,
            passed: false,
            inconclusive: false,
            error: Some(err_msg),
            shrunk_counterexample: Some(format!("--seed 0x{fail_seed:016x} | {bound}")),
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
fn correctness_delta_rejected(failures: usize, trials: usize, delta: f64) -> (bool, f64) {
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

fn require_callable_method<'a>(
    base: &EvalSession,
    scheme: &'a SchemeInfo,
    role: &str,
) -> Result<&'a SchemeMethodInfo, SchemeAutoResult> {
    let Some(m) = find_method_by_role(scheme, role) else {
        return Err(SchemeAutoResult::SkipSilent);
    };
    if !method_is_callable(base, scheme, m) {
        return Err(SchemeAutoResult::SkipUntestable(format!(
            "W_SCHEME_ROUNDTRIP_UNTESTABLE: scheme `{}` method `{}` is not callable at runtime",
            scheme.qualified_name, m.name
        )));
    }
    Ok(m)
}

fn precheck_scheme_testability(
    base: &EvalSession,
    scheme: &SchemeInfo,
    kind: SchemeKind,
    roles: &InferredRoles,
) -> Result<(), SchemeAutoResult> {
    let map_untestable = |e: String| SchemeAutoResult::SkipUntestable(e);
    match kind {
        SchemeKind::SymEnc | SchemeKind::BlockCipher => {
            let enc = require_callable_method(base, scheme, "encrypt")?;
            let dec = require_callable_method(base, scheme, "decrypt")?;
            if roles.msg.is_none() || (roles.ct.is_empty() && !dec.is_alias) {
                return Err(SchemeAutoResult::SkipUntestable(format!(
                    "W_SCHEME_ROUNDTRIP_UNTESTABLE: scheme `{}` missing msg/ct roles",
                    scheme.qualified_name
                )));
            }
            let kg = find_method_by_role(scheme, "keygen")
                .filter(|m| !m.is_alias && method_is_callable(base, scheme, m));
            let mut skip: Vec<&str> = Vec::new();
            if let Some(kg_m) = kg {
                check_params_sampleable(scheme, kg_m, &[], base).map_err(map_untestable)?;
                if let Some(ref k_name) = roles.key {
                    skip.push(k_name.as_str());
                }
            }
            check_params_sampleable(scheme, enc, &skip, base).map_err(map_untestable)?;
            Ok(())
        }
        SchemeKind::PKE => {
            let kg = require_callable_method(base, scheme, "keygen")?;
            let enc = require_callable_method(base, scheme, "encrypt")?;
            let _dec = require_callable_method(base, scheme, "decrypt")?;
            let (Some(pk_name), Some(_sk_name), Some(_msg_name)) =
                (roles.pk.as_deref(), roles.sk.as_deref(), roles.msg.as_deref())
            else {
                return Err(SchemeAutoResult::SkipUntestable(format!(
                    "W_SCHEME_ROUNDTRIP_UNTESTABLE: scheme `{}` (PKE) missing pk/sk/msg roles",
                    scheme.qualified_name
                )));
            };
            if roles.ct.is_empty() {
                return Err(SchemeAutoResult::SkipUntestable(format!(
                    "W_SCHEME_ROUNDTRIP_UNTESTABLE: scheme `{}` (PKE) missing ct role",
                    scheme.qualified_name
                )));
            }
            check_params_sampleable(scheme, kg, &[], base).map_err(map_untestable)?;
            check_params_sampleable(scheme, enc, &[pk_name], base).map_err(map_untestable)?;
            Ok(())
        }
        SchemeKind::KEM => {
            let kg = require_callable_method(base, scheme, "keygen")?;
            let encaps = require_callable_method(base, scheme, "encapsulate")?;
            let _decaps = require_callable_method(base, scheme, "decapsulate")?;
            let (Some(pk_name), Some(_sk_name)) = (roles.pk.as_deref(), roles.sk.as_deref()) else {
                return Err(SchemeAutoResult::SkipUntestable(format!(
                    "W_SCHEME_ROUNDTRIP_UNTESTABLE: scheme `{}` (KEM) missing pk/sk roles",
                    scheme.qualified_name
                )));
            };
            if roles.ct.is_empty() {
                return Err(SchemeAutoResult::SkipUntestable(format!(
                    "W_SCHEME_ROUNDTRIP_UNTESTABLE: scheme `{}` (KEM) missing ct role",
                    scheme.qualified_name
                )));
            }
            check_params_sampleable(scheme, kg, &[], base).map_err(map_untestable)?;
            check_params_sampleable(scheme, encaps, &[pk_name], base).map_err(map_untestable)?;
            Ok(())
        }
        SchemeKind::Sig => {
            let kg = require_callable_method(base, scheme, "keygen")?;
            let sign = require_callable_method(base, scheme, "sign")?;
            let verify = require_callable_method(base, scheme, "verify")?;
            let (Some(pk_name), Some(sk_name)) = (roles.pk.as_deref(), roles.sk.as_deref()) else {
                return Err(SchemeAutoResult::SkipUntestable(format!(
                    "W_SCHEME_ROUNDTRIP_UNTESTABLE: scheme `{}` (Sig) missing pk/sk roles",
                    scheme.qualified_name
                )));
            };
            let mut excluded: Vec<&str> = vec![pk_name];
            for s in &roles.shared {
                excluded.push(s.as_str());
            }
            if let Some(m) = roles.msg.as_deref() {
                excluded.push(m);
            }
            let sig_params = collect_verify_aux_params(verify, &excluded, roles.sig.as_deref());
            if sig_params.is_empty() {
                return Err(SchemeAutoResult::SkipUntestable(format!(
                    "W_SCHEME_ROUNDTRIP_UNTESTABLE: scheme `{}` (Sig) missing sig parameter in verify",
                    scheme.qualified_name
                )));
            }
            check_params_sampleable(scheme, kg, &[], base).map_err(map_untestable)?;
            check_params_sampleable(scheme, sign, &[sk_name], base).map_err(map_untestable)?;
            Ok(())
        }
        SchemeKind::MAC => {
            let tag_fn = require_callable_method(base, scheme, "tag")?;
            let verify = require_callable_method(base, scheme, "verify")?;
            let kg = find_method_by_role(scheme, "keygen")
                .filter(|m| !m.is_alias && method_is_callable(base, scheme, m));
            let mut skip: Vec<&str> = Vec::new();
            if let Some(kg_m) = kg {
                check_params_sampleable(scheme, kg_m, &[], base).map_err(map_untestable)?;
                if let Some(ref k_name) = roles.key {
                    skip.push(k_name.as_str());
                }
            }
            let mut excluded: Vec<&str> = roles.shared.iter().map(String::as_str).collect();
            if let Some(k) = roles.key.as_deref() {
                excluded.push(k);
            }
            if let Some(m) = roles.msg.as_deref() {
                excluded.push(m);
            }
            let tag_params = collect_verify_aux_params(verify, &excluded, roles.tag.as_deref());
            if tag_params.is_empty() {
                return Err(SchemeAutoResult::SkipUntestable(format!(
                    "W_SCHEME_ROUNDTRIP_UNTESTABLE: scheme `{}` (MAC) missing tag parameter in verify",
                    scheme.qualified_name
                )));
            }
            check_params_sampleable(scheme, tag_fn, &skip, base).map_err(map_untestable)?;
            Ok(())
        }
        SchemeKind::Hash => {
            let hash_fn = require_callable_method(base, scheme, "hash")?;
            check_params_sampleable(scheme, hash_fn, &[], base).map_err(map_untestable)?;
            Ok(())
        }
        SchemeKind::Codec => {
            let enc = require_callable_method(base, scheme, "encode")?;
            let dec = require_callable_method(base, scheme, "decode")?;
            if roles.msg.is_none() || (roles.ct.is_empty() && !dec.is_alias) {
                return Err(SchemeAutoResult::SkipUntestable(format!(
                    "W_SCHEME_ROUNDTRIP_UNTESTABLE: scheme `{}` (Codec) missing input/encoded roles",
                    scheme.qualified_name
                )));
            }
            check_params_sampleable(scheme, enc, &[], base).map_err(map_untestable)?;
            Ok(())
        }
        SchemeKind::Commitment => {
            let commit = require_callable_method(base, scheme, "commit")?;
            let _opener = find_method_by_role(scheme, "open")
                .or_else(|| find_method_by_role(scheme, "verify"))
                .filter(|m| method_is_callable(base, scheme, m))
                .ok_or_else(|| {
                    SchemeAutoResult::SkipUntestable(format!(
                        "W_SCHEME_ROUNDTRIP_UNTESTABLE: scheme `{}` (Commitment) missing callable open/verify method",
                        scheme.qualified_name
                    ))
                })?;
            if roles.ct.is_empty() {
                return Err(SchemeAutoResult::SkipUntestable(format!(
                    "W_SCHEME_ROUNDTRIP_UNTESTABLE: scheme `{}` (Commitment) missing commitment parameter in open/verify",
                    scheme.qualified_name
                )));
            }
            let setup = find_method_by_role(scheme, "setup")
                .or_else(|| find_method_by_role(scheme, "keygen"))
                .filter(|m| !m.is_alias && method_is_callable(base, scheme, m));
            let mut skip: Vec<&str> = Vec::new();
            if let Some(setup_m) = setup {
                check_params_sampleable(scheme, setup_m, &[], base).map_err(map_untestable)?;
                if let Some(ref k_name) = roles.key {
                    skip.push(k_name.as_str());
                }
            }
            check_params_sampleable(scheme, commit, &skip, base).map_err(map_untestable)?;
            Ok(())
        }
    }
}

fn destructure_pair(val: Value, label: &str) -> Result<(Value, Value), String> {
    match val {
        Value::Tuple(mut elems) if elems.len() == 2 => {
            let second = elems.pop().unwrap();
            let first = elems.pop().unwrap();
            Ok((first, second))
        }
        other => Err(format!(
            "{label} must return a 2-tuple, got {} ({})",
            other.to_display_string(),
            other.type_name()
        )),
    }
}

fn run_scheme_trial(
    session: &mut EvalSession,
    scheme: &SchemeInfo,
    kind: SchemeKind,
    roles: &InferredRoles,
    trace_vars: &mut Vec<(String, Value)>,
) -> Result<(), String> {
    let mut bindings: BTreeMap<String, Value> = BTreeMap::new();

    match kind {
        SchemeKind::SymEnc | SchemeKind::BlockCipher => {
            let enc = find_method_by_role(scheme, "encrypt").ok_or("missing encrypt")?;
            let dec = find_method_by_role(scheme, "decrypt").ok_or("missing decrypt")?;
            let msg_name = roles.msg.as_deref().ok_or("missing msg role")?;

            if let (Some(kg), Some(k_name)) = (
                find_method_by_role(scheme, "keygen")
                    .filter(|m| !m.is_alias && method_is_callable(session, scheme, m)),
                roles.key.as_deref(),
            ) {
                let mut kg_bindings = BTreeMap::new();
                sample_missing_params(kg, &mut kg_bindings, trace_vars, session)?;
                let k = call_scheme_method(session, scheme, kg, &kg_bindings)?;
                bindings.insert(k_name.to_string(), k.clone());
                trace_vars.push((k_name.to_string(), k));
            }

            sample_missing_params(enc, &mut bindings, trace_vars, session)?;
            let m = bindings
                .get(msg_name)
                .cloned()
                .ok_or_else(|| format!("missing sampled message `{msg_name}`"))?;

            let ct = call_scheme_method(session, scheme, enc, &bindings)?;
            trace_vars.push(("ct".to_string(), ct.clone()));

            let out = if dec.is_alias {
                let mut dec_bindings = bindings.clone();
                dec_bindings.insert(msg_name.to_string(), ct.clone());
                let args = build_method_args(enc, &dec_bindings)?;
                let qname = format!("{}.{}", scheme.qualified_name, dec.name);
                session.call_fn(&qname, args)?
            } else {
                let mut dec_bindings = bindings.clone();
                bind_output_into_params(&ct, &roles.ct, &mut dec_bindings)?;
                call_scheme_method(session, scheme, dec, &dec_bindings)?
            };
            trace_vars.push(("out".to_string(), out.clone()));

            if !stdlib::values_strict_equal(&out, &m) {
                return Err(format!(
                    "decrypt(encrypt(m)) != m: expected {} ({}), got {} ({})",
                    m.to_display_string(),
                    m.type_name(),
                    out.to_display_string(),
                    out.type_name()
                ));
            }
            Ok(())
        }
        SchemeKind::PKE => {
            let kg = find_method_by_role(scheme, "keygen").ok_or("missing keygen")?;
            let enc = find_method_by_role(scheme, "encrypt").ok_or("missing encrypt")?;
            let dec = find_method_by_role(scheme, "decrypt").ok_or("missing decrypt")?;
            let pk_name = roles.pk.as_deref().ok_or("missing pk role")?;
            let sk_name = roles.sk.as_deref().ok_or("missing sk role")?;
            let msg_name = roles.msg.as_deref().ok_or("missing msg role")?;

            let mut kg_bindings = BTreeMap::new();
            sample_missing_params(kg, &mut kg_bindings, trace_vars, session)?;
            let kg_val = call_scheme_method(session, scheme, kg, &kg_bindings)?;
            let (pk, sk) = destructure_pair(kg_val, "keygen()")?;
            bindings.insert(pk_name.to_string(), pk.clone());
            bindings.insert(sk_name.to_string(), sk.clone());
            trace_vars.push((pk_name.to_string(), pk));
            trace_vars.push((sk_name.to_string(), sk));

            sample_missing_params(enc, &mut bindings, trace_vars, session)?;
            let m = bindings
                .get(msg_name)
                .cloned()
                .ok_or_else(|| format!("missing sampled message `{msg_name}`"))?;

            let ct = call_scheme_method(session, scheme, enc, &bindings)?;
            trace_vars.push(("ct".to_string(), ct.clone()));

            let mut dec_bindings = bindings.clone();
            bind_output_into_params(&ct, &roles.ct, &mut dec_bindings)?;
            let out = call_scheme_method(session, scheme, dec, &dec_bindings)?;
            trace_vars.push(("out".to_string(), out.clone()));

            if !stdlib::values_strict_equal(&out, &m) {
                return Err(format!(
                    "decrypt(sk, encrypt(pk, m)) != m: expected {} ({}), got {} ({})",
                    m.to_display_string(),
                    m.type_name(),
                    out.to_display_string(),
                    out.type_name()
                ));
            }
            Ok(())
        }
        SchemeKind::KEM => {
            let kg = find_method_by_role(scheme, "keygen").ok_or("missing keygen")?;
            let encaps = find_method_by_role(scheme, "encapsulate").ok_or("missing encapsulate")?;
            let decaps = find_method_by_role(scheme, "decapsulate").ok_or("missing decapsulate")?;
            let pk_name = roles.pk.as_deref().ok_or("missing pk role")?;
            let sk_name = roles.sk.as_deref().ok_or("missing sk role")?;

            let mut kg_bindings = BTreeMap::new();
            sample_missing_params(kg, &mut kg_bindings, trace_vars, session)?;
            let kg_val = call_scheme_method(session, scheme, kg, &kg_bindings)?;
            let (pk, sk) = destructure_pair(kg_val, "keygen()")?;
            bindings.insert(pk_name.to_string(), pk.clone());
            bindings.insert(sk_name.to_string(), sk.clone());
            trace_vars.push((pk_name.to_string(), pk));
            trace_vars.push((sk_name.to_string(), sk));

            sample_missing_params(encaps, &mut bindings, trace_vars, session)?;
            let encaps_val = call_scheme_method(session, scheme, encaps, &bindings)?;
            let (ct, ss) = destructure_pair(encaps_val, "encapsulate(pk)")?;
            trace_vars.push(("ct".to_string(), ct.clone()));
            trace_vars.push(("ss".to_string(), ss.clone()));

            let mut decaps_bindings = bindings.clone();
            bind_output_into_params(&ct, &roles.ct, &mut decaps_bindings)?;
            let ss2 = call_scheme_method(session, scheme, decaps, &decaps_bindings)?;
            trace_vars.push(("ss2".to_string(), ss2.clone()));

            if !stdlib::values_strict_equal(&ss2, &ss) {
                return Err(format!(
                    "decapsulate(sk, ct) != ss: expected {} ({}), got {} ({})",
                    ss.to_display_string(),
                    ss.type_name(),
                    ss2.to_display_string(),
                    ss2.type_name()
                ));
            }
            Ok(())
        }
        SchemeKind::Sig => {
            let kg = find_method_by_role(scheme, "keygen").ok_or("missing keygen")?;
            let sign = find_method_by_role(scheme, "sign").ok_or("missing sign")?;
            let verify = find_method_by_role(scheme, "verify").ok_or("missing verify")?;
            let pk_name = roles.pk.as_deref().ok_or("missing pk role")?;
            let sk_name = roles.sk.as_deref().ok_or("missing sk role")?;

            let mut kg_bindings = BTreeMap::new();
            sample_missing_params(kg, &mut kg_bindings, trace_vars, session)?;
            let kg_val = call_scheme_method(session, scheme, kg, &kg_bindings)?;
            let (pk, sk) = destructure_pair(kg_val, "keygen()")?;
            bindings.insert(pk_name.to_string(), pk.clone());
            bindings.insert(sk_name.to_string(), sk.clone());
            trace_vars.push((pk_name.to_string(), pk));
            trace_vars.push((sk_name.to_string(), sk));

            sample_missing_params(sign, &mut bindings, trace_vars, session)?;
            let sig = call_scheme_method(session, scheme, sign, &bindings)?;
            trace_vars.push(("sig".to_string(), sig.clone()));

            let mut excluded: Vec<&str> = vec![pk_name];
            for s in &roles.shared {
                excluded.push(s.as_str());
            }
            if let Some(m) = roles.msg.as_deref() {
                excluded.push(m);
            }
            let sig_params = collect_verify_aux_params(verify, &excluded, roles.sig.as_deref());
            let mut verify_bindings = bindings.clone();
            bind_output_into_params(&sig, &sig_params, &mut verify_bindings)?;

            let ok = call_scheme_method(session, scheme, verify, &verify_bindings)?;
            trace_vars.push(("ok".to_string(), ok.clone()));

            if !stdlib::values_strict_equal(&ok, &Value::Bool(true)) {
                return Err(format!(
                    "verify(pk, m, sign(sk, m)) != true: got {} ({})",
                    ok.to_display_string(),
                    ok.type_name()
                ));
            }
            Ok(())
        }
        SchemeKind::MAC => {
            let tag_fn = find_method_by_role(scheme, "tag").ok_or("missing tag")?;
            let verify = find_method_by_role(scheme, "verify").ok_or("missing verify")?;

            if let (Some(kg), Some(k_name)) = (
                find_method_by_role(scheme, "keygen")
                    .filter(|m| !m.is_alias && method_is_callable(session, scheme, m)),
                roles.key.as_deref(),
            ) {
                let mut kg_bindings = BTreeMap::new();
                sample_missing_params(kg, &mut kg_bindings, trace_vars, session)?;
                let k = call_scheme_method(session, scheme, kg, &kg_bindings)?;
                bindings.insert(k_name.to_string(), k.clone());
                trace_vars.push((k_name.to_string(), k));
            }

            sample_missing_params(tag_fn, &mut bindings, trace_vars, session)?;
            let t = call_scheme_method(session, scheme, tag_fn, &bindings)?;
            trace_vars.push(("tag".to_string(), t.clone()));

            let mut excluded: Vec<&str> = roles.shared.iter().map(String::as_str).collect();
            if let Some(k) = roles.key.as_deref() {
                excluded.push(k);
            }
            if let Some(m) = roles.msg.as_deref() {
                excluded.push(m);
            }
            let tag_params = collect_verify_aux_params(verify, &excluded, roles.tag.as_deref());
            let mut verify_bindings = bindings.clone();
            bind_output_into_params(&t, &tag_params, &mut verify_bindings)?;

            let ok = call_scheme_method(session, scheme, verify, &verify_bindings)?;
            trace_vars.push(("ok".to_string(), ok.clone()));

            if !stdlib::values_strict_equal(&ok, &Value::Bool(true)) {
                return Err(format!(
                    "verify(k, m, tag(k, m)) != true: got {} ({})",
                    ok.to_display_string(),
                    ok.type_name()
                ));
            }
            Ok(())
        }
        SchemeKind::Hash => {
            let hash_fn = find_method_by_role(scheme, "hash").ok_or("missing hash")?;
            sample_missing_params(hash_fn, &mut bindings, trace_vars, session)?;
            let h1 = call_scheme_method(session, scheme, hash_fn, &bindings)?;
            let h2 = call_scheme_method(session, scheme, hash_fn, &bindings)?;
            trace_vars.push(("h1".to_string(), h1.clone()));
            trace_vars.push(("h2".to_string(), h2.clone()));

            if !stdlib::values_strict_equal(&h1, &h2) {
                return Err(format!(
                    "non-deterministic hash: h1 = {} ({}) != h2 = {} ({})",
                    h1.to_display_string(),
                    h1.type_name(),
                    h2.to_display_string(),
                    h2.type_name()
                ));
            }
            check_hash_fixed_width(&hash_fn.canon_ret, &h1)?;
            Ok(())
        }
        SchemeKind::Codec => {
            let enc = find_method_by_role(scheme, "encode").ok_or("missing encode")?;
            let dec = find_method_by_role(scheme, "decode").ok_or("missing decode")?;
            let msg_name = roles.msg.as_deref().ok_or("missing input role")?;

            sample_missing_params(enc, &mut bindings, trace_vars, session)?;
            let x = bindings
                .get(msg_name)
                .cloned()
                .ok_or_else(|| format!("missing sampled input `{msg_name}`"))?;

            let encoded = call_scheme_method(session, scheme, enc, &bindings)?;
            trace_vars.push(("encoded".to_string(), encoded.clone()));

            let out = if dec.is_alias {
                let mut dec_bindings = bindings.clone();
                dec_bindings.insert(msg_name.to_string(), encoded.clone());
                let args = build_method_args(enc, &dec_bindings)?;
                let qname = format!("{}.{}", scheme.qualified_name, dec.name);
                session.call_fn(&qname, args)?
            } else {
                let mut dec_bindings = bindings.clone();
                bind_output_into_params(&encoded, &roles.ct, &mut dec_bindings)?;
                call_scheme_method(session, scheme, dec, &dec_bindings)?
            };
            trace_vars.push(("out".to_string(), out.clone()));

            if !stdlib::values_strict_equal(&out, &x) {
                return Err(format!(
                    "decode(encode(x)) != x: expected {} ({}), got {} ({})",
                    x.to_display_string(),
                    x.type_name(),
                    out.to_display_string(),
                    out.type_name()
                ));
            }
            Ok(())
        }
        SchemeKind::Commitment => {
            let commit = find_method_by_role(scheme, "commit").ok_or("missing commit")?;
            let opener = find_method_by_role(scheme, "open")
                .or_else(|| find_method_by_role(scheme, "verify"))
                .ok_or("missing open/verify")?;

            if let (Some(setup), Some(k_name)) = (
                find_method_by_role(scheme, "setup")
                    .or_else(|| find_method_by_role(scheme, "keygen"))
                    .filter(|m| !m.is_alias && method_is_callable(session, scheme, m)),
                roles.key.as_deref(),
            ) {
                let mut setup_bindings = BTreeMap::new();
                sample_missing_params(setup, &mut setup_bindings, trace_vars, session)?;
                let pp = call_scheme_method(session, scheme, setup, &setup_bindings)?;
                bindings.insert(k_name.to_string(), pp.clone());
                trace_vars.push((k_name.to_string(), pp));
            }

            sample_missing_params(commit, &mut bindings, trace_vars, session)?;
            let comm = call_scheme_method(session, scheme, commit, &bindings)?;
            trace_vars.push(("comm".to_string(), comm.clone()));

            let mut open_bindings = bindings.clone();
            bind_output_into_params(&comm, &roles.ct, &mut open_bindings)?;
            let ok = call_scheme_method(session, scheme, opener, &open_bindings)?;
            trace_vars.push(("ok".to_string(), ok.clone()));

            if !stdlib::values_strict_equal(&ok, &Value::Bool(true)) {
                return Err(format!(
                    "open/verify(commit(m)) != true: got {} ({})",
                    ok.to_display_string(),
                    ok.type_name()
                ));
            }
            Ok(())
        }
    }
}

// ===========================================================================
// Negative / Forgery / Tampering / Collision / Key-Independence Probes
// ===========================================================================

/// Mutate `val` into a guaranteed-distinct value of the same runtime type and shape.
fn tamper_value(val: &Value) -> Option<Value> {
    match val {
        Value::Bool(b) => Some(Value::Bool(!b)),
        Value::Byte(b) => Some(Value::Byte(b ^ 0x01)),
        Value::Int(n) => Some(Value::Int(n ^ 1)),
        Value::BigInt(b) => Some(Value::BigInt(b + BigInt::from(1))),
        Value::Bytes(bs) => {
            let mut out = bs.clone();
            if let Some(last) = out.last_mut() {
                *last ^= 0x01;
            } else {
                out.push(0x01);
            }
            Some(Value::Bytes(out))
        }
        Value::Str(s) => {
            if s.is_empty() {
                Some(Value::Str("x".to_string()))
            } else {
                let mut chars: Vec<char> = s.chars().collect();
                chars[0] = if chars[0] == 'a' { 'b' } else { 'a' };
                Some(Value::Str(chars.into_iter().collect()))
            }
        }
        Value::ModInt { val, modulus } => {
            if *modulus > BigInt::from(1) {
                Some(Value::ModInt {
                    val: (val + BigInt::from(1)) % modulus,
                    modulus: modulus.clone(),
                })
            } else {
                None
            }
        }
        Value::GfElem { val, deg, poly } => Some(Value::GfElem {
            val: val ^ 1,
            deg: *deg,
            poly: *poly,
        }),
        Value::List(xs) => {
            for (idx, item) in xs.iter().enumerate() {
                if let Some(mutated) = tamper_value(item) {
                    let mut out = xs.clone();
                    out[idx] = mutated;
                    return Some(Value::List(out));
                }
            }
            None
        }
        Value::Tuple(xs) => {
            for (idx, item) in xs.iter().enumerate() {
                if let Some(mutated) = tamper_value(item) {
                    let mut out = xs.clone();
                    out[idx] = mutated;
                    return Some(Value::Tuple(out));
                }
            }
            None
        }
        _ => None,
    }
}

/// Produce distinct tampered variants for `val`. For tuples with `>= 2` elements
/// (such as AEAD `(ct, tag)`), yields both a ciphertext-tampered and a tag-tampered variant.
fn tamper_value_variants(val: &Value) -> Vec<(String, Value)> {
    if let Value::Tuple(xs) = val {
        if xs.len() >= 2 {
            let mut variants = Vec::new();
            if let Some(m0) = tamper_value(&xs[0]) {
                let mut t = xs.clone();
                t[0] = m0;
                variants.push(("tampered_elem0".to_string(), Value::Tuple(t)));
            }
            let last_idx = xs.len() - 1;
            if let Some(ml) = tamper_value(&xs[last_idx]) {
                let mut t = xs.clone();
                t[last_idx] = ml;
                variants.push((format!("tampered_elem{last_idx}"), Value::Tuple(t)));
            }
            if !variants.is_empty() {
                return variants;
            }
        }
    }
    tamper_value(val)
        .map(|v| vec![("tampered".to_string(), v)])
        .unwrap_or_default()
}

/// Sample a value of type `ty` guaranteed distinct from `original` (falling back to `tamper_value`).
fn sample_distinct_value(
    ty: &CanonType,
    original: &Value,
    session: &mut EvalSession,
) -> Option<Value> {
    for _ in 0..16 {
        if let Ok(cand) = sample_canon_type(ty, session) {
            if !stdlib::values_strict_equal(&cand, original) {
                return Some(cand);
            }
        }
    }
    tamper_value(original)
}

/// Returns `true` when an authentication tag or signature value has enough width (>= 32 bits
/// or composite) that a single false acceptance cannot be a random 1-byte collision.
fn is_large_auth_value(val: &Value) -> bool {
    match val {
        Value::Bytes(bs) => bs.len() >= 4,
        Value::Str(s) => s.len() >= 4,
        Value::BigInt(_) => true,
        Value::Tuple(xs) | Value::List(xs) => xs.len() >= 2 || xs.iter().any(is_large_auth_value),
        _ => false,
    }
}

fn call_sym_decrypt(
    session: &mut EvalSession,
    scheme: &SchemeInfo,
    enc: &SchemeMethodInfo,
    dec: &SchemeMethodInfo,
    roles: &InferredRoles,
    msg_name: &str,
    bindings: &BTreeMap<String, Value>,
    ct: &Value,
) -> Result<Value, String> {
    if dec.is_alias {
        let mut dec_bindings = bindings.clone();
        dec_bindings.insert(msg_name.to_string(), ct.clone());
        let args = build_method_args(enc, &dec_bindings)?;
        let qname = format!("{}.{}", scheme.qualified_name, dec.name);
        session.call_fn(&qname, args)
    } else {
        let mut dec_bindings = bindings.clone();
        bind_output_into_params(ct, &roles.ct, &mut dec_bindings)?;
        call_scheme_method(session, scheme, dec, &dec_bindings)
    }
}

fn generate_distinct_sym_key(
    session: &mut EvalSession,
    scheme: &SchemeInfo,
    kg: Option<&SchemeMethodInfo>,
    key_param: Option<&proofoven_ir::schemes::MethodParamInfo>,
    k1: &Value,
) -> Option<Value> {
    if let Some(kg_m) = kg {
        for _ in 0..8 {
            let mut kg_bindings = BTreeMap::new();
            let mut dummy_trace = Vec::new();
            if sample_missing_params(kg_m, &mut kg_bindings, &mut dummy_trace, session).is_ok() {
                if let Ok(k2) = call_scheme_method(session, scheme, kg_m, &kg_bindings) {
                    if !stdlib::values_strict_equal(&k2, k1) {
                        return Some(k2);
                    }
                }
            }
        }
    }
    if let Some(kp) = key_param {
        if let Some(k2) = sample_distinct_value(&kp.canon_ty, k1, session) {
            return Some(k2);
        }
    }
    tamper_value(k1)
}

fn generate_distinct_keypair(
    session: &mut EvalSession,
    scheme: &SchemeInfo,
    kg: &SchemeMethodInfo,
    pk1: &Value,
    sk1: &Value,
    require_distinct_pk: bool,
) -> Option<(Value, Value)> {
    for _ in 0..8 {
        let mut kg_bindings = BTreeMap::new();
        let mut dummy_trace = Vec::new();
        if sample_missing_params(kg, &mut kg_bindings, &mut dummy_trace, session).is_ok() {
            if let Ok(val) = call_scheme_method(session, scheme, kg, &kg_bindings) {
                if let Ok((pk2, sk2)) = destructure_pair(val, "keygen()") {
                    let distinct = if require_distinct_pk {
                        !stdlib::values_strict_equal(&pk2, pk1)
                    } else {
                        !stdlib::values_strict_equal(&sk2, sk1)
                    };
                    if distinct {
                        return Some((pk2, sk2));
                    }
                }
            }
        }
    }
    None
}

fn run_scheme_negative_probes(
    session: &mut EvalSession,
    scheme: &SchemeInfo,
    kind: SchemeKind,
    roles: &InferredRoles,
    has_delta: bool,
    base_seed: u64,
) -> Result<(), (u64, String, Vec<(String, Value)>)> {
    match kind {
        SchemeKind::SymEnc | SchemeKind::BlockCipher => {
            probe_symenc_negative(session, scheme, roles, has_delta, base_seed)
        }
        SchemeKind::MAC => probe_mac_negative(session, scheme, roles, base_seed),
        SchemeKind::Sig => probe_sig_negative(session, scheme, roles, base_seed),
        SchemeKind::PKE => probe_pke_negative(session, scheme, roles, has_delta, base_seed),
        SchemeKind::KEM => probe_kem_negative(session, scheme, roles, base_seed),
        SchemeKind::Hash => probe_hash_negative(session, scheme, base_seed),
        SchemeKind::Commitment => probe_commitment_negative(session, scheme, roles, base_seed),
        SchemeKind::Codec => Ok(()),
    }
}

fn value_is_trivial_key(key: &Value) -> bool {
    match key {
        Value::Unit | Value::Bool(_) => true,
        Value::Byte(b) => *b <= 1,
        Value::Int(n) => *n == 0 || *n == 1 || *n == -1,
        Value::BigInt(b) => {
            *b == BigInt::from(0) || *b == BigInt::from(1) || *b == BigInt::from(-1)
        }
        Value::ModInt { val, .. } => *val == BigInt::from(0) || *val == BigInt::from(1),
        Value::Bytes(bs) => bs.is_empty() || (bs.len() == 1 && bs[0] <= 1),
        Value::Str(s) => s.is_empty(),
        _ => false,
    }
}

/// Returns `true` when `out` directly or structurally exposes a non-trivial secret `key`:
/// either any recursive sub-value equals `key`, or `key` is a `>= 4`-byte `Value::Bytes`
/// appearing as a contiguous slice inside an output `Value::Bytes`.
fn output_exposes_secret_key(out: &Value, key: &Value) -> bool {
    if value_is_trivial_key(key) {
        return false;
    }
    if stdlib::values_strict_equal(out, key) {
        return true;
    }
    match out {
        Value::Tuple(elems) | Value::List(elems) => {
            elems.iter().any(|elem| output_exposes_secret_key(elem, key))
        }
        Value::Map(map) => map
            .iter()
            .filter(|(k, _)| !k.starts_with("__"))
            .any(|(_, v)| output_exposes_secret_key(v, key)),
        Value::Bytes(out_bs) => {
            if let Value::Bytes(key_bs) = key {
                key_bs.len() >= 4
                    && out_bs.len() >= key_bs.len()
                    && out_bs.windows(key_bs.len()).any(|w| w == key_bs.as_slice())
            } else {
                false
            }
        }
        _ => false,
    }
}

fn record_key_exposure(
    exposed_keys: &mut Vec<Value>,
    first: &mut Option<(u64, Vec<(String, Value)>)>,
    key: &Value,
    trial_seed: u64,
    trace: &[(String, Value)],
    out_label: &str,
    out_val: &Value,
) {
    if !exposed_keys
        .iter()
        .any(|prev| stdlib::values_strict_equal(prev, key))
    {
        exposed_keys.push(key.clone());
    }
    if first.is_none() {
        let mut tv = trace.to_vec();
        tv.push((out_label.to_string(), out_val.clone()));
        *first = Some((trial_seed, tv));
    }
}

fn probe_symenc_negative(
    session: &mut EvalSession,
    scheme: &SchemeInfo,
    roles: &InferredRoles,
    has_delta: bool,
    base_seed: u64,
) -> Result<(), (u64, String, Vec<(String, Value)>)> {
    let Some(enc) = find_method_by_role(scheme, "encrypt") else {
        return Ok(());
    };
    let Some(dec) = find_method_by_role(scheme, "decrypt") else {
        return Ok(());
    };
    let Some(msg_name) = roles.msg.as_deref() else {
        return Ok(());
    };
    let kg = find_method_by_role(scheme, "keygen")
        .filter(|m| !m.is_alias && method_is_callable(session, scheme, m));
    let key_param = roles
        .key
        .as_deref()
        .and_then(|kn| enc.params.iter().find(|p| p.name == kn));
    let msg_param = enc.params.iter().find(|p| p.name == msg_name);
    let aad_param = roles
        .aad
        .as_deref()
        .and_then(|an| enc.params.iter().find(|p| p.name == an));
    let nonce_name = roles.nonce.as_deref().or(roles.iv.as_deref());
    let nonce_param = nonce_name.and_then(|nn| enc.params.iter().find(|p| p.name == nn));

    const TRIALS: usize = 5;
    let mut wrong_key_checked = 0usize;
    let mut wrong_key_recovered = 0usize;
    let mut last_wrong_key_trace: Vec<(String, Value)> = Vec::new();
    let mut last_wrong_key_seed = base_seed;

    let mut non_inj_checked = 0usize;
    let mut non_inj_collisions = 0usize;
    let mut last_non_inj_trace: Vec<(String, Value)> = Vec::new();
    let mut last_non_inj_seed = base_seed;

    let mut aead_ct_checked = 0usize;
    let mut aead_ct_accepted = 0usize;
    let mut aead_ct_first: Option<(u64, String, Vec<(String, Value)>)> = None;

    let mut aead_aad_checked = 0usize;
    let mut aead_aad_accepted = 0usize;
    let mut aead_aad_first: Option<(u64, Vec<(String, Value)>)> = None;

    let mut aead_nonce_checked = 0usize;
    let mut aead_nonce_accepted = 0usize;
    let mut aead_nonce_first: Option<(u64, Vec<(String, Value)>)> = None;

    let mut key_exposed_keys: Vec<Value> = Vec::new();
    let mut key_exposed_first: Option<(u64, Vec<(String, Value)>)> = None;

    for t in 0..TRIALS {
        let trial_seed = base_seed.wrapping_add((t as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        session.reset_for_trial(trial_seed);

        let mut bindings = BTreeMap::new();
        let mut trace = Vec::new();
        if let (Some(kg_m), Some(k_name)) = (kg, roles.key.as_deref()) {
            let mut kg_bindings = BTreeMap::new();
            if sample_missing_params(kg_m, &mut kg_bindings, &mut trace, session).is_err() {
                continue;
            }
            let Ok(k1) = call_scheme_method(session, scheme, kg_m, &kg_bindings) else {
                continue;
            };
            bindings.insert(k_name.to_string(), k1.clone());
            trace.push((k_name.to_string(), k1));
        }
        if sample_missing_params(enc, &mut bindings, &mut trace, session).is_err() {
            continue;
        }
        let Some(m1) = bindings.get(msg_name).cloned() else {
            continue;
        };
        let Ok(ct1) = call_scheme_method(session, scheme, enc, &bindings) else {
            continue;
        };
        if let Some(k1) = roles.key.as_deref().and_then(|kn| bindings.get(kn)) {
            if output_exposes_secret_key(&ct1, k1) {
                record_key_exposure(
                    &mut key_exposed_keys,
                    &mut key_exposed_first,
                    k1,
                    trial_seed,
                    &trace,
                    "ct",
                    &ct1,
                );
            }
        }

        // 1. AEAD-specific tampering probes (ciphertext/tag, AAD, nonce/IV).
        if scheme.is_aead {
            // (a) Tamper ciphertext (and tag when tuple `(ct, tag)`).
            for (vlabel, ct_bad) in tamper_value_variants(&ct1) {
                aead_ct_checked += 1;
                if let Ok(out) = call_sym_decrypt(
                    session, scheme, enc, dec, roles, msg_name, &bindings, &ct_bad,
                ) {
                    if stdlib::values_strict_equal(&out, &m1) {
                        aead_ct_accepted += 1;
                        if aead_ct_first.is_none() {
                            let mut t_vars = trace.clone();
                            t_vars.push(("ct".to_string(), ct1.clone()));
                            t_vars.push((vlabel.clone(), ct_bad));
                            t_vars.push(("out".to_string(), out));
                            aead_ct_first = Some((trial_seed, vlabel, t_vars));
                        }
                    }
                }
            }

            // (b) Tamper AAD (flip byte / distinct non-empty AAD).
            if let (Some(aad_name), Some(aad_val)) =
                (roles.aad.as_deref(), roles.aad.as_deref().and_then(|n| bindings.get(n)).cloned())
            {
                let aad_bad = aad_param
                    .and_then(|p| sample_distinct_value(&p.canon_ty, &aad_val, session))
                    .or_else(|| tamper_value(&aad_val));
                if let Some(aad2) = aad_bad {
                    aead_aad_checked += 1;
                    let mut aad_bindings = bindings.clone();
                    aad_bindings.insert(aad_name.to_string(), aad2.clone());
                    if let Ok(out) = call_sym_decrypt(
                        session,
                        scheme,
                        enc,
                        dec,
                        roles,
                        msg_name,
                        &aad_bindings,
                        &ct1,
                    ) {
                        if stdlib::values_strict_equal(&out, &m1) {
                            aead_aad_accepted += 1;
                            if aead_aad_first.is_none() {
                                let mut t_vars = trace.clone();
                                t_vars.push(("aad_tampered".to_string(), aad2));
                                t_vars.push(("ct".to_string(), ct1.clone()));
                                t_vars.push(("out".to_string(), out));
                                aead_aad_first = Some((trial_seed, t_vars));
                            }
                        }
                    }
                }
            }

            // (c) Tamper nonce / IV when present.
            if let (Some(nn), Some(n_val)) =
                (nonce_name, nonce_name.and_then(|n| bindings.get(n)).cloned())
            {
                let n_bad = nonce_param
                    .and_then(|p| sample_distinct_value(&p.canon_ty, &n_val, session))
                    .or_else(|| tamper_value(&n_val));
                if let Some(n2) = n_bad {
                    aead_nonce_checked += 1;
                    let mut n_bindings = bindings.clone();
                    n_bindings.insert(nn.to_string(), n2.clone());
                    if let Ok(out) = call_sym_decrypt(
                        session,
                        scheme,
                        enc,
                        dec,
                        roles,
                        msg_name,
                        &n_bindings,
                        &ct1,
                    ) {
                        if stdlib::values_strict_equal(&out, &m1) {
                            aead_nonce_accepted += 1;
                            if aead_nonce_first.is_none() {
                                let mut t_vars = trace.clone();
                                t_vars.push(("nonce_tampered".to_string(), n2));
                                t_vars.push(("ct".to_string(), ct1.clone()));
                                t_vars.push(("out".to_string(), out));
                                aead_nonce_first = Some((trial_seed, t_vars));
                            }
                        }
                    }
                }
            }
        }

        // 2. Wrong-key independence probe (SymEnc, BlockCipher, AEAD).
        if let (Some(k_name), Some(k1)) = (
            roles.key.as_deref(),
            roles.key.as_deref().and_then(|n| bindings.get(n)).cloned(),
        ) {
            if let Some(k2) = generate_distinct_sym_key(session, scheme, kg, key_param, &k1) {
                wrong_key_checked += 1;
                let mut wk_bindings = bindings.clone();
                wk_bindings.insert(k_name.to_string(), k2.clone());
                if let Ok(out) = call_sym_decrypt(
                    session,
                    scheme,
                    enc,
                    dec,
                    roles,
                    msg_name,
                    &wk_bindings,
                    &ct1,
                ) {
                    if stdlib::values_strict_equal(&out, &m1) {
                        wrong_key_recovered += 1;
                        last_wrong_key_seed = trial_seed;
                        last_wrong_key_trace = trace.clone();
                        last_wrong_key_trace.push(("k2".to_string(), k2));
                        last_wrong_key_trace.push(("ct".to_string(), ct1.clone()));
                        last_wrong_key_trace.push(("out".to_string(), out));
                    }
                }
            }
        }

        // 3. Distinct plaintexts under same key -> non-injectivity check.
        if t < 3 {
            let m2_opt = msg_param
                .and_then(|p| sample_distinct_value(&p.canon_ty, &m1, session))
                .or_else(|| tamper_value(&m1));
            if let Some(m2) = m2_opt {
                let mut b2 = bindings.clone();
                b2.insert(msg_name.to_string(), m2.clone());
                if let Ok(ct2) = call_scheme_method(session, scheme, enc, &b2) {
                    non_inj_checked += 1;
                    if stdlib::values_strict_equal(&ct1, &ct2) {
                        non_inj_collisions += 1;
                        last_non_inj_seed = trial_seed;
                        last_non_inj_trace = trace.clone();
                        last_non_inj_trace.push(("m2".to_string(), m2));
                        last_non_inj_trace.push(("ct1".to_string(), ct1.clone()));
                        last_non_inj_trace.push(("ct2".to_string(), ct2));
                    }
                }
            }
        }
    }

    if key_exposed_keys.len() >= 2 {
        let (s, tv) = key_exposed_first.unwrap_or((base_seed, Vec::new()));
        return Err((
            s,
            format!(
                "secret key exposure in ciphertext output: encrypt output contained the secret key across {} distinct random keys",
                key_exposed_keys.len()
            ),
            tv,
        ));
    }

    if scheme.is_aead {
        // @correctness(delta) covers only honest round-trip failures, NEVER forgery acceptance.
        if aead_ct_checked > 0 && aead_ct_accepted >= 1 {
            let (s, vlabel, t_vars) = aead_ct_first.unwrap_or((base_seed, "tampered".to_string(), Vec::new()));
            return Err((
                s,
                format!(
                    "AEAD ciphertext/tag tampering ({vlabel}) was NOT rejected: decrypt recovered original plaintext m ({aead_ct_accepted}/{aead_ct_checked} tampered probes accepted)"
                ),
                t_vars,
            ));
        }
        if aead_aad_checked > 0 && aead_aad_accepted >= 1 {
            let (s, t_vars) = aead_aad_first.unwrap_or((base_seed, Vec::new()));
            return Err((
                s,
                format!(
                    "AEAD AAD tampering was NOT rejected: decrypt accepted modified AAD and recovered original plaintext m ({aead_aad_accepted}/{aead_aad_checked} trials)"
                ),
                t_vars,
            ));
        }
        if aead_nonce_checked >= 3 && aead_nonce_accepted == aead_nonce_checked {
            let (s, t_vars) = aead_nonce_first.unwrap_or((base_seed, Vec::new()));
            return Err((
                s,
                format!(
                    "AEAD nonce/IV tampering was NOT rejected: decrypt ignored modified nonce/IV and recovered original plaintext m in all {aead_nonce_accepted}/{aead_nonce_checked} trials"
                ),
                t_vars,
            ));
        }
    }

    if wrong_key_checked >= 3 && wrong_key_recovered == wrong_key_checked {
        return Err((
            last_wrong_key_seed,
            format!(
                "cipher appears key-independent (plaintext identity): decrypt with distinct wrong key k2 != k1 recovered plaintext m in all {wrong_key_recovered}/{wrong_key_checked} trials"
            ),
            last_wrong_key_trace,
        ));
    }

    let non_inj_failed = if has_delta {
        non_inj_checked >= 3 && non_inj_collisions == non_inj_checked
    } else {
        non_inj_collisions > 0
    };
    if non_inj_failed {
        return Err((
            last_non_inj_seed,
            format!(
                "non-injective encrypt: distinct plaintexts m1 != m2 encrypted to identical ciphertext under the same key ({non_inj_collisions}/{non_inj_checked} trials)"
            ),
            last_non_inj_trace,
        ));
    }

    Ok(())
}

fn probe_mac_negative(
    session: &mut EvalSession,
    scheme: &SchemeInfo,
    roles: &InferredRoles,
    base_seed: u64,
) -> Result<(), (u64, String, Vec<(String, Value)>)> {
    let Some(tag_fn) = find_method_by_role(scheme, "tag") else {
        return Ok(());
    };
    let Some(verify) = find_method_by_role(scheme, "verify") else {
        return Ok(());
    };
    let kg = find_method_by_role(scheme, "keygen")
        .filter(|m| !m.is_alias && method_is_callable(session, scheme, m));
    let key_param = roles
        .key
        .as_deref()
        .and_then(|kn| tag_fn.params.iter().find(|p| p.name == kn));
    let msg_param = roles
        .msg
        .as_deref()
        .and_then(|mn| tag_fn.params.iter().find(|p| p.name == mn));

    let mut excluded: Vec<&str> = roles.shared.iter().map(String::as_str).collect();
    if let Some(k) = roles.key.as_deref() {
        excluded.push(k);
    }
    if let Some(m) = roles.msg.as_deref() {
        excluded.push(m);
    }
    let tag_params = collect_verify_aux_params(verify, &excluded, roles.tag.as_deref());
    if tag_params.is_empty() {
        return Ok(());
    }

    const TRIALS: usize = 8;
    let mut large_tag = false;
    let mut msg_accepts = 0usize;
    let mut msg_first: Option<(u64, Vec<(String, Value)>)> = None;
    let mut tag_accepts = 0usize;
    let mut tag_first: Option<(u64, Vec<(String, Value)>)> = None;
    let mut key_accepts = 0usize;
    let mut key_first: Option<(u64, Vec<(String, Value)>)> = None;
    let mut key_exposed_keys: Vec<Value> = Vec::new();
    let mut key_exposed_first: Option<(u64, Vec<(String, Value)>)> = None;

    for t in 0..TRIALS {
        let trial_seed = base_seed.wrapping_add((t as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        session.reset_for_trial(trial_seed);

        let mut bindings = BTreeMap::new();
        let mut trace = Vec::new();
        if let (Some(kg_m), Some(k_name)) = (kg, roles.key.as_deref()) {
            let mut kg_bindings = BTreeMap::new();
            if sample_missing_params(kg_m, &mut kg_bindings, &mut trace, session).is_err() {
                continue;
            }
            let Ok(k1) = call_scheme_method(session, scheme, kg_m, &kg_bindings) else {
                continue;
            };
            bindings.insert(k_name.to_string(), k1.clone());
            trace.push((k_name.to_string(), k1));
        }
        if sample_missing_params(tag_fn, &mut bindings, &mut trace, session).is_err() {
            continue;
        }
        let Ok(tag_val) = call_scheme_method(session, scheme, tag_fn, &bindings) else {
            continue;
        };
        if let Some(k1) = roles.key.as_deref().and_then(|kn| bindings.get(kn)) {
            if output_exposes_secret_key(&tag_val, k1) {
                record_key_exposure(
                    &mut key_exposed_keys,
                    &mut key_exposed_first,
                    k1,
                    trial_seed,
                    &trace,
                    "tag",
                    &tag_val,
                );
            }
        }
        if is_large_auth_value(&tag_val) {
            large_tag = true;
        }

        // (a) Forgery with tampered message m2 != m1, same tag.
        if let (Some(m_name), Some(m1)) = (
            roles.msg.as_deref(),
            roles.msg.as_deref().and_then(|n| bindings.get(n)).cloned(),
        ) {
            let m2_opt = msg_param
                .and_then(|p| sample_distinct_value(&p.canon_ty, &m1, session))
                .or_else(|| tamper_value(&m1));
            if let Some(m2) = m2_opt {
                let mut vb = bindings.clone();
                vb.insert(m_name.to_string(), m2.clone());
                if bind_output_into_params(&tag_val, &tag_params, &mut vb).is_ok() {
                    if let Ok(ok) = call_scheme_method(session, scheme, verify, &vb) {
                        if stdlib::values_strict_equal(&ok, &Value::Bool(true)) {
                            msg_accepts += 1;
                            if msg_first.is_none() {
                                let mut tv = trace.clone();
                                tv.push(("m_tampered".to_string(), m2));
                                tv.push(("tag".to_string(), tag_val.clone()));
                                msg_first = Some((trial_seed, tv));
                            }
                        }
                    }
                }
            }
        }

        // (b) Forgery with tampered tag t2 != t1, same message.
        if let Some(t2) = tamper_value(&tag_val) {
            let mut vb = bindings.clone();
            if bind_output_into_params(&t2, &tag_params, &mut vb).is_ok() {
                if let Ok(ok) = call_scheme_method(session, scheme, verify, &vb) {
                    if stdlib::values_strict_equal(&ok, &Value::Bool(true)) {
                        tag_accepts += 1;
                        if tag_first.is_none() {
                            let mut tv = trace.clone();
                            tv.push(("tag_orig".to_string(), tag_val.clone()));
                            tv.push(("tag_tampered".to_string(), t2));
                            tag_first = Some((trial_seed, tv));
                        }
                    }
                }
            }
        }

        // (c) Wrong key k2 != k1, same (m, tag).
        if let (Some(k_name), Some(k1)) = (
            roles.key.as_deref(),
            roles.key.as_deref().and_then(|n| bindings.get(n)).cloned(),
        ) {
            if let Some(k2) = generate_distinct_sym_key(session, scheme, kg, key_param, &k1) {
                let mut vb = bindings.clone();
                vb.insert(k_name.to_string(), k2.clone());
                if bind_output_into_params(&tag_val, &tag_params, &mut vb).is_ok() {
                    if let Ok(ok) = call_scheme_method(session, scheme, verify, &vb) {
                        if stdlib::values_strict_equal(&ok, &Value::Bool(true)) {
                            key_accepts += 1;
                            if key_first.is_none() {
                                let mut tv = trace.clone();
                                tv.push(("k2".to_string(), k2));
                                tv.push(("tag".to_string(), tag_val.clone()));
                                key_first = Some((trial_seed, tv));
                            }
                        }
                    }
                }
            }
        }
    }

    if key_exposed_keys.len() >= 2 {
        let (s, tv) = key_exposed_first.unwrap_or((base_seed, Vec::new()));
        return Err((
            s,
            format!(
                "secret key exposure in MAC tag / output: tag contained the secret key across {} distinct random keys",
                key_exposed_keys.len()
            ),
            tv,
        ));
    }

    let thresh = if large_tag { 1 } else { 2 };
    if tag_accepts >= thresh {
        let (s, tv) = tag_first.unwrap_or((base_seed, Vec::new()));
        return Err((
            s,
            format!(
                "MAC forgery probe failed: verify(k, m, t_tampered) returned true for tampered tag t2 != t ({tag_accepts}/{TRIALS} trials)"
            ),
            tv,
        ));
    }
    if msg_accepts >= thresh {
        let (s, tv) = msg_first.unwrap_or((base_seed, Vec::new()));
        return Err((
            s,
            format!(
                "MAC forgery probe failed: verify(k, m2, t) returned true for tampered message m2 != m ({msg_accepts}/{TRIALS} trials)"
            ),
            tv,
        ));
    }
    if key_accepts >= thresh {
        let (s, tv) = key_first.unwrap_or((base_seed, Vec::new()));
        return Err((
            s,
            format!(
                "MAC forgery probe failed: verify(k2, m, t) returned true under wrong key k2 != k ({key_accepts}/{TRIALS} trials)"
            ),
            tv,
        ));
    }
    Ok(())
}

fn probe_sig_negative(
    session: &mut EvalSession,
    scheme: &SchemeInfo,
    roles: &InferredRoles,
    base_seed: u64,
) -> Result<(), (u64, String, Vec<(String, Value)>)> {
    let Some(kg) = find_method_by_role(scheme, "keygen") else {
        return Ok(());
    };
    let Some(sign) = find_method_by_role(scheme, "sign") else {
        return Ok(());
    };
    let Some(verify) = find_method_by_role(scheme, "verify") else {
        return Ok(());
    };
    let (Some(pk_name), Some(sk_name)) = (roles.pk.as_deref(), roles.sk.as_deref()) else {
        return Ok(());
    };
    let msg_param = roles
        .msg
        .as_deref()
        .and_then(|mn| sign.params.iter().find(|p| p.name == mn));

    let mut excluded: Vec<&str> = vec![pk_name];
    for s in &roles.shared {
        excluded.push(s.as_str());
    }
    if let Some(m) = roles.msg.as_deref() {
        excluded.push(m);
    }
    let sig_params = collect_verify_aux_params(verify, &excluded, roles.sig.as_deref());
    if sig_params.is_empty() {
        return Ok(());
    }

    const TRIALS: usize = 8;
    let mut large_sig = false;
    let mut msg_accepts = 0usize;
    let mut msg_first: Option<(u64, Vec<(String, Value)>)> = None;
    let mut sig_accepts = 0usize;
    let mut sig_first: Option<(u64, Vec<(String, Value)>)> = None;
    let mut pk_accepts = 0usize;
    let mut pk_first: Option<(u64, Vec<(String, Value)>)> = None;
    let mut sk_exposed_keys: Vec<Value> = Vec::new();
    let mut sk_exposed_first: Option<(u64, Vec<(String, Value)>)> = None;

    for t in 0..TRIALS {
        let trial_seed = base_seed.wrapping_add((t as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        session.reset_for_trial(trial_seed);

        let mut bindings = BTreeMap::new();
        let mut trace = Vec::new();
        let mut kg_bindings = BTreeMap::new();
        if sample_missing_params(kg, &mut kg_bindings, &mut trace, session).is_err() {
            continue;
        }
        let Ok(kg_val) = call_scheme_method(session, scheme, kg, &kg_bindings) else {
            continue;
        };
        let Ok((pk1, sk1)) = destructure_pair(kg_val, "keygen()") else {
            continue;
        };
        bindings.insert(pk_name.to_string(), pk1.clone());
        bindings.insert(sk_name.to_string(), sk1.clone());
        trace.push((pk_name.to_string(), pk1.clone()));
        trace.push((sk_name.to_string(), sk1.clone()));

        if sample_missing_params(sign, &mut bindings, &mut trace, session).is_err() {
            continue;
        }
        let Ok(sig_val) = call_scheme_method(session, scheme, sign, &bindings) else {
            continue;
        };
        if output_exposes_secret_key(&sig_val, &sk1) {
            record_key_exposure(
                &mut sk_exposed_keys,
                &mut sk_exposed_first,
                &sk1,
                trial_seed,
                &trace,
                "sig",
                &sig_val,
            );
        }
        if is_large_auth_value(&sig_val) {
            large_sig = true;
        }

        // (a) Tampered message m2 != m1.
        if let (Some(m_name), Some(m1)) = (
            roles.msg.as_deref(),
            roles.msg.as_deref().and_then(|n| bindings.get(n)).cloned(),
        ) {
            let m2_opt = msg_param
                .and_then(|p| sample_distinct_value(&p.canon_ty, &m1, session))
                .or_else(|| tamper_value(&m1));
            if let Some(m2) = m2_opt {
                let mut vb = bindings.clone();
                vb.insert(m_name.to_string(), m2.clone());
                if bind_output_into_params(&sig_val, &sig_params, &mut vb).is_ok() {
                    if let Ok(ok) = call_scheme_method(session, scheme, verify, &vb) {
                        if stdlib::values_strict_equal(&ok, &Value::Bool(true)) {
                            msg_accepts += 1;
                            if msg_first.is_none() {
                                let mut tv = trace.clone();
                                tv.push(("m_tampered".to_string(), m2));
                                tv.push(("sig".to_string(), sig_val.clone()));
                                msg_first = Some((trial_seed, tv));
                            }
                        }
                    }
                }
            }
        }

        // (b) Tampered signature sig2 != sig.
        if let Some(sig2) = tamper_value(&sig_val) {
            let mut vb = bindings.clone();
            if bind_output_into_params(&sig2, &sig_params, &mut vb).is_ok() {
                if let Ok(ok) = call_scheme_method(session, scheme, verify, &vb) {
                    if stdlib::values_strict_equal(&ok, &Value::Bool(true)) {
                        sig_accepts += 1;
                        if sig_first.is_none() {
                            let mut tv = trace.clone();
                            tv.push(("sig_orig".to_string(), sig_val.clone()));
                            tv.push(("sig_tampered".to_string(), sig2));
                            sig_first = Some((trial_seed, tv));
                        }
                    }
                }
            }
        }

        // (c) Wrong public key pk2 != pk1.
        if let Some((pk2, _sk2)) = generate_distinct_keypair(session, scheme, kg, &pk1, &sk1, true) {
            let mut vb = bindings.clone();
            vb.insert(pk_name.to_string(), pk2.clone());
            if bind_output_into_params(&sig_val, &sig_params, &mut vb).is_ok() {
                if let Ok(ok) = call_scheme_method(session, scheme, verify, &vb) {
                    if stdlib::values_strict_equal(&ok, &Value::Bool(true)) {
                        pk_accepts += 1;
                        if pk_first.is_none() {
                            let mut tv = trace.clone();
                            tv.push(("pk2".to_string(), pk2));
                            tv.push(("sig".to_string(), sig_val.clone()));
                            pk_first = Some((trial_seed, tv));
                        }
                    }
                }
            }
        }
    }

    if sk_exposed_keys.len() >= 2 {
        let (s, tv) = sk_exposed_first.unwrap_or((base_seed, Vec::new()));
        return Err((
            s,
            format!(
                "secret key exposure in signature output: sign output contained the signing key across {} distinct random keys",
                sk_exposed_keys.len()
            ),
            tv,
        ));
    }

    let thresh = if large_sig { 1 } else { 2 };
    if sig_accepts >= thresh {
        let (s, tv) = sig_first.unwrap_or((base_seed, Vec::new()));
        return Err((
            s,
            format!(
                "Signature forgery probe failed: verify(pk, m, sig_tampered) returned true for tampered signature ({sig_accepts}/{TRIALS} trials)"
            ),
            tv,
        ));
    }
    if msg_accepts >= thresh {
        let (s, tv) = msg_first.unwrap_or((base_seed, Vec::new()));
        return Err((
            s,
            format!(
                "Signature forgery probe failed: verify(pk, m2, sig) returned true for tampered message m2 != m ({msg_accepts}/{TRIALS} trials)"
            ),
            tv,
        ));
    }
    if pk_accepts >= thresh {
        let (s, tv) = pk_first.unwrap_or((base_seed, Vec::new()));
        return Err((
            s,
            format!(
                "Signature forgery probe failed: verify(pk2, m, sig) returned true under wrong public key pk2 != pk ({pk_accepts}/{TRIALS} trials)"
            ),
            tv,
        ));
    }
    Ok(())
}

fn probe_pke_negative(
    session: &mut EvalSession,
    scheme: &SchemeInfo,
    roles: &InferredRoles,
    has_delta: bool,
    base_seed: u64,
) -> Result<(), (u64, String, Vec<(String, Value)>)> {
    let Some(kg) = find_method_by_role(scheme, "keygen") else {
        return Ok(());
    };
    let Some(enc) = find_method_by_role(scheme, "encrypt") else {
        return Ok(());
    };
    let Some(dec) = find_method_by_role(scheme, "decrypt") else {
        return Ok(());
    };
    let (Some(pk_name), Some(sk_name), Some(msg_name)) = (
        roles.pk.as_deref(),
        roles.sk.as_deref(),
        roles.msg.as_deref(),
    ) else {
        return Ok(());
    };
    let msg_param = enc.params.iter().find(|p| p.name == msg_name);

    const TRIALS: usize = 5;
    let mut wrong_sk_checked = 0usize;
    let mut wrong_sk_recovered = 0usize;
    let mut last_sk_seed = base_seed;
    let mut last_sk_trace = Vec::new();

    let mut non_inj_checked = 0usize;
    let mut non_inj_collisions = 0usize;
    let mut last_inj_seed = base_seed;
    let mut last_inj_trace = Vec::new();

    for t in 0..TRIALS {
        let trial_seed = base_seed.wrapping_add((t as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        session.reset_for_trial(trial_seed);

        let mut bindings = BTreeMap::new();
        let mut trace = Vec::new();
        let mut kg_bindings = BTreeMap::new();
        if sample_missing_params(kg, &mut kg_bindings, &mut trace, session).is_err() {
            continue;
        }
        let Ok(kg_val) = call_scheme_method(session, scheme, kg, &kg_bindings) else {
            continue;
        };
        let Ok((pk1, sk1)) = destructure_pair(kg_val, "keygen()") else {
            continue;
        };
        bindings.insert(pk_name.to_string(), pk1.clone());
        bindings.insert(sk_name.to_string(), sk1.clone());
        trace.push((pk_name.to_string(), pk1.clone()));
        trace.push((sk_name.to_string(), sk1.clone()));

        if sample_missing_params(enc, &mut bindings, &mut trace, session).is_err() {
            continue;
        }
        let Some(m1) = bindings.get(msg_name).cloned() else {
            continue;
        };
        let Ok(ct1) = call_scheme_method(session, scheme, enc, &bindings) else {
            continue;
        };

        // (a) Wrong secret key sk2 != sk1.
        if let Some((_pk2, sk2)) = generate_distinct_keypair(session, scheme, kg, &pk1, &sk1, false)
        {
            wrong_sk_checked += 1;
            let mut db = bindings.clone();
            db.insert(sk_name.to_string(), sk2.clone());
            if bind_output_into_params(&ct1, &roles.ct, &mut db).is_ok() {
                if let Ok(out) = call_scheme_method(session, scheme, dec, &db) {
                    if stdlib::values_strict_equal(&out, &m1) {
                        wrong_sk_recovered += 1;
                        last_sk_seed = trial_seed;
                        last_sk_trace = trace.clone();
                        last_sk_trace.push(("sk2".to_string(), sk2));
                        last_sk_trace.push(("ct".to_string(), ct1.clone()));
                        last_sk_trace.push(("out".to_string(), out));
                    }
                }
            }
        }

        // (b) Distinct plaintexts m1 != m2 under same pk1.
        if t < 3 {
            let m2_opt = msg_param
                .and_then(|p| sample_distinct_value(&p.canon_ty, &m1, session))
                .or_else(|| tamper_value(&m1));
            if let Some(m2) = m2_opt {
                let mut b2 = bindings.clone();
                b2.insert(msg_name.to_string(), m2.clone());
                if let Ok(ct2) = call_scheme_method(session, scheme, enc, &b2) {
                    non_inj_checked += 1;
                    if stdlib::values_strict_equal(&ct1, &ct2) {
                        non_inj_collisions += 1;
                        last_inj_seed = trial_seed;
                        last_inj_trace = trace.clone();
                        last_inj_trace.push(("m2".to_string(), m2));
                        last_inj_trace.push(("ct1".to_string(), ct1));
                        last_inj_trace.push(("ct2".to_string(), ct2));
                    }
                }
            }
        }
    }

    if wrong_sk_checked >= 3 && wrong_sk_recovered == wrong_sk_checked {
        return Err((
            last_sk_seed,
            format!(
                "PKE appears key-independent (plaintext leakage): decrypt with wrong secret key sk2 != sk1 recovered plaintext m in all {wrong_sk_recovered}/{wrong_sk_checked} trials"
            ),
            last_sk_trace,
        ));
    }

    let non_inj_failed = if has_delta {
        non_inj_checked >= 3 && non_inj_collisions == non_inj_checked
    } else {
        non_inj_collisions > 0
    };
    if non_inj_failed {
        return Err((
            last_inj_seed,
            format!(
                "non-injective PKE encrypt: distinct plaintexts m1 != m2 encrypted to identical ciphertext under pk ({non_inj_collisions}/{non_inj_checked} trials)"
            ),
            last_inj_trace,
        ));
    }
    Ok(())
}

fn probe_kem_negative(
    session: &mut EvalSession,
    scheme: &SchemeInfo,
    roles: &InferredRoles,
    base_seed: u64,
) -> Result<(), (u64, String, Vec<(String, Value)>)> {
    let Some(kg) = find_method_by_role(scheme, "keygen") else {
        return Ok(());
    };
    let Some(encaps) = find_method_by_role(scheme, "encapsulate") else {
        return Ok(());
    };
    let Some(decaps) = find_method_by_role(scheme, "decapsulate") else {
        return Ok(());
    };
    let (Some(pk_name), Some(sk_name)) = (roles.pk.as_deref(), roles.sk.as_deref()) else {
        return Ok(());
    };

    const TRIALS: usize = 5;
    let mut wrong_sk_checked = 0usize;
    let mut wrong_sk_matched = 0usize;
    let mut last_sk_seed = base_seed;
    let mut last_sk_trace = Vec::new();

    let mut tamper_ct_checked = 0usize;
    let mut tamper_ct_matched = 0usize;
    let mut last_ct_seed = base_seed;
    let mut last_ct_trace = Vec::new();

    for t in 0..TRIALS {
        let trial_seed = base_seed.wrapping_add((t as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        session.reset_for_trial(trial_seed);

        let mut bindings = BTreeMap::new();
        let mut trace = Vec::new();
        let mut kg_bindings = BTreeMap::new();
        if sample_missing_params(kg, &mut kg_bindings, &mut trace, session).is_err() {
            continue;
        }
        let Ok(kg_val) = call_scheme_method(session, scheme, kg, &kg_bindings) else {
            continue;
        };
        let Ok((pk1, sk1)) = destructure_pair(kg_val, "keygen()") else {
            continue;
        };
        bindings.insert(pk_name.to_string(), pk1.clone());
        bindings.insert(sk_name.to_string(), sk1.clone());
        trace.push((pk_name.to_string(), pk1.clone()));
        trace.push((sk_name.to_string(), sk1.clone()));

        if sample_missing_params(encaps, &mut bindings, &mut trace, session).is_err() {
            continue;
        }
        let Ok(enc_val) = call_scheme_method(session, scheme, encaps, &bindings) else {
            continue;
        };
        let Ok((ct1, ss1)) = destructure_pair(enc_val, "encapsulate(pk)") else {
            continue;
        };

        // (a) Wrong secret key sk2 != sk1.
        if let Some((_pk2, sk2)) = generate_distinct_keypair(session, scheme, kg, &pk1, &sk1, false)
        {
            wrong_sk_checked += 1;
            let mut db = bindings.clone();
            db.insert(sk_name.to_string(), sk2.clone());
            if bind_output_into_params(&ct1, &roles.ct, &mut db).is_ok() {
                if let Ok(ss2) = call_scheme_method(session, scheme, decaps, &db) {
                    if stdlib::values_strict_equal(&ss2, &ss1) {
                        wrong_sk_matched += 1;
                        last_sk_seed = trial_seed;
                        last_sk_trace = trace.clone();
                        last_sk_trace.push(("sk2".to_string(), sk2));
                        last_sk_trace.push(("ct".to_string(), ct1.clone()));
                        last_sk_trace.push(("ss".to_string(), ss1.clone()));
                        last_sk_trace.push(("ss2".to_string(), ss2));
                    }
                }
            }
        }

        // (b) Tampered ciphertext ct2 != ct1.
        if let Some(ct2) = tamper_value(&ct1) {
            tamper_ct_checked += 1;
            let mut db = bindings.clone();
            if bind_output_into_params(&ct2, &roles.ct, &mut db).is_ok() {
                if let Ok(ss2) = call_scheme_method(session, scheme, decaps, &db) {
                    if stdlib::values_strict_equal(&ss2, &ss1) {
                        tamper_ct_matched += 1;
                        last_ct_seed = trial_seed;
                        last_ct_trace = trace.clone();
                        last_ct_trace.push(("ct_orig".to_string(), ct1));
                        last_ct_trace.push(("ct_tampered".to_string(), ct2));
                        last_ct_trace.push(("ss".to_string(), ss1));
                        last_ct_trace.push(("ss2".to_string(), ss2));
                    }
                }
            }
        }
    }

    if wrong_sk_checked >= 3 && wrong_sk_matched == wrong_sk_checked {
        return Err((
            last_sk_seed,
            format!(
                "KEM decapsulate appears key-independent: wrong secret key sk2 != sk1 recovered identical shared secret in all {wrong_sk_matched}/{wrong_sk_checked} trials"
            ),
            last_sk_trace,
        ));
    }
    if tamper_ct_checked >= 3 && tamper_ct_matched == tamper_ct_checked {
        return Err((
            last_ct_seed,
            format!(
                "KEM decapsulate ignores ciphertext: tampered ct2 != ct recovered identical shared secret in all {tamper_ct_matched}/{tamper_ct_checked} trials"
            ),
            last_ct_trace,
        ));
    }
    Ok(())
}

fn probe_hash_negative(
    session: &mut EvalSession,
    scheme: &SchemeInfo,
    base_seed: u64,
) -> Result<(), (u64, String, Vec<(String, Value)>)> {
    let Some(hash_fn) = find_method_by_role(scheme, "hash") else {
        return Ok(());
    };
    let req_params: Vec<&proofoven_ir::schemes::MethodParamInfo> = hash_fn
        .params
        .iter()
        .filter(|p| !p.has_default)
        .collect();
    if req_params.is_empty() {
        return Ok(());
    }

    session.reset_for_trial(base_seed);
    let mut distinct_inputs: Vec<Vec<Value>> = Vec::new();
    let mut digests: Vec<Value> = Vec::new();

    for attempt in 0..24 {
        if distinct_inputs.len() >= 4 {
            break;
        }
        let mut bindings = BTreeMap::new();
        let mut dummy_trace = Vec::new();
        if sample_missing_params(hash_fn, &mut bindings, &mut dummy_trace, session).is_err() {
            break;
        }
        // On later attempts, deterministically tamper the first parameter from previous input
        // so small domains (e.g. Int / Byte / Z_n) still yield distinct inputs cleanly.
        if attempt > 0 {
            if let Some(prev) = distinct_inputs.last() {
                if let Some(first_p) = req_params.first() {
                    if let Some(cur_v) = bindings.get(&first_p.name) {
                        if stdlib::values_strict_equal(cur_v, &prev[0]) {
                            if let Some(mutated) = tamper_value(&prev[0]) {
                                bindings.insert(first_p.name.clone(), mutated);
                            }
                        }
                    }
                }
            }
        }
        let Ok(args) = build_method_args(hash_fn, &bindings) else {
            continue;
        };
        let is_dup = distinct_inputs.iter().any(|prev| {
            prev.len() == args.len()
                && prev
                    .iter()
                    .zip(args.iter())
                    .all(|(a, b)| stdlib::values_strict_equal(a, b))
        });
        if is_dup {
            continue;
        }
        let Ok(digest) = call_scheme_method(session, scheme, hash_fn, &bindings) else {
            continue;
        };
        distinct_inputs.push(args);
        digests.push(digest);
    }

    if digests.len() >= 3 && digests.iter().skip(1).all(|d| stdlib::values_strict_equal(d, &digests[0])) {
        let mut tv = Vec::new();
        for (idx, (inp, dig)) in distinct_inputs.iter().zip(digests.iter()).enumerate() {
            if let Some(first_arg) = inp.first() {
                tv.push((format!("m{}", idx + 1), first_arg.clone()));
            }
            tv.push((format!("h{}", idx + 1), dig.clone()));
        }
        return Err((
            base_seed,
            format!(
                "Hash appears constant / trivially colliding: produced identical digest {} on {} distinct inputs",
                digests[0].to_display_string(),
                digests.len()
            ),
            tv,
        ));
    }
    Ok(())
}

fn probe_commitment_negative(
    session: &mut EvalSession,
    scheme: &SchemeInfo,
    roles: &InferredRoles,
    base_seed: u64,
) -> Result<(), (u64, String, Vec<(String, Value)>)> {
    let Some(commit) = find_method_by_role(scheme, "commit") else {
        return Ok(());
    };
    let Some(opener) = find_method_by_role(scheme, "open")
        .or_else(|| find_method_by_role(scheme, "verify"))
    else {
        return Ok(());
    };
    let Some(msg_name) = roles.msg.as_deref() else {
        return Ok(());
    };
    // Only run binding negative check if the message param is also accepted by open/verify.
    if !opener.params.iter().any(|p| p.name == msg_name) {
        return Ok(());
    }
    let msg_param = commit.params.iter().find(|p| p.name == msg_name);
    let setup = find_method_by_role(scheme, "setup")
        .or_else(|| find_method_by_role(scheme, "keygen"))
        .filter(|m| {
            !m.is_alias && session.has_callable(&format!("{}.{}", scheme.qualified_name, m.name))
        });

    const TRIALS: usize = 5;
    let mut checked = 0usize;
    let mut false_accepts = 0usize;
    let mut first_fail: Option<(u64, Vec<(String, Value)>)> = None;

    for t in 0..TRIALS {
        let trial_seed = base_seed.wrapping_add((t as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        session.reset_for_trial(trial_seed);

        let mut bindings = BTreeMap::new();
        let mut trace = Vec::new();
        if let (Some(setup_m), Some(k_name)) = (setup, roles.key.as_deref()) {
            let mut sb = BTreeMap::new();
            if sample_missing_params(setup_m, &mut sb, &mut trace, session).is_err() {
                continue;
            }
            let Ok(pp) = call_scheme_method(session, scheme, setup_m, &sb) else {
                continue;
            };
            bindings.insert(k_name.to_string(), pp.clone());
            trace.push((k_name.to_string(), pp));
        }
        if sample_missing_params(commit, &mut bindings, &mut trace, session).is_err() {
            continue;
        }
        let Some(m1) = bindings.get(msg_name).cloned() else {
            continue;
        };
        let Ok(comm) = call_scheme_method(session, scheme, commit, &bindings) else {
            continue;
        };
        let m2_opt = msg_param
            .and_then(|p| sample_distinct_value(&p.canon_ty, &m1, session))
            .or_else(|| tamper_value(&m1));
        let Some(m2) = m2_opt else {
            continue;
        };
        let mut ob = bindings.clone();
        ob.insert(msg_name.to_string(), m2.clone());
        if bind_output_into_params(&comm, &roles.ct, &mut ob).is_err() {
            continue;
        }
        checked += 1;
        if let Ok(ok) = call_scheme_method(session, scheme, opener, &ob) {
            if stdlib::values_strict_equal(&ok, &Value::Bool(true)) {
                false_accepts += 1;
                if first_fail.is_none() {
                    let mut tv = trace.clone();
                    tv.push(("m_tampered".to_string(), m2));
                    tv.push(("comm".to_string(), comm));
                    first_fail = Some((trial_seed, tv));
                }
            }
        }
    }

    if checked >= 3 && false_accepts == checked {
        let (s, tv) = first_fail.unwrap_or((base_seed, Vec::new()));
        return Err((
            s,
            format!(
                "Commitment binding probe failed: open/verify accepted tampered message m2 != m in all {false_accepts}/{checked} trials"
            ),
            tv,
        ));
    }
    Ok(())
}

pub fn execute_benches(ast: &SourceFile, opts: EvalOptions) -> Result<Vec<BenchOutcome>, String> {
    let mut base = EvalSession::new(opts);
    base.load_file(ast)?;
    let defs = base.benches.clone();
    let mut outcomes = Vec::new();
    for bd in &defs {
        outcomes.extend(run_single_bench(&base, bd)?);
    }
    Ok(outcomes)
}

fn run_single_bench(base: &EvalSession, bd: &BenchDef) -> Result<Vec<BenchOutcome>, String> {
    let mut s = base.fork_with_seed(base.opts.seed);
    s.push_scope();
    let mut outcomes = Vec::new();
    for st in &bd.body {
        match &st.node {
            Stmt::Time {
                expr,
                iters,
                device,
            } => {
                let dev = device
                    .clone()
                    .unwrap_or_else(|| s.opts.device.clone());
                let mut actual_dev = dev.clone();
                let mut note = String::new();
                if dev.eq_ignore_ascii_case("gpu") {
                    actual_dev = "cpu".to_string();
                    note = " [W_GPU_FALLBACK_CPU]".to_string();
                }
                let n_iters = match iters {
                    Some(e) => s.eval_expr(e)?.as_i128()?.max(1) as usize,
                    None => 100,
                };
                // Warmup once
                s.reset_step_budget();
                let _ = s.eval_expr(expr)?;
                let t0 = Instant::now();
                let mut executed = 0usize;
                for _ in 0..n_iters {
                    s.reset_step_budget();
                    let _ = s.eval_expr(expr)?;
                    executed += 1;
                    // Guard against excessively long wall-clock benchmarks in unit test mode (> 0.5s)
                    if executed >= 10 && t0.elapsed().as_millis() > 500 {
                        break;
                    }
                }
                let elapsed_ns = t0.elapsed().as_secs_f64() * 1e9;
                let ns_per_op = elapsed_ns / (executed.max(1) as f64);
                outcomes.push(BenchOutcome {
                    name: bd.name.clone(),
                    kind: "time".to_string(),
                    summary: format!(
                        "{:.1} ns/op ({executed}/{n_iters} iters){note}",
                        ns_per_op
                    ),
                    ns_per_op: Some(ns_per_op),
                    empirical_bigo: None,
                    device: actual_dev,
                });
            }
            Stmt::BigO { target, vary } => {
                let outcome = run_bigo_sweep(&mut s, &bd.name, target, vary)?;
                outcomes.push(outcome);
            }
            Stmt::Plot { args } => {
                let summary = render_ascii_plot(&mut s, args)?;
                outcomes.push(BenchOutcome {
                    name: bd.name.clone(),
                    kind: "plot".to_string(),
                    summary,
                    ns_per_op: None,
                    empirical_bigo: None,
                    device: s.opts.device.clone(),
                });
            }
            other => {
                let _ = s.eval_stmt_cf(other).map_err(|e| e.into_error_string())?;
            }
        }
    }
    s.pop_scope();
    Ok(outcomes)
}

fn run_bigo_sweep(
    s: &mut EvalSession,
    bench_name: &str,
    target: &Spanned<Expr>,
    vary: &[(String, Spanned<Expr>)],
) -> Result<BenchOutcome, String> {
    let target_name = match &target.node {
        Expr::Ident(n) => n.clone(),
        _ => format!("{:?}", target.node),
    };
    let Some((var_name, range_expr)) = vary.first() else {
        return Ok(BenchOutcome {
            name: bench_name.to_string(),
            kind: "bigo".to_string(),
            summary: format!("{target_name}: O(1) (no vary range)"),
            ns_per_op: None,
            empirical_bigo: Some("O(1)".to_string()),
            device: s.opts.device.clone(),
        });
    };
    let range_val = s.eval_expr(range_expr)?;
    let (sizes, spec_desc) = if dist::is_range_value(&range_val) {
        let (start, end, inc, rev) = dist::range_bounds(&range_val)?;
        let sep = if inc { "..=" } else { ".." };
        let eff_end = if inc {
            end
        } else {
            end.checked_sub(1)
                .ok_or_else(|| format!("bigo: invalid vary range bound {end}"))?
        };
        if eff_end < start {
            return Err(format!(
                "bigo: vary range `{var_name}: {start}{sep}{end}` is empty or reversed (start must be <= end)"
            ));
        }
        if start < 0 {
            return Err(format!(
                "bigo: vary range `{var_name}` must have non-negative start, got {start}"
            ));
        }
        let lo = usize::try_from(start.max(1))
            .map_err(|_| format!("bigo: vary range start {start} is too large"))?;
        let hi_raw = eff_end.max(start.max(1));
        if hi_raw > MAX_BIGO_INPUT_VALUE {
            return Err(format!(
                "bigo: vary range `{var_name}` upper bound {end} exceeds maximum ({MAX_BIGO_INPUT_VALUE})"
            ));
        }
        let hi = usize::try_from(hi_raw).map_err(|_| {
            format!("bigo: vary range `{var_name}` upper bound {end} exceeds maximum ({MAX_BIGO_INPUT_VALUE})")
        })?;
        let mut pts = Vec::new();
        if lo == hi {
            pts.push(lo);
        } else {
            for k in 0..6usize {
                let frac = (k as f64) / 5.0;
                let sz = ((lo as f64) * ((hi as f64 / lo as f64).powf(frac))).round() as usize;
                let sz = sz.clamp(lo, hi);
                if pts.last().copied() != Some(sz) {
                    pts.push(sz);
                }
            }
        }
        if rev {
            pts.reverse();
        }
        (pts, format!("{start}{sep}{end}"))
    } else if let Value::List(xs) = &range_val {
        if xs.is_empty() {
            return Err(format!("bigo: vary list `{var_name}` cannot be empty"));
        }
        if (xs.len() as i128) > MAX_VARY_SPAN {
            return Err(format!(
                "bigo: vary list `{var_name}` length {} exceeds maximum ({MAX_VARY_SPAN})",
                xs.len()
            ));
        }
        let mut pts = Vec::with_capacity(xs.len());
        for item in xs {
            let n = item.as_i128().map_err(|_| {
                format!(
                    "bigo: vary list `{var_name}` must contain only integers, got {}",
                    item.type_name()
                )
            })?;
            if n < 0 {
                return Err(format!(
                    "bigo: vary list `{var_name}` values must be non-negative, got {n}"
                ));
            }
            if n > MAX_BIGO_INPUT_VALUE {
                return Err(format!(
                    "bigo: vary value {n} exceeds maximum ({MAX_BIGO_INPUT_VALUE})"
                ));
            }
            let sz = usize::try_from(n).map_err(|_| {
                format!("bigo: vary value {n} exceeds maximum ({MAX_BIGO_INPUT_VALUE})")
            })?;
            pts.push(sz);
        }
        (pts.clone(), format!("{pts:?}"))
    } else {
        return Err(format!(
            "bigo: vary `{var_name}` must be an integer range or list, got {}",
            range_val.type_name()
        ));
    };
    let mut points: Vec<(f64, f64)> = Vec::new();
    for sz in &sizes {
        let ops = measure_target_ops(s, &target_name, var_name, *sz)?;
        points.push((*sz as f64, ops as f64));
    }
    let bigo = fit_bigo(&points);
    let summary = format!(
        "{target_name} varying {var_name} in {spec_desc}: {bigo} (samples: {})",
        points
            .iter()
            .map(|(n, o)| format!("n={n:.0}:{o:.0}ops"))
            .collect::<Vec<_>>()
            .join(", ")
    );
    Ok(BenchOutcome {
        name: bench_name.to_string(),
        kind: "bigo".to_string(),
        summary,
        ns_per_op: None,
        empirical_bigo: Some(bigo),
        device: s.opts.device.clone(),
    })
}

fn measure_target_ops(
    s: &mut EvalSession,
    target: &str,
    var: &str,
    size: usize,
) -> Result<u64, String> {
    if (size as i128) > MAX_BIGO_INPUT_VALUE {
        return Err(format!(
            "bigo: probe size {size} exceeds maximum ({MAX_BIGO_INPUT_VALUE})"
        ));
    }
    let mut trial = s.fork_with_seed(s.opts.seed);
    trial.reset_step_budget();
    let before = trial.op_count;
    let res = match target {
        "caesar_enc" => {
            let pt = Value::List((0..size).map(|i| Value::Int((i % 26) as i128)).collect());
            trial.call_fn("caesar_enc", vec![pt, Value::Int(3)])
        }
        "vigenere_enc" => {
            let pt = Value::List((0..size).map(|i| Value::Int((i % 26) as i128)).collect());
            let k = Value::List(vec![Value::Int(11), Value::Int(4), Value::Int(12)]);
            trial.call_fn("vigenere_enc", vec![pt, k])
        }
        "feistel_enc" => {
            let keys = Value::List((0..size).map(|i| Value::Int(i as i128)).collect());
            let f = trial
                .lookup_var("toy_noninv_fn")
                .or_else(|| trial.lookup_var("sha_round_fn"))
                .unwrap_or(Value::BuiltinFn("SHA256".to_string()));
            let blk = Value::Tuple(vec![Value::Int(1), Value::Int(2)]);
            trial.call_fn("feistel_enc", vec![Value::Int(size as i128), f, blk, keys])
        }
        "shamir_reconstruct" => {
            let shares = Value::List(
                (1..=size)
                    .map(|i| Value::Tuple(vec![Value::Int(i as i128), Value::Int((i * 7) as i128)]))
                    .collect(),
            );
            trial.call_fn("shamir_reconstruct", vec![shares])
        }
        _ => {
            // Generic probe for user-defined targets: measure a real call at this `size`,
            // trying a scalar argument and then a list argument so both arithmetic-style
            // (`fn f(n: Int)`) and collection-style (`fn f(xs: List)`) targets work.
            let xs = Value::List((0..size).map(|i| Value::Int(i as i128)).collect());
            let candidates = [Value::Int(size as i128), xs];
            let mut last_err = None;
            let mut out = None;
            for arg in candidates {
                let mut probe = s.fork_with_seed(s.opts.seed);
                probe.reset_step_budget();
                let p_before = probe.op_count;
                match probe.call_fn(target, vec![arg]) {
                    Ok(_) => {
                        let ops = (probe.op_count - p_before).max(1);
                        out = Some(ops);
                        break;
                    }
                    Err(err) => last_err = Some(err),
                }
            }
            match out {
                Some(ops) => return Ok(ops),
                None => Err(last_err.unwrap_or_else(|| format!("undefined function: {target}"))),
            }
        }
    };
    match res {
        Ok(_) => Ok((trial.op_count - before).max(1)),
        Err(err) => Err(format!(
            "bigo: failed to measure `{target}` with `{var} = {size}`: {err}"
        )),
    }
}

fn fit_bigo(points: &[(f64, f64)]) -> String {
    if points.len() < 2 {
        return "O(1)".to_string();
    }
    let xs: Vec<f64> = points.iter().map(|(n, _)| n.max(1.0).ln()).collect();
    let ys: Vec<f64> = points.iter().map(|(_, o)| o.max(1.0).ln()).collect();
    let xm = xs.iter().sum::<f64>() / (xs.len() as f64);
    let ym = ys.iter().sum::<f64>() / (ys.len() as f64);
    let num: f64 = xs.iter().zip(ys.iter()).map(|(x, y)| (x - xm) * (y - ym)).sum();
    let den: f64 = xs.iter().map(|x| (x - xm) * (x - xm)).sum();
    let slope = if den.abs() < 1e-12 { 0.0 } else { num / den };
    if slope < 0.25 {
        "O(1)".to_string()
    } else if slope < 1.25 {
        "O(n)".to_string()
    } else if slope < 1.6 {
        "O(n log n)".to_string()
    } else if slope < 2.5 {
        "O(n^2)".to_string()
    } else {
        "O(n^3)".to_string()
    }
}

fn render_ascii_plot(s: &mut EvalSession, args: &[CallArg]) -> Result<String, String> {
    let mut xs = Vec::new();
    let mut ys = Vec::new();
    for a in args {
        let v = s.eval_expr(&a.value)?;
        if let Value::List(items) = v {
            let nums: Vec<f64> = items
                .iter()
                .filter_map(|x| crate::stdlib::value_to_f64(x).ok())
                .collect();
            match a.name.as_deref() {
                Some("xs") => xs = nums,
                Some("ys") => ys = nums,
                _ if ys.is_empty() => ys = nums,
                _ => {}
            }
        }
    }
    if ys.is_empty() {
        return Ok("(empty plot)".to_string());
    }
    let blocks = ['▁', '▂', '▃', '▄', '▅', '▆', '▇', '█'];
    let lo = ys.iter().copied().fold(f64::INFINITY, f64::min);
    let hi = ys.iter().copied().fold(f64::NEG_INFINITY, f64::max);
    let span = (hi - lo).max(1e-9);
    let spark: String = ys
        .iter()
        .map(|y| {
            let idx = (((y - lo) / span) * ((blocks.len() - 1) as f64)).round() as usize;
            blocks[idx.min(blocks.len() - 1)]
        })
        .collect();
    let x_info = if !xs.is_empty() {
        format!(" x=[{:.0}..{:.0}]", xs[0], xs[xs.len() - 1])
    } else {
        String::new()
    };
    Ok(format!("{spark} y=[{lo:.1}..{hi:.1}]{x_info}"))
}

pub fn execute_sweep(
    ast: &SourceFile,
    expr: Option<&Spanned<Expr>>,
    runs: usize,
    opts: EvalOptions,
) -> Result<SweepReport, String> {
    let mut template = EvalSession::new(opts.clone());
    template.load_file(ast)?;
    let selected_scenario = if expr.is_none() {
        if let Some(target_name) = opts.scenario_filter.as_deref() {
            let sc = template
                .scenarios
                .iter()
                .find(|s| s.name == target_name)
                .cloned()
                .ok_or_else(|| {
                    let available: Vec<&str> =
                        template.scenarios.iter().map(|s| s.name.as_str()).collect();
                    format!(
                        "scenario '{target_name}' not found (available: [{}])",
                        available.join(", ")
                    )
                })?;
            Some(sc)
        } else {
            template.scenarios.first().cloned()
        }
    } else {
        None
    };
    if expr.is_none() && selected_scenario.is_none() {
        return Err(
            "sweep requires a target: provide `--expr <Bool predicate>` or declare/select a `scenario` block"
                .to_string(),
        );
    }
    if let Some(e) = expr {
        let mut probe = template.fork_with_seed(opts.seed);
        probe.reset_step_budget();
        match probe.eval_expr(e) {
            Ok(Value::Bool(_)) => {}
            Ok(other) => {
                return Err(format!(
                    "sweep `--expr` must evaluate to Bool, got {}",
                    other.type_name()
                ));
            }
            Err(err) => {
                return Err(format!("sweep `--expr` evaluation failed: {err}"));
            }
        }
    }
    let t0 = Instant::now();
    #[cfg(feature = "parallel")]
    let results: Vec<(bool, u64)> = (0..runs)
        .into_par_iter()
        .map_init(
            || template.fork_with_seed(opts.seed),
            |s, i| {
                let seed = opts
                    .seed
                    .wrapping_add((i as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15));
                s.reset_for_trial(seed);
                let before = s.op_count;
                let ok = if let Some(e) = expr {
                    matches!(s.eval_expr(e), Ok(Value::Bool(true)))
                } else if let Some(ref sc) = selected_scenario {
                    s.run_scenario(sc).is_ok()
                } else {
                    false
                };
                (ok, s.op_count - before)
            },
        )
        .collect();
    #[cfg(not(feature = "parallel"))]
    let results: Vec<(bool, u64)> = {
        let mut s = template.fork_with_seed(opts.seed);
        (0..runs)
            .map(|i| {
                let seed = opts
                    .seed
                    .wrapping_add((i as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15));
                s.reset_for_trial(seed);
                let before = s.op_count;
                let ok = if let Some(e) = expr {
                    matches!(s.eval_expr(e), Ok(Value::Bool(true)))
                } else if let Some(ref sc) = selected_scenario {
                    s.run_scenario(sc).is_ok()
                } else {
                    false
                };
                (ok, s.op_count - before)
            })
            .collect()
    };
    let duration_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let passed = results.iter().filter(|(ok, _)| *ok).count();
    let failed = runs - passed;
    let total_ops: u64 = results.iter().map(|(_, ops)| *ops).sum();
    let mean_ops = if runs > 0 {
        (total_ops as f64) / (runs as f64)
    } else {
        0.0
    };
    let throughput_per_sec = if duration_ms > 0.0 {
        (runs as f64) / (duration_ms / 1000.0)
    } else {
        0.0
    };
    Ok(SweepReport {
        runs,
        passed,
        failed,
        mean_ops,
        duration_ms,
        throughput_per_sec,
    })
}

#[cfg(test)]
mod correctness_delta_tests {
    use super::*;

    #[test]
    fn rt_w14_05_exact_binomial_and_all_fail_guard() {
        // 4/4 failures with delta = 1/2 MUST fail (no trials < 8 loophole).
        let (rej, p) = correctness_delta_rejected(4, 4, 0.5);
        assert!(rej, "4/4 failures at delta=0.5 must be rejected (p={p})");
        assert!((p - 0.0625).abs() < 1e-12, "expected exact p=0.0625, got {p}");

        // 1/1 failure for any delta < 1 MUST fail.
        assert!(correctness_delta_rejected(1, 1, 0.99).0);

        // delta = 0: 0 failures pass, any failure fails.
        assert!(!correctness_delta_rejected(0, 100, 0.0).0);
        assert!(correctness_delta_rejected(1, 100, 0.0).0);

        // Legitimate observed rates consistent with delta remain green.
        let (rej_50, p_50) = correctness_delta_rejected(50, 100, 0.5);
        assert!(!rej_50, "50/100 at delta=0.5 must pass (p={p_50})");
        let (rej_10, p_10) = correctness_delta_rejected(10, 100, 0.1);
        assert!(!rej_10, "10/100 at delta=0.1 must pass (p={p_10})");
        let (rej_tiny, p_tiny) = correctness_delta_rejected(1, 100, 1e-3);
        assert!(!rej_tiny, "1/100 at delta=1e-3 must pass (p={p_tiny})");

        // Statistically significant excess fails (exact p < 0.05).
        let (rej_60, p_60) = correctness_delta_rejected(60, 100, 0.5);
        assert!(rej_60 && p_60 < 0.05, "60/100 at delta=0.5 must fail (p={p_60})");
        let (rej_2, p_2) = correctness_delta_rejected(2, 100, 1e-3);
        assert!(rej_2 && p_2 < 0.05, "2/100 at delta=1e-3 must fail (p={p_2})");

        // End-to-end auto-property test matching RT-W14-05 repro.
        let src = r#"level L1
@correctness(delta = 1 / 2)
@auto_test(trials = 4)
scheme AlwaysFail is SymEnc:
  fn keygen() -> Bits(64):
    return <-$ Bits(64)
  fn encrypt(pt: Bits(64), key: Bits(64)) -> Bits(64):
    r <-$ Bits(64)
    return pt xor r
  fn decrypt(ct: Bits(64), key: Bits(64)) -> Bits(64):
    return 0:64
"#;
        let ast = proofoven_syntax::parse(src).expect("parse AlwaysFail");
        let outcomes = execute_tests(&ast, EvalOptions::default()).expect("execute_tests");
        assert_eq!(outcomes.len(), 1);
        assert!(
            !outcomes[0].passed,
            "AlwaysFail (4/4 failures) with @correctness(delta=1/2) must fail: {:?}",
            outcomes[0]
        );
        assert!(
            outcomes[0]
                .error
                .as_deref()
                .is_some_and(|e| e.contains("E_SCHEME_ROUNDTRIP_FAILED"))
        );
    }
}

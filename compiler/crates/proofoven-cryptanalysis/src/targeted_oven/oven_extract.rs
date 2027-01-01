//! Extraction of concrete Mode-B targets from parsed `.oven` programs.

use super::params_io::{apply_params_multi, apply_params_single, OvenExtraction};
use super::trace_targets::targets_from_views_and_trace;
use super::value_conv::{bigint_from_value, ecdsa_sample_from_value, map_big, target_from_value};
use crate::targeted::{
    ConcreteTarget, CustomSBoxTarget, DiscreteLogTarget, EcdsaHnpTarget, EcdsaSample,
    RsaKeyTarget, RsaModuliTarget,
};
use num_bigint::BigInt;
use proofoven_eval::{EvalOptions, EvalSession, Value};
use proofoven_syntax::SourceFile;
use std::collections::BTreeMap;

fn extract_from_sboxes(session: &EvalSession) -> Vec<ConcreteTarget> {
    let mut out = Vec::new();
    for (name, def) in &session.sboxes {
        if let Some(table) = &def.table
            && table.len() >= 4
            && table.iter().all(|v| (0..=255).contains(v))
        {
            out.push(ConcreteTarget::CustomSBox(CustomSBoxTarget {
                label: Some(name.clone()),
                name: name.clone(),
                table: table.iter().map(|v| *v as u8).collect(),
                rounds: None,
                branch_number: None,
            }));
        }
    }
    out
}

fn looks_like_structured_target(m: &BTreeMap<String, Value>) -> bool {
    let has = |k: &str| m.contains_key(k);
    (has("n") && has("e"))
        || (has("n") && has("c1") && has("e1") && has("c2") && has("e2"))
        || (has("e") && has("pairs"))
        || (has("g") && has("h") && has("p"))
        || (has("a") && has("b") && has("q"))
        || (has("table") && m.len() <= 5)
        || (has("moduli") && m.len() <= 3)
        || (has("samples") && (has("curve_order_q") || has("q")))
        || (has("signatures") && (has("curve_order_q") || has("q")))
}

fn collect_from_globals(session: &EvalSession) -> Vec<ConcreteTarget> {
    let mut out = Vec::new();
    let Some(root) = session.scopes.first() else {
        return out;
    };
    let mut globals: BTreeMap<String, Value> = root.clone();
    for (k, v) in session.lookup_sample_globals() {
        globals.entry(k).or_insert(v);
    }
    for (name, val) in &globals {
        if matches!(
            val,
            Value::Closure { .. } | Value::BuiltinFn(_) | Value::ProtocolRef(_)
        ) {
            continue;
        }
        if let Value::Map(m) = val {
            if m.get("kind").is_some() || looks_like_structured_target(m) {
                if let Some(mut t) = target_from_value(val) {
                    if t.label().is_none() {
                        match &mut t {
                            ConcreteTarget::RsaKey(k) => k.label = Some(name.clone()),
                            ConcreteTarget::DiscreteLog(k) => k.label = Some(name.clone()),
                            ConcreteTarget::EcdsaHnp(k) => k.label = Some(name.clone()),
                            ConcreteTarget::SmallLwe(k) => k.label = Some(name.clone()),
                            ConcreteTarget::CustomSBox(k) => k.label = Some(name.clone()),
                            ConcreteTarget::RsaBroadcast(k) => k.label = Some(name.clone()),
                            ConcreteTarget::RsaCommonModulus(k) => k.label = Some(name.clone()),
                            ConcreteTarget::RsaModuli(k) => k.label = Some(name.clone()),
                        }
                    }
                    out.push(t);
                }
            }
        }
    }
    // Grouped top-level scalar constants commonly used in examples.
    // Require explicit domain-prefixed names (`rsa_n`/`rsa_e`) so unrelated
    // generic constants `N`/`e` are never misclassified as RSA parameters.
    let big = |key: &str| globals.get(key).and_then(bigint_from_value);
    if let (Some(n), Some(e)) = (big("rsa_n"), big("rsa_e")) {
        let mut t = RsaKeyTarget::public(n, e);
        t.label = Some("rsa_key".to_string());
        t.c = big("rsa_c");
        t.p = big("rsa_p");
        t.q = big("rsa_q");
        t.d = big("rsa_d");
        t.dp = big("rsa_dp");
        t.dq = big("rsa_dq");
        t.qinv = big("rsa_qinv");
        out.push(ConcreteTarget::RsaKey(t));
    }
    if let (Some(g), Some(h), Some(p)) = (big("dlog_g"), big("dlog_h"), big("dlog_p")) {
        out.push(ConcreteTarget::DiscreteLog(DiscreteLogTarget {
            label: Some("dlog".to_string()),
            g,
            h,
            p,
            order: big("dlog_order"),
            order_bound: big("dlog_order_bound").and_then(|x| u64::try_from(&x).ok()),
        }));
    }
    if let Some(Value::List(moduli)) = globals.get("rsa_moduli") {
        let mods: Option<Vec<BigInt>> = moduli.iter().map(bigint_from_value).collect();
        if let Some(moduli) = mods {
            out.push(ConcreteTarget::RsaModuli(RsaModuliTarget {
                label: Some("rsa_moduli".to_string()),
                moduli,
            }));
        }
    }
    out
}

/// Extract Mode-B targets from a parsed `.oven` file. If `selector` names a
/// scenario, that scenario is executed deterministically and its views/trace
/// are searched for concrete key/signature material. If `selector` names a
/// variable or S-box, that symbol is targeted.
pub fn extract_targets_from_oven(
    ast: &SourceFile,
    mut opts: EvalOptions,
    selector: Option<&str>,
    params: &BTreeMap<String, String>,
) -> Result<OvenExtraction, String> {
    if opts.max_steps == 0 {
        opts.max_steps = 5_000_000;
    }
    let mut session = EvalSession::new(opts);
    session.load_file(ast)?;
    let mut extraction = OvenExtraction::default();

    if let Some(sel) = selector {
        let sel_clean = sel
            .strip_prefix("scenario:")
            .or_else(|| sel.strip_prefix("sbox:"))
            .or_else(|| sel.strip_prefix("const:"))
            .unwrap_or(sel);
        let scenario_match = session
            .scenarios
            .iter()
            .find(|s| s.name == sel_clean)
            .cloned();
        if let Some(scenario) = scenario_match {
            let result_val = session.run_scenario(&scenario)?;
            extraction.scenario = Some(scenario.name.clone());
            extraction.party_views = session.party_views.clone();
            extraction.trace = session.trace.clone();
            let mut from_run =
                targets_from_views_and_trace(&extraction.party_views, &extraction.trace, params)?;
            if let Some(t) = target_from_value(&result_val) {
                from_run.push(t);
            } else if let Value::List(items) = &result_val {
                for item in items {
                    if let Some(t) = target_from_value(item) {
                        from_run.push(t);
                    }
                }
            } else if let Value::Map(m) = &result_val {
                // Scenario may return a wrapper containing `samples`/`signatures`
                // plus curve order; normalize it into an ECDSA target.
                if let Some(t) = target_from_value(&result_val) {
                    from_run.push(t);
                } else if let (Some(q), Some(Value::List(items))) = (
                    map_big(m, "curve_order_q").or_else(|| map_big(m, "q")),
                    m.get("samples").or_else(|| m.get("signatures")),
                ) {
                    let samples: Vec<EcdsaSample> = items
                        .iter()
                        .filter_map(ecdsa_sample_from_value)
                        .collect();
                    if !samples.is_empty() {
                        from_run.push(ConcreteTarget::EcdsaHnp(EcdsaHnpTarget {
                            label: Some(scenario.name.clone()),
                            curve_order_q: q,
                            samples,
                            leaked_msb_bits: params
                                .get("leaked_msb_bits")
                                .and_then(|v| v.trim().parse().ok()),
                            leaked_lsb_bits: params
                                .get("leaked_lsb_bits")
                                .and_then(|v| v.trim().parse().ok()),
                            public_key: None,
                            bkz_block_size: params
                                .get("bkz_block_size")
                                .and_then(|v| v.trim().parse().ok()),
                        }));
                    }
                }
            }
            extraction.targets = dedup_targets(from_run);
            if extraction.targets.is_empty() {
                return Err(format!(
                    "scenario `{sel}` executed but no concrete target could be extracted from its result/trace/views"
                ));
            }
        } else if let Some(def) = session.sboxes.get(sel_clean) {
            if let Some(table) = &def.table
                && table.len() >= 4
                && table.iter().all(|v| (0..=255).contains(v))
            {
                extraction.targets.push(ConcreteTarget::CustomSBox(CustomSBoxTarget {
                    label: Some(sel_clean.to_string()),
                    name: sel_clean.to_string(),
                    table: table.iter().map(|v| *v as u8).collect(),
                    rounds: None,
                    branch_number: None,
                }));
            } else {
                return Err(format!("S-box `{sel}` has no concrete literal table"));
            }
        } else if let Some(val) = session.lookup_var(sel_clean) {
            if let Some(mut t) = target_from_value(&val) {
                if t.label().is_none() {
                    match &mut t {
                        ConcreteTarget::RsaKey(k) => k.label = Some(sel_clean.to_string()),
                        ConcreteTarget::DiscreteLog(k) => k.label = Some(sel_clean.to_string()),
                        ConcreteTarget::EcdsaHnp(k) => k.label = Some(sel_clean.to_string()),
                        ConcreteTarget::SmallLwe(k) => k.label = Some(sel_clean.to_string()),
                        ConcreteTarget::CustomSBox(k) => k.label = Some(sel_clean.to_string()),
                        ConcreteTarget::RsaBroadcast(k) => k.label = Some(sel_clean.to_string()),
                        ConcreteTarget::RsaCommonModulus(k) => k.label = Some(sel_clean.to_string()),
                        ConcreteTarget::RsaModuli(k) => k.label = Some(sel_clean.to_string()),
                    }
                }
                extraction.targets.push(t);
            } else if let Value::List(items) = &val {
                for item in items {
                    if let Some(t) = target_from_value(item) {
                        extraction.targets.push(t);
                    }
                }
            } else if let Value::PartyViewVal(pv) = &val {
                let mut views = BTreeMap::new();
                views.insert(pv.party.clone(), pv.clone());
                extraction.party_views = views;
                extraction.targets = targets_from_views_and_trace(&extraction.party_views, &[], params)?;
            }
            if extraction.targets.is_empty() {
                return Err(format!(
                    "symbol `{sel}` is not a recognized concrete target (expected RSA/DLP/ECDSA/LWE/S-box map)"
                ));
            }
        } else {
            let mut available: Vec<String> = session.scopes.first().map(|m| m.keys().cloned().collect()).unwrap_or_default();
            available.extend(session.scenarios.iter().map(|s| format!("scenario:{}", s.name)));
            available.extend(session.sboxes.keys().map(|s| format!("sbox:{s}")));
            available.sort();
            available.dedup();
            return Err(format!(
                "target/candidate `{sel}` not found in `.oven` file (available: {})",
                available.join(", ")
            ));
        }
    } else {
        extraction.targets = collect_from_globals(&session);
        extraction.targets.extend(extract_from_sboxes(&session));
        extraction.party_views = session.party_views.clone();
        extraction.trace = session.trace.clone();
    }

    extraction.targets = dedup_targets(std::mem::take(&mut extraction.targets));
    if extraction.targets.len() == 1 {
        apply_params_single(&mut extraction.targets[0], params)?;
    } else {
        apply_params_multi(&mut extraction.targets, params)?;
    }
    Ok(extraction)
}

pub(super) fn dedup_targets(targets: Vec<ConcreteTarget>) -> Vec<ConcreteTarget> {
    let mut out: Vec<ConcreteTarget> = Vec::new();
    for t in targets {
        if !out.contains(&t) {
            out.push(t);
        }
    }
    out
}

// Helper trait via extension to access root scope variables without adding a
// public API to `proofoven-eval`.
trait SessionGlobalsExt {
    fn lookup_sample_globals(&self) -> BTreeMap<String, Value>;
}

impl SessionGlobalsExt for EvalSession {
    fn lookup_sample_globals(&self) -> BTreeMap<String, Value> {
        // `scopes[0]` is already scanned by the caller; this hook exists for
        // forward compatibility with future evaluator scope layouts.
        BTreeMap::new()
    }
}


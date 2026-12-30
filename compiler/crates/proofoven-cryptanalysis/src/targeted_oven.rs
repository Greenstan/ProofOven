//! Extraction of concrete Mode-B cryptanalysis targets from `target.json`,
//! `.oven` programs (constants, scenarios, S-box declarations), and execution
//! traces (`.oventrace.jsonl` v1 legacy events and v2 structured records).

use crate::targeted::{
    apply_target_params, parse_bigint, parse_candidates_json, parse_targets_json, ConcreteTarget,
    CustomSBoxTarget, DiscreteLogTarget, EcdsaHnpTarget, EcdsaPublicKey, EcdsaSample, KeyCandidate,
    RsaBroadcastTarget, RsaCommonModulusTarget, RsaCongruence, RsaKeyTarget, RsaModuliTarget,
    SmallLweTarget,
};
use num_bigint::BigInt;
use num_traits::{ToPrimitive, Zero};
use proofoven_eval::{EvalOptions, EvalSession, PartyView, TraceEvent, Value};
use proofoven_syntax::SourceFile;
use serde::{Deserialize, Serialize};
use serde_json::Value as JsonValue;
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TargetDocument {
    pub targets: Vec<ConcreteTarget>,
    #[serde(default)]
    pub candidates: Option<Vec<KeyCandidate>>,
}

#[derive(Debug, Clone, Default)]
pub struct OvenExtraction {
    pub targets: Vec<ConcreteTarget>,
    pub party_views: BTreeMap<String, PartyView>,
    pub trace: Vec<TraceEvent>,
    pub scenario: Option<String>,
}

fn kind_param_keys(kind: &str) -> &'static [&'static str] {
    match kind {
        "rsa_key" => &[
            "n", "e", "c", "p", "q", "d", "dp", "dq", "qinv", "primes", "factors",
            "faulty_signature", "signature", "message", "related_c", "related_delta",
            "pad_bits", "message_prefix", "message_prefix_shift",
        ],
        "rsa_broadcast" => &["e"],
        "rsa_common_modulus" => &["n", "c1", "e1", "c2", "e2"],
        "rsa_moduli" => &["moduli"],
        "discrete_log" => &["g", "h", "p", "order", "order_bound"],
        "ecdsa_hnp" => &[
            "curve_order_q",
            "q",
            "leaked_msb_bits",
            "leaked_lsb_bits",
            "bkz_block_size",
        ],
        "small_lwe" => &["q", "error_bound", "secret_bound", "block_size"],
        "custom_sbox" => &["table", "rounds", "branch_number"],
        _ => &[],
    }
}

/// Apply CLI `--param` overrides across one or more targets. Each key must be
/// accepted by a unique target; ambiguous or unknown keys are rejected.
pub fn apply_params_multi(
    targets: &mut [ConcreteTarget],
    params: &BTreeMap<String, String>,
) -> Result<(), String> {
    if params.is_empty() || targets.is_empty() {
        return Ok(());
    }
    let mut per_target: Vec<BTreeMap<String, String>> = vec![BTreeMap::new(); targets.len()];
    for (key, value) in params {
        let matching: Vec<usize> = targets
            .iter()
            .enumerate()
            .filter(|(_, t)| kind_param_keys(t.kind_name()).contains(&key.as_str()))
            .map(|(i, _)| i)
            .collect();
        match matching.as_slice() {
            [] => {
                return Err(format!(
                    "unknown --param key(s) for extracted target set: {key}"
                ));
            }
            [idx] => {
                per_target[*idx].insert(key.clone(), value.clone());
            }
            _ => {
                return Err(format!(
                    "ambiguous --param `{key}`: accepted by {} targets; select a single target or use target.json",
                    matching.len()
                ));
            }
        }
    }
    for (target, subset) in targets.iter_mut().zip(per_target) {
        if !subset.is_empty() {
            apply_target_params(target, &subset)?;
        }
    }
    Ok(())
}

fn apply_params_single(
    target: &mut ConcreteTarget,
    params: &BTreeMap<String, String>,
) -> Result<(), String> {
    apply_target_params(target, params)
}

/// Load `target.json` (single target, `{ "targets": [...] }`, candidate list,
/// or a JSON array). Params are applied to supplied targets.
pub fn load_target_document(
    path: &Path,
    params: &BTreeMap<String, String>,
) -> Result<TargetDocument, String> {
    let raw = fs::read_to_string(path)
        .map_err(|e| format!("failed to read target file `{}`: {e}", path.display()))?;
    let value: JsonValue = serde_json::from_str(&raw)
        .map_err(|e| format!("invalid target JSON `{}`: {e}", path.display()))?;
    let has_candidates = value.get("candidates").is_some()
        || value.as_array().is_some_and(|arr| {
            arr.first().is_some_and(|item| item.get("target").is_some())
        });
    if has_candidates {
        let mut candidates = parse_candidates_json(&raw)?;
        let mut targets: Vec<ConcreteTarget> = candidates.iter().map(|c| c.target.clone()).collect();
        apply_params_multi(&mut targets, params)?;
        for (c, t) in candidates.iter_mut().zip(targets.into_iter()) {
            c.target = t;
        }
        return Ok(TargetDocument {
            targets: candidates.iter().map(|c| c.target.clone()).collect(),
            candidates: Some(candidates),
        });
    }
    let mut targets = parse_targets_json(&raw)?;
    if targets.is_empty() {
        return Err(format!("target file `{}` contains no targets", path.display()));
    }
    if targets.len() == 1 {
        apply_params_single(&mut targets[0], params)?;
    } else {
        apply_params_multi(&mut targets, params)?;
    }
    Ok(TargetDocument {
        targets,
        candidates: None,
    })
}

// ---------------------------------------------------------------------------
// Value <-> JSON / target conversion
// ---------------------------------------------------------------------------

pub fn value_to_json(v: &Value) -> JsonValue {
    match v {
        Value::Unit => JsonValue::Null,
        Value::Bool(b) => JsonValue::Bool(*b),
        Value::Byte(b) => JsonValue::from(*b),
        Value::Int(n) => serde_json::json!(n),
        Value::BigInt(b) => JsonValue::String(format!("0x{:x}", b)),
        Value::Float(f) => serde_json::json!(f),
        Value::Str(s) => JsonValue::String(s.clone()),
        Value::Bytes(bs) => {
            let mut s = String::from("0x");
            for b in bs {
                s.push_str(&format!("{b:02x}"));
            }
            JsonValue::String(s)
        }
        Value::GfElem { val, .. } => serde_json::json!(val),
        Value::ModInt { val, .. } => JsonValue::String(format!("0x{:x}", val)),
        Value::Matrix {
            rows,
            cols,
            data,
            ..
        } => {
            let mut out = Vec::with_capacity(*rows);
            for r in 0..*rows {
                let mut row = Vec::with_capacity(*cols);
                for c in 0..*cols {
                    if let Some(x) = data.get(r * cols + c) {
                        row.push(value_to_json(x));
                    }
                }
                out.push(JsonValue::Array(row));
            }
            JsonValue::Array(out)
        }
        Value::Lattice(lat) => {
            let rows: Vec<JsonValue> = lat
                .rows()
                .into_iter()
                .map(|r| {
                    JsonValue::Array(
                        r.into_iter()
                            .map(|x| JsonValue::String(x.to_string()))
                            .collect(),
                    )
                })
                .collect();
            let mut obj = serde_json::Map::new();
            obj.insert("rank".to_string(), serde_json::json!(lat.rank));
            obj.insert("dim".to_string(), serde_json::json!(lat.dim));
            if let Some(q) = &lat.modulus {
                obj.insert("modulus".to_string(), JsonValue::String(q.to_string()));
            }
            obj.insert("basis".to_string(), JsonValue::Array(rows));
            JsonValue::Object(obj)
        }
        Value::List(xs) | Value::Tuple(xs) | Value::Set(xs) => {
            JsonValue::Array(xs.iter().map(value_to_json).collect())
        }
        Value::Map(m) => {
            let mut obj = serde_json::Map::new();
            for (k, val) in m {
                if k == "__type" {
                    continue;
                }
                obj.insert(k.clone(), value_to_json(val));
            }
            JsonValue::Object(obj)
        }
        Value::PartyViewVal(_)
        | Value::Closure { .. }
        | Value::BuiltinFn(_)
        | Value::Inverse { .. }
        | Value::ProtocolRef(_) => JsonValue::Null,
    }
}

fn map_big(map: &BTreeMap<String, Value>, key: &str) -> Option<BigInt> {
    match map.get(key)? {
        Value::BigInt(b) => Some(b.clone()),
        Value::Int(n) => Some(BigInt::from(*n)),
        Value::Byte(b) => Some(BigInt::from(*b)),
        Value::Str(s) => parse_bigint(s).ok(),
        Value::ModInt { val, .. } => Some(val.clone()),
        _ => None,
    }
}

fn map_str<'a>(map: &'a BTreeMap<String, Value>, key: &str) -> Option<&'a str> {
    match map.get(key)? {
        Value::Str(s) => Some(s.as_str()),
        _ => None,
    }
}

fn partial_hint_from_value(v: &Value) -> Option<crate::targeted::PartialPrimeHint> {
    let Value::Map(m) = v else { return None };
    Some(crate::targeted::PartialPrimeHint {
        bits: map_big(m, "bits").and_then(|b| b.to_usize())?,
        value: map_big(m, "value")?,
        p_bits: map_big(m, "p_bits").and_then(|b| b.to_usize()),
    })
}

fn ecdsa_hnp_from_map(m: &BTreeMap<String, Value>) -> Option<EcdsaHnpTarget> {
    let q = map_big(m, "curve_order_q").or_else(|| map_big(m, "q"))?;
    let items = match m.get("samples").or_else(|| m.get("signatures"))? {
        Value::List(items) => items,
        _ => return None,
    };
    let samples: Vec<EcdsaSample> = items
        .iter()
        .filter_map(ecdsa_sample_from_value)
        .collect();
    if samples.is_empty() {
        return None;
    }
    let mut public_key = None;
    if let Some(Value::Map(pm)) = m.get("public_key") {
        public_key = Some(EcdsaPublicKey {
            curve: map_str(pm, "curve").unwrap_or("P256").to_string(),
            x: map_big(pm, "x"),
            y: map_big(pm, "y"),
            exp: map_big(pm, "exp"),
            inf: matches!(pm.get("inf"), Some(Value::Bool(true))),
        });
    }
    Some(EcdsaHnpTarget {
        label: map_str(m, "label").map(str::to_string),
        curve_order_q: q,
        samples,
        leaked_msb_bits: map_big(m, "leaked_msb_bits").and_then(|b| b.to_usize()),
        leaked_lsb_bits: map_big(m, "leaked_lsb_bits").and_then(|b| b.to_usize()),
        public_key,
        bkz_block_size: map_big(m, "bkz_block_size").and_then(|b| b.to_usize()),
    })
}

fn rsa_key_from_map(m: &BTreeMap<String, Value>) -> Option<RsaKeyTarget> {
    let n = map_big(m, "n")?;
    let e = map_big(m, "e")?;
    let mut t = RsaKeyTarget::public(n, e);
    t.label = map_str(m, "label").map(str::to_string);
    t.c = map_big(m, "c");
    t.p = map_big(m, "p");
    t.q = map_big(m, "q");
    t.d = map_big(m, "d");
    t.dp = map_big(m, "dp");
    t.dq = map_big(m, "dq");
    t.qinv = map_big(m, "qinv");
    if let Some(Value::List(items)) = m.get("primes").or_else(|| m.get("factors")) {
        t.primes = items.iter().filter_map(bigint_from_value).collect();
    }
    t.partial_p_msb = m.get("partial_p_msb").and_then(partial_hint_from_value);
    t.partial_p_lsb = m.get("partial_p_lsb").and_then(partial_hint_from_value);
    t.partial_d_msb = m.get("partial_d_msb").and_then(partial_hint_from_value);
    t.partial_d_lsb = m.get("partial_d_lsb").and_then(partial_hint_from_value);
    t.partial_dp_msb = m.get("partial_dp_msb").and_then(partial_hint_from_value);
    t.partial_dp_lsb = m.get("partial_dp_lsb").and_then(partial_hint_from_value);
    t.partial_dq_msb = m.get("partial_dq_msb").and_then(partial_hint_from_value);
    t.partial_dq_lsb = m.get("partial_dq_lsb").and_then(partial_hint_from_value);
    t.faulty_signature = map_big(m, "faulty_signature").or_else(|| map_big(m, "faulty_s"));
    t.signature = map_big(m, "signature").or_else(|| map_big(m, "s"));
    t.message = map_big(m, "message").or_else(|| map_big(m, "m"));
    t.related_c = map_big(m, "related_c").or_else(|| map_big(m, "c2"));
    t.related_delta = map_big(m, "related_delta").or_else(|| map_big(m, "delta"));
    t.pad_bits = map_big(m, "pad_bits").and_then(|b| b.to_usize());
    t.message_prefix = map_big(m, "message_prefix").or_else(|| map_big(m, "prefix"));
    t.message_prefix_shift = map_big(m, "message_prefix_shift")
        .or_else(|| map_big(m, "prefix_shift"))
        .and_then(|b| b.to_usize());
    Some(t)
}

fn rsa_broadcast_from_map(m: &BTreeMap<String, Value>) -> Option<RsaBroadcastTarget> {
    let e = map_big(m, "e")?.to_u32()?;
    let items = match m.get("pairs")? {
        Value::List(xs) => xs,
        _ => return None,
    };
    let mut pairs = Vec::new();
    for item in items {
        let Value::Map(pm) = item else { return None };
        pairs.push(RsaCongruence {
            c: map_big(pm, "c")?,
            n: map_big(pm, "n")?,
            a: map_big(pm, "a"),
            b: map_big(pm, "b"),
        });
    }
    Some(RsaBroadcastTarget {
        label: map_str(m, "label").map(str::to_string),
        e,
        pairs,
    })
}

fn rsa_common_modulus_from_map(m: &BTreeMap<String, Value>) -> Option<RsaCommonModulusTarget> {
    Some(RsaCommonModulusTarget {
        label: map_str(m, "label").map(str::to_string),
        n: map_big(m, "n")?,
        c1: map_big(m, "c1")?,
        e1: map_big(m, "e1")?,
        c2: map_big(m, "c2")?,
        e2: map_big(m, "e2")?,
    })
}

/// Try to interpret an evaluated `.oven` value as a concrete target.
pub fn target_from_value(v: &Value) -> Option<ConcreteTarget> {
    let Value::Map(m) = v else {
        return None;
    };
    if let Some(kind) = map_str(m, "kind") {
        return match kind {
            "rsa_key" => rsa_key_from_map(m).map(ConcreteTarget::RsaKey),
            "rsa_broadcast" => rsa_broadcast_from_map(m).map(ConcreteTarget::RsaBroadcast),
            "rsa_common_modulus" => {
                rsa_common_modulus_from_map(m).map(ConcreteTarget::RsaCommonModulus)
            }
            "rsa_moduli" => {
                let moduli = bigint_list_from_value(m.get("moduli")?)?;
                Some(ConcreteTarget::RsaModuli(RsaModuliTarget {
                    label: map_str(m, "label").map(str::to_string),
                    moduli,
                }))
            }
            "discrete_log" => Some(ConcreteTarget::DiscreteLog(DiscreteLogTarget {
                label: map_str(m, "label").map(str::to_string),
                g: map_big(m, "g")?,
                h: map_big(m, "h")?,
                p: map_big(m, "p")?,
                order: map_big(m, "order"),
                order_bound: map_big(m, "order_bound").and_then(|b| b.to_u64()),
            })),
            "ecdsa_hnp" => ecdsa_hnp_from_map(m).map(ConcreteTarget::EcdsaHnp),
            "small_lwe" => {
                let a = bigint_matrix_from_value(m.get("a")?)?;
                let b = bigint_list_from_value(m.get("b")?)?;
                Some(ConcreteTarget::SmallLwe(SmallLweTarget {
                    label: map_str(m, "label").map(str::to_string),
                    a,
                    b,
                    q: map_big(m, "q")?,
                    error_bound: map_big(m, "error_bound"),
                    secret_bound: map_big(m, "secret_bound"),
                    block_size: map_big(m, "block_size").and_then(|x| x.to_usize()),
                }))
            }
            "custom_sbox" => {
                let Value::List(table_vals) = m.get("table")? else {
                    return None;
                };
                let table: Option<Vec<u8>> = table_vals
                    .iter()
                    .map(|x| bigint_from_value(x).and_then(|b| b.to_u8()))
                    .collect();
                let table = table?;
                if table.len() < 4 {
                    return None;
                }
                Some(ConcreteTarget::CustomSBox(CustomSBoxTarget {
                    label: map_str(m, "label").map(str::to_string),
                    name: map_str(m, "name").unwrap_or("custom_sbox").to_string(),
                    table,
                    rounds: map_big(m, "rounds").and_then(|x| x.to_usize()),
                    branch_number: map_big(m, "branch_number").and_then(|x| x.to_usize()),
                }))
            }
            _ => None,
        };
    }
    // Inferred shapes.
    if let Some(t) = rsa_common_modulus_from_map(m) {
        return Some(ConcreteTarget::RsaCommonModulus(t));
    }
    if let Some(t) = rsa_broadcast_from_map(m) {
        return Some(ConcreteTarget::RsaBroadcast(t));
    }
    if let Some(moduli_val) = m.get("moduli")
        && let Some(moduli) = bigint_list_from_value(moduli_val)
    {
        return Some(ConcreteTarget::RsaModuli(RsaModuliTarget {
            label: map_str(m, "label").map(str::to_string),
            moduli,
        }));
    }
    if let Some(t) = rsa_key_from_map(m) {
        return Some(ConcreteTarget::RsaKey(t));
    }
    if let (Some(g), Some(h), Some(p)) = (map_big(m, "g"), map_big(m, "h"), map_big(m, "p")) {
        return Some(ConcreteTarget::DiscreteLog(DiscreteLogTarget {
            label: map_str(m, "label").map(str::to_string),
            g,
            h,
            p,
            order: map_big(m, "order"),
            order_bound: map_big(m, "order_bound").and_then(|b| u64::try_from(&b).ok()),
        }));
    }
    if let Some(t) = ecdsa_hnp_from_map(m) {
        return Some(ConcreteTarget::EcdsaHnp(t));
    }
    if let (Some(a_val), Some(b_val), Some(q)) =
        (m.get("a"), m.get("b"), map_big(m, "q"))
    {
        let a = bigint_matrix_from_value(a_val)?;
        let b = bigint_list_from_value(b_val)?;
        return Some(ConcreteTarget::SmallLwe(SmallLweTarget {
            label: map_str(m, "label").map(str::to_string),
            a,
            b,
            q,
            error_bound: map_big(m, "error_bound"),
            secret_bound: map_big(m, "secret_bound"),
            block_size: map_big(m, "block_size").and_then(|x| usize::try_from(&x).ok()),
        }));
    }
    if let Some(Value::List(table)) = m.get("table") {
        let bytes: Option<Vec<u8>> = table
            .iter()
            .map(|x| {
                let n = match x {
                    Value::Int(i) => u8::try_from(*i).ok(),
                    Value::Byte(b) => Some(*b),
                    _ => None,
                };
                n
            })
            .collect();
        if let Some(table) = bytes
            && table.len() >= 4
        {
            return Some(ConcreteTarget::CustomSBox(CustomSBoxTarget {
                label: map_str(m, "label").map(str::to_string),
                name: map_str(m, "name").unwrap_or("custom_sbox").to_string(),
                table,
                rounds: map_big(m, "rounds").and_then(|x| usize::try_from(&x).ok()),
                branch_number: map_big(m, "branch_number")
                    .and_then(|x| usize::try_from(&x).ok()),
            }));
        }
    }
    None
}

fn ecdsa_sample_from_value(v: &Value) -> Option<EcdsaSample> {
    let Value::Map(m) = v else {
        return None;
    };
    let r = map_big(m, "r")?;
    let s = map_big(m, "s")?;
    let z = map_big(m, "z").or_else(|| map_big(m, "h"))?;
    let leaked_value = map_big(m, "leaked_value")
        .or_else(|| map_big(m, "leak"))
        .or_else(|| map_big(m, "leaked"))
        .or_else(|| map_big(m, "known"));
    Some(EcdsaSample {
        r,
        s,
        z,
        leaked_value,
    })
}

fn bigint_list_from_value(v: &Value) -> Option<Vec<BigInt>> {
    match v {
        Value::List(xs) => xs.iter().map(bigint_from_value).collect(),
        _ => None,
    }
}

fn bigint_matrix_from_value(v: &Value) -> Option<Vec<Vec<BigInt>>> {
    match v {
        Value::List(rows) => rows
            .iter()
            .map(|r| bigint_list_from_value(r))
            .collect(),
        _ => None,
    }
}

fn bigint_from_value(v: &Value) -> Option<BigInt> {
    match v {
        Value::BigInt(b) => Some(b.clone()),
        Value::Int(n) => Some(BigInt::from(*n)),
        Value::Byte(b) => Some(BigInt::from(*b)),
        Value::Str(s) => parse_bigint(s).ok(),
        Value::ModInt { val, .. } => Some(val.clone()),
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// `.oven` extraction
// ---------------------------------------------------------------------------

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

fn dedup_targets(targets: Vec<ConcreteTarget>) -> Vec<ConcreteTarget> {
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

// ---------------------------------------------------------------------------
// Trace v1/v2 parsing and target extraction
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TraceMetaV2 {
    pub version: u32,
    pub record: String,
    #[serde(default)]
    pub file: Option<String>,
    #[serde(default)]
    pub seed: Option<String>,
    #[serde(default)]
    pub events: usize,
    #[serde(default)]
    pub party_views: usize,
}

/// Parse a trace JSONL file (supports both legacy raw `TraceEvent` lines and
/// v2 structured records: `meta`, `event`, `party_view`).
pub fn parse_trace_jsonl(raw: &str) -> Result<(Option<TraceMetaV2>, Vec<TraceEvent>, BTreeMap<String, PartyView>), String> {
    let mut meta = None;
    let mut events = Vec::new();
    let mut views = BTreeMap::new();
    for (idx, line) in raw.lines().enumerate() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let value: JsonValue = serde_json::from_str(trimmed)
            .map_err(|e| format!("trace line {}: invalid JSON: {e}", idx + 1))?;
        let record = value.get("record").and_then(|v| v.as_str()).map(str::to_string);
        match record.as_deref() {
            Some("meta") => {
                let m: TraceMetaV2 = serde_json::from_value(value)
                    .map_err(|e| format!("trace line {}: invalid meta record: {e}", idx + 1))?;
                meta = Some(m);
            }
            Some("party_view") => {
                let view_val = value.get("view").cloned().unwrap_or(value.clone());
                let pv: PartyView = serde_json::from_value(view_val)
                    .map_err(|e| format!("trace line {}: invalid party_view record: {e}", idx + 1))?;
                views.insert(pv.party.clone(), pv);
            }
            Some("event") => {
                // Event fields are flattened alongside `record`/`version`.
                let ev: TraceEvent = serde_json::from_value(value)
                    .map_err(|e| format!("trace line {}: invalid event record: {e}", idx + 1))?;
                events.push(ev);
            }
            _ => {
                // Legacy raw TraceEvent line.
                let ev: TraceEvent = serde_json::from_value(value)
                    .map_err(|e| format!("trace line {}: invalid legacy event: {e}", idx + 1))?;
                events.push(ev);
            }
        }
    }
    Ok((meta, events, views))
}

fn partial_hint_from_text(s: &str) -> Option<crate::targeted::PartialPrimeHint> {
    let map = scan_named_map(s)?;
    Some(crate::targeted::PartialPrimeHint {
        bits: map.get("bits").and_then(|x| x.trim().parse().ok())?,
        value: map.get("value").and_then(|x| parse_bigint(x).ok())?,
        p_bits: map
            .get("p_bits")
            .and_then(|x| x.trim().parse().ok()),
    })
}

fn split_top_level_kv(part: &str) -> Option<(&str, &str)> {
    let mut depth = 0i32;
    let mut in_quote: Option<char> = None;
    let mut escaped = false;
    for (idx, ch) in part.char_indices() {
        if let Some(q) = in_quote {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == q {
                in_quote = None;
            }
            continue;
        }
        match ch {
            '"' | '\'' => in_quote = Some(ch),
            '{' | '[' | '(' => depth += 1,
            '}' | ']' | ')' => depth -= 1,
            ':' | '=' if depth == 0 => {
                return Some((&part[..idx], &part[idx + ch.len_utf8()..]));
            }
            _ => {}
        }
    }
    None
}

fn scan_named_map(text: &str) -> Option<BTreeMap<String, String>> {
    let t = text.trim();
    if !(t.starts_with('{') && t.ends_with('}')) {
        return None;
    }
    let inner = &t[1..t.len() - 1];
    let mut out = BTreeMap::new();
    let mut depth = 0i32;
    let mut in_quote: Option<char> = None;
    let mut escaped = false;
    let mut cur = String::new();
    let mut parts = Vec::new();
    for ch in inner.chars() {
        if let Some(q) = in_quote {
            cur.push(ch);
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == q {
                in_quote = None;
            }
            continue;
        }
        match ch {
            '"' | '\'' => {
                in_quote = Some(ch);
                cur.push(ch);
            }
            '{' | '[' | '(' => {
                depth += 1;
                cur.push(ch);
            }
            '}' | ']' | ')' => {
                depth -= 1;
                cur.push(ch);
            }
            ',' | ';' | '\n' if depth == 0 => {
                parts.push(std::mem::take(&mut cur));
            }
            _ => cur.push(ch),
        }
    }
    if !cur.trim().is_empty() {
        parts.push(cur);
    }
    for part in parts {
        let Some((k, v)) = split_top_level_kv(&part) else {
            continue;
        };
        let key = unquote_field(k);
        let val = unquote_field(v);
        if !key.is_empty() && !val.is_empty() {
            out.insert(key, val);
        }
    }
    if out.is_empty() { None } else { Some(out) }
}

fn unquote_field(raw: &str) -> String {
    let s = raw.trim();
    if s.len() >= 2 {
        let bytes = s.as_bytes();
        let first = bytes[0] as char;
        let last = bytes[bytes.len() - 1] as char;
        if (first == '"' || first == '\'') && first == last {
            let inner = &s[1..s.len() - 1];
            let mut out = String::with_capacity(inner.len());
            let mut chars = inner.chars();
            while let Some(c) = chars.next() {
                if c == '\\' {
                    match chars.next() {
                        Some('n') => out.push('\n'),
                        Some('r') => out.push('\r'),
                        Some('t') => out.push('\t'),
                        Some(other) => out.push(other),
                        None => out.push('\\'),
                    }
                } else {
                    out.push(c);
                }
            }
            return out;
        }
    }
    s.to_string()
}

fn balanced_brace_end(text: &str, start: usize) -> Option<usize> {
    let bytes = text.as_bytes();
    if bytes.get(start) != Some(&b'{') {
        return None;
    }
    let mut depth = 0i32;
    let mut in_quote: Option<u8> = None;
    let mut escaped = false;
    for (offset, &b) in bytes[start..].iter().enumerate() {
        if let Some(q) = in_quote {
            if escaped {
                escaped = false;
            } else if b == b'\\' {
                escaped = true;
            } else if b == q {
                in_quote = None;
            }
            continue;
        }
        match b {
            b'"' | b'\'' => in_quote = Some(b),
            b'{' => depth += 1,
            b'}' => {
                depth -= 1;
                if depth == 0 {
                    return Some(start + offset);
                }
            }
            _ => {}
        }
    }
    None
}

fn scan_all_named_maps(text: &str) -> Vec<BTreeMap<String, String>> {
    let mut out = Vec::new();
    let bytes = text.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'{'
            && let Some(end) = balanced_brace_end(text, i)
            && let Some(map) = scan_named_map(&text[i..=end])
        {
            out.push(map);
        }
        i += 1;
    }
    out
}

fn sample_from_named_map(map: &BTreeMap<String, String>) -> Option<EcdsaSample> {
    let (Some(r), Some(s), Some(z)) = (
        map.get("r").and_then(|x| parse_bigint(x).ok()),
        map.get("s").and_then(|x| parse_bigint(x).ok()),
        map.get("z")
            .or_else(|| map.get("h"))
            .and_then(|x| parse_bigint(x).ok()),
    ) else {
        return None;
    };
    let leaked = map
        .get("leaked_value")
        .or_else(|| map.get("leak"))
        .or_else(|| map.get("leaked"))
        .or_else(|| map.get("known"))
        .and_then(|x| parse_bigint(x).ok());
    Some(EcdsaSample {
        r,
        s,
        z,
        leaked_value: leaked,
    })
}

fn samples_from_text(text: &str) -> Vec<EcdsaSample> {
    let mut out = Vec::new();
    let bytes = text.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'{'
            && let Some(end) = balanced_brace_end(text, i)
            && let Some(map) = scan_named_map(&text[i..=end])
            && let Some(smp) = sample_from_named_map(&map)
        {
            out.push(smp);
        }
        i += 1;
    }
    // Also parse flat `r=..., s=..., z=...` fragments.
    if out.is_empty() {
        let map = scan_named_map(&format!("{{{text}}}"));
        if let Some(map) = map
            && let Some(smp) = sample_from_named_map(&map)
        {
            out.push(smp);
        }
    }
    out
}

fn scan_all_texts(views: &BTreeMap<String, PartyView>, events: &[TraceEvent]) -> Vec<String> {
    let mut texts = Vec::new();
    for ev in events {
        texts.push(ev.detail.clone());
    }
    for pv in views.values() {
        texts.extend(pv.outputs.iter().cloned());
        texts.extend(pv.inputs.values().cloned());
        texts.extend(pv.coins.iter().map(|(_, v)| v.clone()));
        texts.extend(pv.sent.iter().map(|(_, _, m)| m.clone()));
        texts.extend(pv.received.iter().map(|(_, _, m)| m.clone()));
        for (_, snap) in &pv.state_snapshots {
            texts.extend(snap.values().cloned());
        }
    }
    texts
}

fn bigint_list_from_text(s: &str) -> Option<Vec<BigInt>> {
    let t = s.trim();
    let inner = t.strip_prefix('[')?.strip_suffix(']')?;
    let mut out = Vec::new();
    for item in inner.split(',') {
        let cleaned = unquote_field(item);
        if cleaned.is_empty() {
            continue;
        }
        out.push(parse_bigint(&cleaned).ok()?);
    }
    if out.is_empty() { None } else { Some(out) }
}

fn infer_curve_name(texts: &[String]) -> Option<&'static str> {
    for t in texts {
        let lower = t.to_ascii_lowercase();
        if lower.contains("secp256k1") {
            return Some("secp256k1");
        }
        if lower.contains("p256") || lower.contains("secp256r1") || lower.contains("p-256") {
            return Some("P256");
        }
        if lower.contains("p384") || lower.contains("secp384r1") || lower.contains("p-384") {
            return Some("P384");
        }
        if lower.contains("p521") || lower.contains("secp521r1") || lower.contains("p-521") {
            return Some("P521");
        }
        if lower.contains("bn254") || lower.contains("alt_bn128") {
            return Some("BN254");
        }
        if lower.contains("ristretto255") || lower.contains("ed25519") {
            return Some("Ristretto255");
        }
        if lower.contains("bls12") {
            return Some("BLS12_381_G1");
        }
    }
    None
}

fn order_for_named_curve(name: &str) -> Option<BigInt> {
    match name {
        "secp256k1" => parse_bigint(
            "0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141",
        )
        .ok(),
        "P256" => Some(proofoven_eval::stdlib::crypto::ec_order_for_curve("P256")),
        "P384" => Some(proofoven_eval::stdlib::crypto::ec_order_for_curve("P384")),
        "P521" => parse_bigint(
            "0x01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409",
        )
        .ok(),
        "BN254" => parse_bigint(
            "0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001",
        )
        .ok(),
        "Ristretto255" => Some(proofoven_eval::stdlib::crypto::ec_order_for_curve("Ristretto255")),
        "BLS12_381_G1" => Some(proofoven_eval::stdlib::crypto::ec_order_for_curve("BLS12_381_G1")),
        _ => None,
    }
}

fn infer_curve_order(
    texts: &[String],
    maps: &[BTreeMap<String, String>],
    params: &BTreeMap<String, String>,
) -> Result<BigInt, String> {
    if let Some(raw) = params
        .get("curve_order_q")
        .or_else(|| params.get("q"))
        .and_then(|s| parse_bigint(s).ok())
    {
        return Ok(raw);
    }
    for map in maps {
        if let Some(raw) = map.get("curve_order_q").and_then(|s| parse_bigint(s).ok()) {
            return Ok(raw);
        }
        let is_ecdsa_map = (map.contains_key("r") && map.contains_key("s"))
            || map.contains_key("samples")
            || map.contains_key("signatures");
        if is_ecdsa_map
            && let Some(raw) = map.get("q").and_then(|s| parse_bigint(s).ok())
        {
            return Ok(raw);
        }
    }
    if let Some(curve) = infer_curve_name(texts)
        && let Some(ord) = order_for_named_curve(curve)
    {
        return Ok(ord);
    }
    Err(
        "could not determine ECDSA/Schnorr curve order from trace (missing curve_order_q/q or recognized curve name); pass --param curve_order_q=<order>"
            .to_string(),
    )
}

/// Build concrete targets from executed party views and trace events.
pub fn targets_from_views_and_trace(
    views: &BTreeMap<String, PartyView>,
    events: &[TraceEvent],
    params: &BTreeMap<String, String>,
) -> Result<Vec<ConcreteTarget>, String> {
    let texts = scan_all_texts(views, events);
    let mut all_maps: Vec<BTreeMap<String, String>> = Vec::new();
    for text in &texts {
        all_maps.extend(scan_all_named_maps(text));
    }
    let mut samples_by_key: BTreeMap<(String, String, String), EcdsaSample> = BTreeMap::new();
    for text in &texts {
        for smp in samples_from_text(text) {
            let key = (
                smp.r.to_string(),
                smp.s.to_string(),
                smp.z.to_string(),
            );
            samples_by_key
                .entry(key)
                .and_modify(|existing| {
                    if existing.leaked_value.is_none() && smp.leaked_value.is_some() {
                        existing.leaked_value = smp.leaked_value.clone();
                    }
                })
                .or_insert(smp);
        }
    }
    let mut targets = Vec::new();
    if !samples_by_key.is_empty() {
        let samples: Vec<EcdsaSample> = samples_by_key.into_values().collect();
        let q = infer_curve_order(&texts, &all_maps, params)?;
        let leaked_lsb_bits = params
            .get("leaked_lsb_bits")
            .and_then(|s| s.trim().parse::<usize>().ok())
            .or_else(|| {
                all_maps
                    .iter()
                    .find_map(|m| m.get("leaked_lsb_bits").and_then(|s| s.trim().parse().ok()))
            });
        let explicit_msb_bits = params
            .get("leaked_msb_bits")
            .and_then(|s| s.trim().parse::<usize>().ok())
            .or_else(|| {
                all_maps
                    .iter()
                    .find_map(|m| m.get("leaked_msb_bits").and_then(|s| s.trim().parse().ok()))
            });
        let leaked_msb_bits = explicit_msb_bits.or_else(|| {
            if leaked_lsb_bits.is_some() {
                return None;
            }
            // Trivial hint: only guess MSB width when neither explicit MSB nor LSB width is set.
            let q_bits = q.bits() as usize;
            let all_leak = samples.iter().all(|s| s.leaked_value.is_some());
            if all_leak
                && samples
                    .iter()
                    .any(|s| s.leaked_value.as_ref().is_some_and(|v| !v.is_zero()))
            {
                let max_bits = samples
                    .iter()
                    .filter_map(|s| s.leaked_value.as_ref().map(|v| v.bits() as usize))
                    .max()
                    .unwrap_or(0);
                if max_bits > 0 && max_bits < q_bits {
                    Some(max_bits)
                } else {
                    None
                }
            } else {
                None
            }
        });
        let default_curve = infer_curve_name(&texts).unwrap_or("P256");
        let public_key = all_maps.iter().find_map(|m| {
            let pk_raw = m.get("public_key")?;
            let pm = scan_named_map(pk_raw)?;
            let curve = pm
                .get("curve")
                .map(String::as_str)
                .unwrap_or(default_curve)
                .to_string();
            Some(EcdsaPublicKey {
                curve,
                x: pm.get("x").and_then(|s| parse_bigint(s).ok()),
                y: pm.get("y").and_then(|s| parse_bigint(s).ok()),
                exp: pm.get("exp").and_then(|s| parse_bigint(s).ok()),
                inf: pm.get("inf").is_some_and(|s| s.trim().eq_ignore_ascii_case("true")),
            })
        });
        targets.push(ConcreteTarget::EcdsaHnp(EcdsaHnpTarget {
            label: Some("trace_ecdsa".to_string()),
            curve_order_q: q,
            samples,
            leaked_msb_bits,
            leaked_lsb_bits,
            public_key,
            bkz_block_size: params
                .get("bkz_block_size")
                .and_then(|s| s.trim().parse::<usize>().ok()),
        }));
    }
    // Parse map-shaped values from views/events into non-ECDSA targets.
    for map in &all_maps {
        if map.contains_key("r") && map.contains_key("s") {
            continue;
        }
        if let Some(moduli) = map.get("moduli").and_then(|x| bigint_list_from_text(x)) {
            targets.push(ConcreteTarget::RsaModuli(RsaModuliTarget {
                label: Some("trace_rsa_moduli".to_string()),
                moduli,
            }));
        } else if let (Some(n), Some(e)) = (map.get("n"), map.get("e"))
            && let (Ok(n), Ok(e)) = (parse_bigint(n), parse_bigint(e))
        {
            let mut t = RsaKeyTarget::public(n, e);
            t.label = Some("trace_rsa".to_string());
            t.c = map.get("c").and_then(|x| parse_bigint(x).ok());
            t.p = map.get("p").and_then(|x| parse_bigint(x).ok());
            t.q = map.get("q").and_then(|x| parse_bigint(x).ok());
            t.d = map.get("d").and_then(|x| parse_bigint(x).ok());
            t.dp = map.get("dp").and_then(|x| parse_bigint(x).ok());
            t.dq = map.get("dq").and_then(|x| parse_bigint(x).ok());
            t.qinv = map.get("qinv").and_then(|x| parse_bigint(x).ok());
            if let Some(primes) = map
                .get("primes")
                .or_else(|| map.get("factors"))
                .and_then(|x| bigint_list_from_text(x))
            {
                t.primes = primes;
            }
            t.partial_p_msb = map.get("partial_p_msb").and_then(|x| partial_hint_from_text(x));
            t.partial_p_lsb = map.get("partial_p_lsb").and_then(|x| partial_hint_from_text(x));
            t.partial_d_msb = map.get("partial_d_msb").and_then(|x| partial_hint_from_text(x));
            t.partial_d_lsb = map.get("partial_d_lsb").and_then(|x| partial_hint_from_text(x));
            t.partial_dp_msb = map.get("partial_dp_msb").and_then(|x| partial_hint_from_text(x));
            t.partial_dp_lsb = map.get("partial_dp_lsb").and_then(|x| partial_hint_from_text(x));
            t.partial_dq_msb = map.get("partial_dq_msb").and_then(|x| partial_hint_from_text(x));
            t.partial_dq_lsb = map.get("partial_dq_lsb").and_then(|x| partial_hint_from_text(x));
            t.faulty_signature = map
                .get("faulty_signature")
                .or_else(|| map.get("faulty_s"))
                .and_then(|x| parse_bigint(x).ok());
            t.signature = map
                .get("signature")
                .or_else(|| map.get("s"))
                .and_then(|x| parse_bigint(x).ok());
            t.message = map
                .get("message")
                .or_else(|| map.get("m"))
                .and_then(|x| parse_bigint(x).ok());
            t.related_c = map
                .get("related_c")
                .or_else(|| map.get("c2"))
                .and_then(|x| parse_bigint(x).ok());
            t.related_delta = map
                .get("related_delta")
                .or_else(|| map.get("delta"))
                .and_then(|x| parse_bigint(x).ok());
            t.pad_bits = map.get("pad_bits").and_then(|x| x.trim().parse().ok());
            t.message_prefix = map
                .get("message_prefix")
                .or_else(|| map.get("prefix"))
                .and_then(|x| parse_bigint(x).ok());
            t.message_prefix_shift = map
                .get("message_prefix_shift")
                .or_else(|| map.get("prefix_shift"))
                .and_then(|x| x.trim().parse().ok());
            targets.push(ConcreteTarget::RsaKey(t));
        } else if let (Some(g), Some(h), Some(p)) = (
            map.get("g").and_then(|x| parse_bigint(x).ok()),
            map.get("h").and_then(|x| parse_bigint(x).ok()),
            map.get("p").and_then(|x| parse_bigint(x).ok()),
        ) {
            targets.push(ConcreteTarget::DiscreteLog(DiscreteLogTarget {
                label: Some("trace_dlog".to_string()),
                g,
                h,
                p,
                order: map.get("order").and_then(|x| parse_bigint(x).ok()),
                order_bound: map.get("order_bound").and_then(|x| x.trim().parse().ok()),
            }));
        }
    }
    targets = dedup_targets(targets);
    Ok(targets)
}

/// Load and extract Mode-B targets from a saved trace file.
pub fn extract_targets_from_trace(
    path: &Path,
    params: &BTreeMap<String, String>,
) -> Result<(OvenExtraction, Option<TraceMetaV2>), String> {
    let raw = fs::read_to_string(path)
        .map_err(|e| format!("failed to read trace `{}`: {e}", path.display()))?;
    let (meta, events, views) = parse_trace_jsonl(&raw)?;
    let mut targets = targets_from_views_and_trace(&views, &events, params)?;
    if targets.is_empty() {
        return Err(format!(
            "no concrete cryptanalysis target could be extracted from trace `{}` (need ECDSA/Schnorr r,s,z maps or RSA/DLP maps in party views/events)",
            path.display()
        ));
    }
    if targets.len() == 1 {
        apply_params_single(&mut targets[0], params)?;
    } else {
        apply_params_multi(&mut targets, params)?;
    }
    Ok((
        OvenExtraction {
            targets,
            party_views: views,
            trace: events,
            scenario: None,
        },
        meta,
    ))
}

/// Convert RSA broadcast pairs from a list of `(c, n)` JSON pairs.
pub fn broadcast_target(
    e: u32,
    pairs: Vec<(BigInt, BigInt)>,
    label: Option<String>,
) -> ConcreteTarget {
    ConcreteTarget::RsaBroadcast(RsaBroadcastTarget {
        label,
        e,
        pairs: pairs
            .into_iter()
            .map(|(c, n)| RsaCongruence {
                c,
                n,
                a: None,
                b: None,
            })
            .collect(),
    })
}

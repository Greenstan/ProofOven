//! JSON parsing and CLI `--param` override application for concrete targets.

use super::bigint_json::parse_bigint;
use super::types_report::KeyCandidate;
use super::types_targets::ConcreteTarget;
use num_bigint::BigInt;
use serde_json::Value as JsonValue;
use std::collections::{BTreeMap, BTreeSet};

/// Load candidates from either a JSON array of `KeyCandidate`, a
/// `{ "candidates": [...] }` object, or a single `ConcreteTarget`.
pub fn parse_candidates_json(raw: &str) -> Result<Vec<KeyCandidate>, String> {
    let value: JsonValue = serde_json::from_str(raw).map_err(|e| format!("invalid JSON: {e}"))?;
    if let Some(arr) = value.get("candidates").and_then(|v| v.as_array()) {
        let mut out = Vec::new();
        for (i, item) in arr.iter().enumerate() {
            if item.get("target").is_some() {
                let cand: KeyCandidate = serde_json::from_value(item.clone())
                    .map_err(|e| format!("candidate[{i}]: {e}"))?;
                out.push(cand);
            } else {
                let target: ConcreteTarget = serde_json::from_value(item.clone())
                    .map_err(|e| format!("candidate[{i}]: {e}"))?;
                out.push(KeyCandidate {
                    id: target.target_name(&format!("candidate-{i}")),
                    target,
                });
            }
        }
        return Ok(out);
    }
    if value.is_array() {
        let mut out = Vec::new();
        for (i, item) in value.as_array().unwrap().iter().enumerate() {
            if item.get("target").is_some() {
                let cand: KeyCandidate = serde_json::from_value(item.clone())
                    .map_err(|e| format!("candidate[{i}]: {e}"))?;
                out.push(cand);
            } else {
                let target: ConcreteTarget = serde_json::from_value(item.clone())
                    .map_err(|e| format!("candidate[{i}]: {e}"))?;
                out.push(KeyCandidate {
                    id: target.target_name(&format!("candidate-{i}")),
                    target,
                });
            }
        }
        return Ok(out);
    }
    // Single target object.
    let target: ConcreteTarget =
        serde_json::from_value(value).map_err(|e| format!("target JSON: {e}"))?;
    Ok(vec![KeyCandidate {
        id: target.target_name("target"),
        target,
    }])
}

/// Parse a single target JSON or `{ "targets": [...] }` list.
pub fn parse_targets_json(raw: &str) -> Result<Vec<ConcreteTarget>, String> {
    let value: JsonValue = serde_json::from_str(raw).map_err(|e| format!("invalid JSON: {e}"))?;
    if let Some(arr) = value.get("targets").and_then(|v| v.as_array()) {
        let mut out = Vec::new();
        for (i, item) in arr.iter().enumerate() {
            let target: ConcreteTarget = serde_json::from_value(item.clone())
                .map_err(|e| format!("targets[{i}]: {e}"))?;
            out.push(target);
        }
        return Ok(out);
    }
    if value.is_array() {
        let mut out = Vec::new();
        for (i, item) in value.as_array().unwrap().iter().enumerate() {
            let target: ConcreteTarget = serde_json::from_value(item.clone())
                .map_err(|e| format!("targets[{i}]: {e}"))?;
            out.push(target);
        }
        return Ok(out);
    }
    // Accept candidates-shaped object by extracting targets.
    if value.get("candidates").is_some() {
        let candidates = parse_candidates_json(raw)?;
        return Ok(candidates.into_iter().map(|c| c.target).collect());
    }
    let target: ConcreteTarget =
        serde_json::from_value(value).map_err(|e| format!("target JSON: {e}"))?;
    Ok(vec![target])
}

/// Apply `--param key=value` overrides strictly to a target. Unknown keys are
/// rejected so typos cannot silently fail to change a key parameter.
pub fn apply_target_params(
    target: &mut ConcreteTarget,
    params: &BTreeMap<String, String>,
) -> Result<(), String> {
    if params.is_empty() {
        return Ok(());
    }
    let mut remaining: BTreeSet<String> = params.keys().cloned().collect();
    fn assign_big(
        params: &BTreeMap<String, String>,
        remaining: &mut BTreeSet<String>,
        key: &str,
        slot: &mut BigInt,
    ) -> Result<(), String> {
        if let Some(raw) = params.get(key) {
            *slot = parse_bigint(raw)?;
            remaining.remove(key);
        }
        Ok(())
    }
    fn assign_opt_big(
        params: &BTreeMap<String, String>,
        remaining: &mut BTreeSet<String>,
        key: &str,
        slot: &mut Option<BigInt>,
    ) -> Result<(), String> {
        if let Some(raw) = params.get(key) {
            *slot = Some(parse_bigint(raw)?);
            remaining.remove(key);
        }
        Ok(())
    }
    fn assign_opt_usize(
        params: &BTreeMap<String, String>,
        remaining: &mut BTreeSet<String>,
        key: &str,
        slot: &mut Option<usize>,
    ) -> Result<(), String> {
        if let Some(raw) = params.get(key) {
            let v = raw
                .trim()
                .parse::<usize>()
                .map_err(|e| format!("invalid usize for `{key}`: {e}"))?;
            *slot = Some(v);
            remaining.remove(key);
        }
        Ok(())
    }
    match target {
        ConcreteTarget::RsaKey(t) => {
            assign_big(params, &mut remaining, "n", &mut t.n)?;
            assign_big(params, &mut remaining, "e", &mut t.e)?;
            assign_opt_big(params, &mut remaining, "c", &mut t.c)?;
            assign_opt_big(params, &mut remaining, "p", &mut t.p)?;
            assign_opt_big(params, &mut remaining, "q", &mut t.q)?;
            assign_opt_big(params, &mut remaining, "d", &mut t.d)?;
            assign_opt_big(params, &mut remaining, "dp", &mut t.dp)?;
            assign_opt_big(params, &mut remaining, "dq", &mut t.dq)?;
            assign_opt_big(params, &mut remaining, "qinv", &mut t.qinv)?;
            assign_opt_big(params, &mut remaining, "faulty_signature", &mut t.faulty_signature)?;
            assign_opt_big(params, &mut remaining, "signature", &mut t.signature)?;
            assign_opt_big(params, &mut remaining, "message", &mut t.message)?;
            assign_opt_big(params, &mut remaining, "related_c", &mut t.related_c)?;
            assign_opt_big(params, &mut remaining, "related_delta", &mut t.related_delta)?;
            assign_opt_usize(params, &mut remaining, "pad_bits", &mut t.pad_bits)?;
            assign_opt_big(params, &mut remaining, "message_prefix", &mut t.message_prefix)?;
            assign_opt_usize(
                params,
                &mut remaining,
                "message_prefix_shift",
                &mut t.message_prefix_shift,
            )?;
            if params.contains_key("primes") && params.contains_key("factors") {
                return Err(
                    "ambiguous parameters: specify only one of `primes` and `factors` for rsa_key"
                        .to_string(),
                );
            }
            for key in ["primes", "factors"] {
                if let Some(raw) = params.get(key) {
                    t.primes = raw
                        .split(',')
                        .map(parse_bigint)
                        .collect::<Result<Vec<_>, _>>()?;
                    remaining.remove(key);
                    break;
                }
            }
        }
        ConcreteTarget::RsaBroadcast(t) => {
            if let Some(raw) = params.get("e") {
                t.e = raw
                    .trim()
                    .parse::<u32>()
                    .map_err(|e| format!("invalid u32 for `e`: {e}"))?;
                remaining.remove("e");
            }
        }
        ConcreteTarget::RsaCommonModulus(t) => {
            assign_big(params, &mut remaining, "n", &mut t.n)?;
            assign_big(params, &mut remaining, "c1", &mut t.c1)?;
            assign_big(params, &mut remaining, "e1", &mut t.e1)?;
            assign_big(params, &mut remaining, "c2", &mut t.c2)?;
            assign_big(params, &mut remaining, "e2", &mut t.e2)?;
        }
        ConcreteTarget::RsaModuli(t) => {
            if let Some(raw) = params.get("moduli") {
                t.moduli = raw
                    .split(',')
                    .map(parse_bigint)
                    .collect::<Result<Vec<_>, _>>()?;
                remaining.remove("moduli");
            }
        }
        ConcreteTarget::DiscreteLog(t) => {
            assign_big(params, &mut remaining, "g", &mut t.g)?;
            assign_big(params, &mut remaining, "h", &mut t.h)?;
            assign_big(params, &mut remaining, "p", &mut t.p)?;
            assign_opt_big(params, &mut remaining, "order", &mut t.order)?;
            if let Some(raw) = params.get("order_bound") {
                t.order_bound = Some(
                    raw.trim()
                        .parse::<u64>()
                        .map_err(|e| format!("invalid u64 for `order_bound`: {e}"))?,
                );
                remaining.remove("order_bound");
            }
        }
        ConcreteTarget::EcdsaHnp(t) => {
            if params.contains_key("curve_order_q") && params.contains_key("q") {
                return Err(
                    "ambiguous parameters: specify only one of `curve_order_q` and `q` for ecdsa_hnp"
                        .to_string(),
                );
            }
            assign_big(params, &mut remaining, "curve_order_q", &mut t.curve_order_q)?;
            assign_big(params, &mut remaining, "q", &mut t.curve_order_q)?;
            assign_opt_usize(params, &mut remaining, "leaked_msb_bits", &mut t.leaked_msb_bits)?;
            assign_opt_usize(params, &mut remaining, "leaked_lsb_bits", &mut t.leaked_lsb_bits)?;
            assign_opt_usize(params, &mut remaining, "bkz_block_size", &mut t.bkz_block_size)?;
        }
        ConcreteTarget::SmallLwe(t) => {
            assign_big(params, &mut remaining, "q", &mut t.q)?;
            assign_opt_big(params, &mut remaining, "error_bound", &mut t.error_bound)?;
            assign_opt_big(params, &mut remaining, "secret_bound", &mut t.secret_bound)?;
            assign_opt_usize(params, &mut remaining, "block_size", &mut t.block_size)?;
        }
        ConcreteTarget::CustomSBox(t) => {
            if let Some(raw) = params.get("table") {
                t.table = raw
                    .split(',')
                    .map(|s| {
                        let t = s.trim();
                        let v = if let Some(h) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
                            u16::from_str_radix(h, 16)
                        } else {
                            t.parse::<u16>()
                        }
                        .map_err(|e| format!("invalid S-box table entry `{s}`: {e}"))?;
                        u8::try_from(v).map_err(|_| format!("S-box entry {v} > 255"))
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                remaining.remove("table");
            }
            assign_opt_usize(params, &mut remaining, "rounds", &mut t.rounds)?;
            assign_opt_usize(params, &mut remaining, "branch_number", &mut t.branch_number)?;
        }
    }
    if !remaining.is_empty() {
        return Err(format!(
            "unknown --param key(s) for {}: {}",
            target.kind_name(),
            remaining.into_iter().collect::<Vec<_>>().join(", ")
        ));
    }
    Ok(())
}


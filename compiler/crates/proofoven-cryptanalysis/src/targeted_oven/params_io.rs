//! Target document loading and CLI `--param` override application.

use crate::targeted::{
    apply_target_params, parse_candidates_json, parse_targets_json, ConcreteTarget, KeyCandidate,
};
use proofoven_eval::{PartyView, TraceEvent};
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

pub(super) fn apply_params_single(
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


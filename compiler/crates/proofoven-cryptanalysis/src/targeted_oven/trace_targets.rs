//! Concrete target reconstruction from execution traces and party views.

use super::oven_extract::dedup_targets;
use super::params_io::{apply_params_multi, apply_params_single, OvenExtraction};
use super::trace_scan::{
    bigint_list_from_text, parse_trace_jsonl, partial_hint_from_text, samples_from_text,
    scan_all_named_maps, scan_all_texts, scan_named_map, TraceMetaV2,
};
use crate::targeted::{
    parse_bigint, ConcreteTarget, DiscreteLogTarget, EcdsaHnpTarget, EcdsaPublicKey, EcdsaSample,
    RsaBroadcastTarget, RsaCongruence, RsaKeyTarget, RsaModuliTarget,
};
use num_bigint::BigInt;
use num_traits::Zero;
use proofoven_eval::{PartyView, TraceEvent};
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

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

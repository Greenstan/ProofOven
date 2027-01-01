use std::collections::BTreeMap;

use proofoven_ir::assumptions::{lookup_assumption_meta, AssumptionClass};
use proofoven_ir::primitives::{all_primitives, PrimitiveInfo, PrimitiveKind, PrimitiveStatus};

use crate::bound_algebra::BoundExpr;

use super::detect::{extract_zp_star_bits_from_text, parse_rsa_modulus_bits};
use super::lookup::{lookup_curve_exact, lookup_stdlib_primitive, normalize_ident_key, parse_assumption_parts};
use super::numer_eval::{eval_log2_numeric_str, eval_numeric_str};
use super::types::{key_norm, RefineProfile, ResolvedAssumptionArg};

pub(crate) fn is_generic_metavariable_name(arg: &str) -> bool {
    let t = arg.trim();
    if t.is_empty() {
        return false;
    }
    if matches!(
        t,
        "n" | "q" | "k" | "N" | "T" | "G" | "F" | "E" | "K" | "D" | "P" | "S" | "Q"
            | "delay_T" | "rank" | "lambda" | "eta" | "sigma" | "Enc" | "Dec" | "PKE" | "KEM"
            | "SymEnc" | "MAC" | "Sig" | "Hash" | "BlockCipher" | "Aead" | "AEAD"
            | "QReg" | "BellPair" | "GGM" | "ROM" | "QROM" | "AGM" | "ICM" | "RO" | "XOF"
            | "RandomOracle" | "CRS" | "PAIR" | "Pair"
    ) {
        return true;
    }
    if t.len() <= 2
        && t.chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_')
    {
        return true;
    }
    if let Some(rest) = t.strip_prefix("G")
        && ((!rest.is_empty() && rest.chars().all(|c| c.is_ascii_digit()))
            || (rest.starts_with('_')
                && rest.len() <= 7
                && rest[1..].chars().all(|c| c.is_ascii_alphanumeric() || c == '_')))
    {
        return true;
    }
    false
}

pub(crate) fn symmetric_primitive_key_bits(p: &PrimitiveInfo) -> Option<f64> {
    let kb = p.signature.key_bits as f64;
    if kb <= 0.0 {
        return None;
    }
    match p.kind {
        PrimitiveKind::BlockCipher
        | PrimitiveKind::StreamCipher
        | PrimitiveKind::Aead
        | PrimitiveKind::SymEncMode
        | PrimitiveKind::Mac
        | PrimitiveKind::Kdf
        | PrimitiveKind::PuncturedPrf
        | PrimitiveKind::ClassicalCipher => Some(kb),
        _ => None,
    }
}

pub(super) fn primitive_is_symmetric_kind(p: &PrimitiveInfo) -> bool {
    matches!(
        p.kind,
        PrimitiveKind::BlockCipher
            | PrimitiveKind::StreamCipher
            | PrimitiveKind::Aead
            | PrimitiveKind::SymEncMode
            | PrimitiveKind::Hash
            | PrimitiveKind::Mac
            | PrimitiveKind::Kdf
            | PrimitiveKind::PuncturedPrf
            | PrimitiveKind::ClassicalCipher
            | PrimitiveKind::Checksum
    )
}

fn primitive_severity(p: &PrimitiveInfo) -> u8 {
    match p.status {
        PrimitiveStatus::Broken => 2,
        PrimitiveStatus::Legacy => 1,
        PrimitiveStatus::Recommended => 0,
    }
}

pub(super) fn worst_weak_dep(deps: &[&'static str]) -> Option<&'static PrimitiveInfo> {
    let mut worst: Option<&'static PrimitiveInfo> = None;
    for dep in deps {
        let Some(p) = all_primitives().iter().find(|p| p.name == *dep) else {
            continue;
        };
        if p.status == PrimitiveStatus::Recommended {
            continue;
        }
        worst = match worst {
            None => Some(p),
            Some(w) => {
                if primitive_severity(p) > primitive_severity(w)
                    || (primitive_severity(p) == primitive_severity(w)
                        && p.classical_bits_num < w.classical_bits_num)
                {
                    Some(p)
                } else {
                    Some(w)
                }
            }
        };
    }
    worst
}

pub(crate) fn fallback_resolve_assumption_arg(raw: &str) -> ResolvedAssumptionArg {
    let (base, args) = parse_assumption_parts(raw);
    let meta = lookup_assumption_meta(&base);
    let family_id = meta
        .map(|m| m.id.to_string())
        .unwrap_or_else(|| normalize_ident_key(&base));
    let mut desc = ResolvedAssumptionArg {
        family_id,
        meta,
        resolved: meta.is_some(),
        ..ResolvedAssumptionArg::default()
    };
    let mut pos_idx = 0usize;
    for arg in args {
        desc.arg_name.get_or_insert_with(|| arg.clone());
        if let Some((k, v)) = arg.split_once('=') {
            desc.named_params
                .insert(key_norm(k.trim()), v.trim().to_string());
            continue;
        }
        let cur_pos = pos_idx;
        pos_idx += 1;
        if proofoven_ir::assumptions::is_multiplicative_zp_star_name(&arg) {
            desc.is_multiplicative_zp_star = true;
            desc.is_group_or_curve = true;
            if desc.zp_star_bits.is_none() {
                desc.zp_star_bits = extract_zp_star_bits_from_text(&arg);
            }
            continue;
        }
        if proofoven_ir::assumptions::is_symmetric_pairing_name(&arg) {
            desc.is_symmetric_pairing = true;
            desc.is_group_or_curve = true;
            continue;
        }
        if let Some(n) = eval_numeric_str(&arg).or_else(|| arg.trim().parse::<f64>().ok()) {
            if meta.is_some_and(|m| m.class == AssumptionClass::FactoringRsa)
                && n >= 16.0
                && cur_pos == 0
                && desc.modulus_bits.is_none()
            {
                desc.modulus_bits = Some(n);
                desc.is_group_or_curve = true;
            } else if meta.is_some_and(|m| m.id == "crhf") {
                desc.hash_out_bits = Some(desc.hash_out_bits.map_or(n, |prev| prev.min(n)));
            }
            continue;
        }
        if let Some(c) = lookup_curve_exact(&arg) {
            let canon = c.canonical.to_string();
            if !desc.known_curves.iter().any(|x| x == &canon) {
                desc.known_curves.push(canon.clone());
            }
            if desc.known_curve.is_none() {
                desc.known_curve = Some(canon);
            }
            desc.is_group_or_curve = true;
            continue;
        }
        if let Some(p) = lookup_stdlib_primitive(&arg) {
            desc.primitive_id = Some(p.name);
            desc.key_bits = symmetric_primitive_key_bits(p);
            if p.signature.tag_or_out_bits > 0 && p.kind == PrimitiveKind::Hash {
                desc.hash_out_bits = Some(p.signature.tag_or_out_bits as f64);
            }
            if let Some(c) = lookup_curve_exact(p.name) {
                let canon = c.canonical.to_string();
                if !desc.known_curves.iter().any(|x| x == &canon) {
                    desc.known_curves.push(canon.clone());
                }
                if desc.known_curve.is_none() {
                    desc.known_curve = Some(canon);
                }
                desc.is_group_or_curve = true;
            }
            continue;
        }
        if let Some(bits) = parse_rsa_modulus_bits(&arg) {
            desc.modulus_bits = Some(bits);
            desc.is_group_or_curve = true;
            continue;
        }
        if is_generic_metavariable_name(&arg) {
            desc.is_generic_symbol = true;
            continue;
        }
        desc.resolved = false;
    }
    desc
}

pub(super) fn is_zp_star_assumption(
    args: &[String],
    desc: Option<&ResolvedAssumptionArg>,
    profile: &RefineProfile,
) -> bool {
    desc.is_some_and(|d| d.is_multiplicative_zp_star)
        || profile.algebra_is_multiplicative_group
        || profile
            .group_param
            .as_deref()
            .is_some_and(proofoven_ir::assumptions::is_multiplicative_zp_star_name)
        || args
            .iter()
            .any(|a| proofoven_ir::assumptions::is_multiplicative_zp_star_name(a))
}


pub(super) fn eval_num_with_env(raw: &str, env: &crate::keyspace::NumericEnv) -> Option<f64> {
    crate::assumption_resolve::eval_numeric_str_with_env(raw, env)
        .or_else(|| eval_numeric_str(raw))
}

pub(super) fn eval_log2_with_env(raw: &str, env: &crate::keyspace::NumericEnv) -> Option<f64> {
    if let Some(l2) = eval_log2_numeric_str(raw) {
        return Some(l2);
    }
    eval_num_with_env(raw, env)
        .filter(|v| v.is_finite() && *v > 0.0)
        .map(|v| v.log2())
}

pub(super) fn parse_numeric_args_with_env(args: &[String], env: &crate::keyspace::NumericEnv) -> Vec<f64> {
    args.iter()
        .filter_map(|a| eval_num_with_env(a, env).or_else(|| a.trim().parse::<f64>().ok()))
        .collect()
}

pub(super) fn lookup_algebra_param_for_assumption(
    args: &[String],
    map: &BTreeMap<String, f64>,
) -> Option<f64> {
    for arg in args {
        let val = arg
            .split_once('=')
            .map(|(_, v)| v.trim())
            .unwrap_or(arg.trim());
        if val.is_empty() {
            continue;
        }
        if let Some(&bits) = map.get(val) {
            return Some(bits);
        }
        let norm_val = normalize_ident_key(val);
        if let Some((_, &bits)) = map.iter().find(|(k, _)| normalize_ident_key(k) == norm_val) {
            return Some(bits);
        }
        if let Some((_, suffix)) = val.rsplit_once('.') {
            if let Some(&bits) = map.get(suffix) {
                return Some(bits);
            }
            let norm_suf = normalize_ident_key(suffix);
            if let Some((_, &bits)) = map
                .iter()
                .find(|(k, _)| normalize_ident_key(k) == norm_suf)
            {
                return Some(bits);
            }
        }
    }
    None
}

fn is_raw_sub_unit(raw: &str) -> bool {
    match eval_numeric_str(raw) {
        Some(v) => !v.is_finite() || v < 1.0 - 1e-12,
        None => eval_log2_numeric_str(raw).is_some_and(|l2| !l2.is_finite() || l2 < -1e-12),
    }
}

pub(super) fn lookup_sub_unit_profile_multiplier(
    var: &str,
    profile: &RefineProfile,
    stat_profile_params: &BTreeMap<String, String>,
) -> Option<String> {
    let norm = normalize_ident_key(var);
    if let Some(raw) = stat_profile_params.get(&norm) {
        if is_raw_sub_unit(raw) {
            return Some(raw.clone());
        }
        return None;
    }
    match norm.as_str() {
        "delta" => profile
            .delta
            .filter(|&d| !d.is_finite() || d < 1.0 - 1e-12)
            .map(|d| d.to_string()),
        "q" => profile
            .q
            .filter(|&q| !q.is_finite() || q < 1.0 - 1e-12)
            .map(|q| q.to_string()),
        "qh" => profile
            .q_h
            .filter(|&q| !q.is_finite() || q < 1.0 - 1e-12)
            .map(|q| q.to_string()),
        _ => None,
    }
}

/// Return the first symbolic multiplier variable referenced in `summed` or `claimed`
/// whose profile value is finite `< 1` (or non-finite), violating bound algebra's `var >= 1`
/// precondition (`DS:EXT-GW5-47`).
pub(crate) fn first_sub_unit_bound_multiplier(
    summed: &BoundExpr,
    claimed: &BoundExpr,
    profile: &RefineProfile,
) -> Option<(String, String)> {
    let mut stat_profile_params: BTreeMap<String, String> = profile
        .explicit_params
        .iter()
        .filter(|(k, _)| normalize_ident_key(k) != "q")
        .map(|(k, v)| (normalize_ident_key(k), v.clone()))
        .collect();
    for (k, v) in &profile.explicit_profile_params {
        stat_profile_params.insert(normalize_ident_key(k), v.clone());
    }
    if let Some(d) = profile.delta
        && (!d.is_finite() || d < 1.0 - 1e-12)
    {
        return Some(("delta".to_string(), d.to_string()));
    }
    for bound in [summed, claimed] {
        for coeff in bound.adv_terms.values() {
            for mono in coeff.terms.keys() {
                for var in mono.keys() {
                    if let Some(raw_val) =
                        lookup_sub_unit_profile_multiplier(var, profile, &stat_profile_params)
                    {
                        return Some((var.clone(), raw_val));
                    }
                }
            }
        }
    }
    None
}


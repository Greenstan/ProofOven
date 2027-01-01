//! Hop metadata extraction and inference helpers for V1 certificate emission.

use super::bound_parse::{parse_exact_rat, split_top_level, strip_outer_parens};
use proofoven_certcheck::{NonNegRat, O2hVariant, StatMethod, ALLOWED_LEAN_AXIOMS};
use proofoven_ir::{TheoremItem, TypedIr};
use proofoven_prover::HopVerification;
use std::collections::BTreeMap;

pub(super) fn non_empty_detail<'a>(hop: &'a HopVerification, fallback: &'a str) -> &'a str {
    let d = hop.detail.trim();
    if !d.is_empty() {
        return d;
    }
    let s = hop.strategy.trim();
    if !s.is_empty() {
        return s;
    }
    fallback
}

pub(super) fn extract_bracket_kv(detail: &str, prefix: &str) -> BTreeMap<String, String> {
    let mut map = BTreeMap::new();
    let Some(start) = detail.find(prefix) else {
        return map;
    };
    let rest = &detail[start + prefix.len()..];
    let inner = rest.strip_suffix(']').unwrap_or(rest);
    for seg in inner.split(';') {
        if let Some((k, v)) = seg.split_once('=') {
            map.insert(k.trim().to_ascii_lowercase(), v.trim().to_string());
        }
    }
    map
}

pub(super) fn extract_assumption_name(hop: &HopVerification, item: Option<&TheoremItem>) -> String {
    let strat = hop.strategy.trim();
    if let Some(rest) = strat.split_once(':').map(|(_, r)| r.trim()) {
        if !rest.is_empty() {
            return rest.to_string();
        }
    }
    if let Some(rest) = strat
        .split_once('(')
        .and_then(|(_, r)| r.strip_suffix(')'))
        .map(str::trim)
    {
        if !rest.is_empty() {
            return rest.to_string();
        }
    }
    // Check if any declared assumption name appears in hop.detail or hop.loss_expr.
    if let Some(i) = item {
        for a in &i.assuming {
            let trimmed = a.trim();
            if !trimmed.is_empty()
                && (hop.loss_expr.contains(trimmed) || hop.detail.contains(trimmed))
            {
                return trimmed.to_string();
            }
        }
    }
    let loss = hop.loss_expr.trim();
    if !loss.is_empty() && loss != "0" {
        return loss.to_string();
    }
    if let Some(i) = item {
        if let Some(first) = i.assuming.first() {
            return first.clone();
        }
    }
    if !hop.detail.trim().is_empty() {
        return hop.detail.trim().to_string();
    }
    "Assump".to_string()
}

pub(super) fn extract_leading_factor_str(loss: &str) -> String {
    let s = loss.trim();
    if s.is_empty() || s == "0" {
        return "1".to_string();
    }
    if let Some((left, _)) = split_top_level(s, '*') {
        let l = left.trim();
        if !l.is_empty() {
            return l.to_string();
        }
    }
    "1".to_string()
}

pub(super) fn infer_advantage_factor(loss_expr: &str) -> NonNegRat {
    let s = strip_outer_parens(loss_expr.trim());
    if let Some((left, _)) = split_top_level(s, '*') {
        if let Some(r) = parse_exact_rat(left) {
            if r.is_positive() {
                return r;
            }
        }
    }
    if let Some(r) = parse_exact_rat(s) {
        if r.is_positive() {
            return r;
        }
    }
    NonNegRat::one()
}

pub(super) fn infer_stat_method(hop: &HopVerification) -> StatMethod {
    let hay = format!(
        "{} {}",
        hop.strategy.to_ascii_lowercase(),
        hop.detail.to_ascii_lowercase()
    );
    if hay.contains("leftover") || hay.contains("lhl") || hay.contains("entropy") {
        StatMethod::LeftoverHashLemma
    } else if hay.contains("schwartz") || hay.contains("zippel") {
        StatMethod::SchwartzZippel
    } else if hay.contains("birthday") {
        StatMethod::BirthdayBound
    } else if hay.contains("lagrange") || hay.contains("interp") || hay.contains("shamir") {
        StatMethod::LagrangeInterp
    } else if hay.contains("smear")
        || hay.contains("flood")
        || hay.contains("renyi")
        || hay.contains("drown")
    {
        StatMethod::Smearing
    } else if hay.contains("tvd")
        || hay.contains("total_variation")
        || hay.contains("total variation")
        || hay.contains("stat")
    {
        StatMethod::TotalVariation
    } else {
        StatMethod::Custom(non_empty_detail(hop, "statistical").to_string())
    }
}

pub(super) fn infer_o2h_variant(hop: &HopVerification) -> O2hVariant {
    let hay = format!(
        "{} {}",
        hop.strategy.to_ascii_lowercase(),
        hop.detail.to_ascii_lowercase()
    );
    if hay.contains("semi") {
        O2hVariant::SemiClassicalO2h
    } else if hay.contains("double") || hay.contains("two_sided") {
        O2hVariant::DoubleSidedO2h
    } else if hay.contains("measure") || hay.contains("reprogram") {
        O2hVariant::MeasureAndReprogram
    } else {
        O2hVariant::StandardO2h
    }
}

pub(super) fn infer_o2h_query_count(hop: &HopVerification) -> u64 {
    for src in [&hop.detail, &hop.strategy] {
        for tok in src.split(|c: char| !c.is_ascii_alphanumeric() && c != '_') {
            if let Ok(n) = tok.parse::<u64>() {
                if n > 0 {
                    return n;
                }
            }
        }
    }
    1
}

pub(super) fn allowed_axioms_vec() -> Vec<String> {
    ALLOWED_LEAN_AXIOMS.iter().map(|s| (*s).to_string()).collect()
}

pub(super) fn is_quantum_threat_item(item: Option<&TheoremItem>, ir: &TypedIr) -> bool {
    if let Some(i) = item {
        if let Some(th) = &i.threat {
            let l = th.to_ascii_lowercase();
            if l.contains("qpt") || l.contains("quantum") || l.contains("qrom") {
                return true;
            }
        }
    }
    ir.proto_items.iter().any(|p| {
        p.threat.as_deref().is_some_and(|th| {
            let l = th.to_ascii_lowercase();
            l.contains("qpt") || l.contains("quantum") || l.contains("qrom")
        })
    })
}

use super::cost_bound::{split_top_level, strip_outer_parens};
use super::hop_cert::extract_assumption_name;
use super::ident::{lean_string, sanitize_ident};
use super::rat::{emit_rat_bound, RatVal};
use crate::crypto_expr::{find_rewrite_path, sexp_to_deep_crypto_expr, RewriteDir};
use proofoven_ir::TheoremItem;
use proofoven_prover::{HopVerification, ReductionEndpointTraceIR};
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

fn infer_stat_method(hop: &HopVerification) -> String {
    let hay = format!(
        "{} {}",
        hop.strategy.to_ascii_lowercase(),
        hop.detail.to_ascii_lowercase()
    );
    if hay.contains("leftover") || hay.contains("lhl") || hay.contains("entropy") {
        ".leftoverHashLemma".to_string()
    } else if hay.contains("schwartz") || hay.contains("zippel") {
        ".schwartzZippel".to_string()
    } else if hay.contains("birthday") {
        ".birthdayBound".to_string()
    } else if hay.contains("lagrange") || hay.contains("interp") || hay.contains("shamir") {
        ".lagrangeInterp".to_string()
    } else if hay.contains("smear")
        || hay.contains("flood")
        || hay.contains("renyi")
        || hay.contains("drown")
    {
        ".smearing".to_string()
    } else if hay.contains("tvd")
        || hay.contains("total_variation")
        || hay.contains("total variation")
        || hay.contains("stat")
    {
        ".totalVariation".to_string()
    } else {
        let name = non_empty_detail(hop, "statistical");
        format!("(.custom {})", lean_string(name))
    }
}

fn infer_advantage_factor(loss_expr: &str) -> RatVal {
    let s = strip_outer_parens(loss_expr.trim());
    if let Some((left, _)) = split_top_level(s, '*') {
        if let Some(r) = RatVal::parse_exact(left) {
            if !r.is_zero() {
                return r;
            }
        }
    }
    if let Some(r) = RatVal::parse_exact(s) {
        if !r.is_zero() {
            return r;
        }
    }
    RatVal::one()
}

fn infer_o2h_variant(hop: &HopVerification) -> &'static str {
    let hay = format!(
        "{} {}",
        hop.strategy.to_ascii_lowercase(),
        hop.detail.to_ascii_lowercase()
    );
    if hay.contains("semi") {
        ".semiClassicalO2h"
    } else if hay.contains("double") || hay.contains("two_sided") {
        ".doubleSidedO2h"
    } else if hay.contains("measure") || hay.contains("reprogram") {
        ".measureAndReprogram"
    } else {
        ".standardO2h"
    }
}

fn infer_o2h_query_count(hop: &HopVerification) -> u64 {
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

pub(super) fn emit_bad_event_evidence(hop: &HopVerification) -> String {
    let flag = lean_string(non_empty_detail(hop, "bad_event"));
    let bound = emit_rat_bound(&hop.loss_expr);
    let low = hop.detail.to_ascii_lowercase().replace(' ', "");
    let identical_outside = !(low.contains("identicaloutside=false")
        || low.contains("identical_outside=false")
        || low.contains("diff_outside"));
    format!(
        ".badEvent {{ badFlag := {flag}, identicalOutside := {identical_outside}, prBadBound := {bound} }}"
    )
}

fn extract_bracket_kv(detail: &str, prefix: &str) -> BTreeMap<String, String> {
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

pub(super) fn emit_hcoeff_evidence(hop: &HopVerification) -> String {
    let kv = extract_bracket_kv(&hop.detail, "h_coeff[");
    let total = emit_rat_bound(&hop.loss_expr);
    let bad_str = kv
        .get("bad")
        .filter(|s| !s.is_empty())
        .cloned()
        .unwrap_or_else(|| hop.loss_expr.clone());
    let ratio_str = kv
        .get("ratio")
        .filter(|s| !s.is_empty())
        .cloned()
        .unwrap_or_else(|| "0".to_string());
    let model_str = kv
        .get("model")
        .filter(|s| !s.is_empty())
        .cloned()
        .unwrap_or_else(|| non_empty_detail(hop, "h_coeff_transcript").to_string());
    let bad_rat = emit_rat_bound(&bad_str);
    let ratio_rat = emit_rat_bound(&ratio_str);
    format!(
        ".hCoeff {{ badTranscriptBound := {bad_rat}, goodRatioDeficit := {ratio_rat}, totalBound := {total}, transcriptModel := {} }}",
        lean_string(&model_str)
    )
}

pub(super) fn emit_indiff_evidence(hop: &HopVerification) -> String {
    let kv = extract_bracket_kv(&hop.detail, "indiff[");
    let sim = kv
        .get("sim")
        .filter(|s| !s.is_empty())
        .cloned()
        .unwrap_or_else(|| "Sim".to_string());
    let query_budget = kv
        .get("q")
        .and_then(|s| s.parse::<u64>().ok())
        .filter(|&v| v > 0)
        .unwrap_or(1);
    let capacity_bits = kv
        .get("c")
        .and_then(|s| s.parse::<u64>().ok())
        .filter(|&v| v > 0)
        .unwrap_or(256);
    let bound = emit_rat_bound(&hop.loss_expr);
    format!(
        ".indiff {{ simulatorName := {}, queryBudget := {query_budget}, capacityBits := {capacity_bits}, indiffBound := {bound} }}",
        lean_string(&sim)
    )
}

pub(super) fn emit_agm_evidence(hop: &HopVerification) -> String {
    let kv = extract_bracket_kv(&hop.detail, "agm[");
    let bits = kv
        .get("bits")
        .and_then(|s| s.parse::<u64>().ok())
        .filter(|&v| v > 0)
        .unwrap_or(256);
    let deg = kv
        .get("deg")
        .and_then(|s| s.parse::<u64>().ok())
        .filter(|&v| v > 0)
        .unwrap_or(1);
    let inputs = kv
        .get("inputs")
        .and_then(|s| s.parse::<u64>().ok())
        .unwrap_or(1);
    let scheme = kv
        .get("scheme")
        .filter(|s| !s.is_empty())
        .cloned()
        .unwrap_or_else(|| non_empty_detail(hop, "agm_scheme").to_string());
    let bound = emit_rat_bound(&hop.loss_expr);
    format!(
        ".agm {{ groupOrderBits := {bits}, polyDegree := {deg}, numGroupInputs := {inputs}, extractionBound := {bound}, schemeTag := {} }}",
        lean_string(&scheme)
    )
}

pub(super) fn emit_statistical_evidence(hop: &HopVerification) -> String {
    let method = infer_stat_method(hop);
    let dist = emit_rat_bound(&hop.loss_expr);
    let detail = lean_string(non_empty_detail(hop, "statistical"));
    format!(".statistical {{ method := {method}, distanceMax := {dist}, detail := {detail} }}")
}

fn emit_opt_reduction_endpoint_trace(opt: Option<&ReductionEndpointTraceIR>) -> String {
    let Some(trace) = opt else {
        return "none".to_string();
    };
    let (lhs_lean, rhs_lean) = if trace.reversed {
        (trace.rhs.to_lean(), trace.lhs.to_lean())
    } else {
        (trace.lhs.to_lean(), trace.rhs.to_lean())
    };
    let steps = trace
        .steps
        .iter()
        .map(|st| {
            let dir = RewriteDir::from_str(&st.direction);
            let before_expr = sexp_to_deep_crypto_expr(&st.before);
            let after_expr = sexp_to_deep_crypto_expr(&st.after);
            let path = find_rewrite_path(&st.rule_id, dir, &before_expr, &after_expr)
                .unwrap_or_default();
            let path_lit = format!(
                "[{}]",
                path.iter()
                    .map(|p| p.to_string())
                    .collect::<Vec<_>>()
                    .join(", ")
            );
            format!(
                "{{ ruleId := {}, dir := {}, path := {path_lit}, before := {}, after := {} }}",
                lean_string(&st.rule_id),
                dir.to_lean(),
                before_expr.to_lean(),
                after_expr.to_lean()
            )
        })
        .collect::<Vec<_>>()
        .join(", ");
    format!("some {{ lhs := {lhs_lean}, rhs := {rhs_lean}, steps := [{steps}] }}")
}

pub(super) fn emit_reduction_evidence(hop: &HopVerification, item: Option<&TheoremItem>) -> String {
    let assump_raw = extract_assumption_name(hop, item);
    let assump = lean_string(&assump_raw);
    let adv_name = lean_string(&format!("B_{}", sanitize_ident(&assump_raw)));
    let factor = infer_advantage_factor(&hop.loss_expr).to_lean();
    let loss_term = emit_rat_bound(&hop.loss_expr);
    let real_tr = emit_opt_reduction_endpoint_trace(hop.reduction_real_trace.as_ref());
    let ideal_tr = emit_opt_reduction_endpoint_trace(hop.reduction_ideal_trace.as_ref());
    format!(
        ".assumptionReduction {{ assumptionName := {assump}, adversaryName := {adv_name}, advantageFactor := {factor}, reductionLossTerm := {loss_term}, realEndpointTrace := {real_tr}, idealEndpointTrace := {ideal_tr} }}"
    )
}

pub(super) fn emit_qrom_o2h_evidence(hop: &HopVerification) -> String {
    let variant = infer_o2h_variant(hop);
    let query_count = infer_o2h_query_count(hop);
    let extract_bound = emit_rat_bound(&hop.loss_expr);
    let detail = lean_string(non_empty_detail(hop, "qrom_o2h"));
    format!(
        ".qromO2h {{ variant := {variant}, queryCount := {query_count}, extractBound := {extract_bound}, detail := {detail} }}"
    )
}

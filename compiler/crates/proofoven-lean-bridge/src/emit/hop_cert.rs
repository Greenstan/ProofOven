use super::cost_bound::{split_top_level, BoundNode, CostNode};
use super::ident::{lean_string, lean_string_list};
use proofoven_ir::TheoremItem;
use proofoven_prover::{HopStatus, HopVerification, TheoremProofReport};
use std::collections::BTreeSet;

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

fn extract_leading_factor(loss: &str) -> CostNode {
    let s = loss.trim();
    if s.is_empty() || s == "0" {
        return CostNode::Const(1);
    }
    if let Some((left, _)) = split_top_level(s, '*') {
        return CostNode::parse_or_var(left);
    }
    if let Some(c) = CostNode::parse_opt(s) {
        return c;
    }
    CostNode::Const(1)
}

pub(super) fn extract_arities(detail: &str) -> Vec<CostNode> {
    let mut out = Vec::new();
    for tok in detail.split(|c: char| !c.is_ascii_alphanumeric() && c != '_') {
        if let Ok(n) = tok.parse::<u64>() {
            if n > 0 {
                out.push(CostNode::Const(n));
            }
        }
    }
    if out.is_empty() {
        out.push(CostNode::Const(2));
    }
    out
}

pub(super) fn emit_hop_cert(hop: &HopVerification, item: Option<&TheoremItem>) -> String {
    let from = lean_string(&hop.from_game);
    let to = lean_string(&hop.to_game);
    let detail_text = if hop.detail.trim().is_empty() {
        hop.strategy.as_str()
    } else {
        hop.detail.as_str()
    };
    let detail = lean_string(detail_text);
    let bound = BoundNode::parse(&hop.loss_expr).to_lean();
    let strat_lower = hop.strategy.to_ascii_lowercase();

    // Hybrid lifts wrap their inner hop recursively so `isAdmitFree` checks inside too.
    if strat_lower.contains("hybrid") {
        let count = extract_leading_factor(&hop.loss_expr).to_lean();
        let inner = if hop.status == HopStatus::Admitted
            || hop.status == HopStatus::Failed
            || hop.status == HopStatus::Inconclusive
            || strat_lower.contains("admit")
            || strat_lower.contains("sorry")
        {
            format!("(.admitHop {from} {to} {detail} {bound})")
        } else if let Some(trace) = &hop.proof_trace {
            format!(
                "(.eggEquiv {from} {to} {})",
                lean_string_list(&trace.used_rules)
            )
        } else if detail_text.to_ascii_lowercase().contains("bad") {
            format!("(.badEvent {from} {to} {detail} {bound})")
        } else if detail_text.to_ascii_lowercase().contains("stat") {
            format!("(.statistical {from} {to} {detail} {bound})")
        } else {
            let assump = lean_string(&extract_assumption_name(hop, item));
            format!("(.assumptionReduction {from} {to} {assump} (.const 1))")
        };
        return format!(".hybridLift {from} {to} {count} {inner}");
    }

    // Any admitted, failed, or inconclusive hop MUST map to `.admitHop` so Lean rejects strict L3.
    if hop.status != HopStatus::Verified
        || strat_lower.contains("admit")
        || strat_lower.contains("sorry")
        || strat_lower.contains("todo")
    {
        return format!(".admitHop {from} {to} {detail} {bound}");
    }

    if strat_lower.contains("fork") || strat_lower.contains("rewinding") || strat_lower.contains("special_sound") {
        let arities = extract_arities(detail_text)
            .into_iter()
            .map(|c| c.to_lean())
            .collect::<Vec<_>>()
            .join(", ");
        return format!(".treeForking {from} {to} [{arities}] {bound}");
    }

    if strat_lower.contains("o2h") || strat_lower.contains("qrom") || strat_lower.contains("quantum_ro") {
        return format!(".qromO2h {from} {to} {detail} {bound}");
    }

    if strat_lower.contains("lrat") || strat_lower.contains("cryptanal") {
        let steps = extract_arities(detail_text)
            .first()
            .and_then(|n| match n {
                CostNode::Const(v) => Some(*v),
                _ => None,
            })
            .unwrap_or(0);
        return format!(".cryptanalyticLrat {from} {steps} {detail}");
    }

    if strat_lower.contains("bad")
        || strat_lower.contains("failure")
        || strat_lower.contains("collision")
        || strat_lower.contains("upto")
        || strat_lower.contains("up_to")
    {
        return format!(".badEvent {from} {to} {detail} {bound}");
    }

    if strat_lower.contains("h_coeff") || strat_lower.contains("hcoeff") {
        return format!(".statistical {from} {to} {detail} {bound}");
    }

    if strat_lower.contains("indiff") {
        return format!(".statistical {from} {to} {detail} {bound}");
    }

    if strat_lower == "agm"
        || strat_lower.starts_with("agm_")
        || strat_lower == "ggm"
        || strat_lower.starts_with("ggm_")
    {
        let assump = lean_string(&extract_assumption_name(hop, item));
        let factor = extract_leading_factor(&hop.loss_expr).to_lean();
        return format!(".assumptionReduction {from} {to} {assump} {factor}");
    }

    if strat_lower.contains("stat")
        || strat_lower.contains("tvd")
        || strat_lower.contains("leftover")
        || strat_lower.contains("lhl")
        || strat_lower.contains("entropy")
        || strat_lower.contains("schwartz")
        || strat_lower.contains("birthday")
    {
        return format!(".statistical {from} {to} {detail} {bound}");
    }

    if strat_lower.contains("lean") {
        return format!(".leanEscape {from} {to} {detail}");
    }

    if strat_lower.contains("assumption")
        || strat_lower.contains("reduction")
        || strat_lower.contains("reduce")
        || strat_lower.contains("ddh")
        || strat_lower.contains("cdh")
        || strat_lower.contains("dlog")
        || strat_lower.contains("prf")
        || strat_lower.contains("prp")
        || strat_lower.contains("prg")
        || strat_lower.contains("mlwe")
        || strat_lower.contains("lwe")
        || strat_lower.contains("mlkem")
        || strat_lower.contains("sis")
        || strat_lower.contains("rsa")
        || strat_lower.contains("lpn")
        || strat_lower.contains("fiat")
        || strat_lower.contains("rom")
        || strat_lower.contains("ind_")
        || strat_lower.contains("euf")
    {
        let assump = lean_string(&extract_assumption_name(hop, item));
        let factor = extract_leading_factor(&hop.loss_expr).to_lean();
        return format!(".assumptionReduction {from} {to} {assump} {factor}");
    }

    if let Some(trace) = &hop.proof_trace {
        let rules = if trace.used_rules.is_empty() {
            vec![hop.strategy.clone()]
        } else {
            trace.used_rules.clone()
        };
        return format!(".eggEquiv {from} {to} {}", lean_string_list(&rules));
    }

    // Default verified hop: equivalence rewrite tagged with strategy name.
    format!(
        ".eggEquiv {from} {to} {}",
        lean_string_list(&[hop.strategy.clone()])
    )
}

pub(super) fn collect_assumptions(thm: &TheoremProofReport, item: Option<&TheoremItem>) -> Vec<String> {
    let mut set = BTreeSet::new();
    if let Some(i) = item {
        for a in &i.assuming {
            let trimmed = a.trim();
            if !trimmed.is_empty() {
                set.insert(trimmed.to_string());
            }
        }
    }
    for hop in &thm.hops {
        let s = hop.strategy.to_ascii_lowercase();
        if s.contains("assumption")
            || s.contains("reduction")
            || s.contains("ddh")
            || s.contains("cdh")
            || s.contains("prf")
            || s.contains("mlwe")
            || s.contains("lwe")
            || s.contains("sis")
            || s.contains("fiat")
        {
            let name = extract_assumption_name(hop, item);
            if !name.is_empty() && name != "0" {
                set.insert(name);
            }
        }
    }
    set.into_iter().collect()
}

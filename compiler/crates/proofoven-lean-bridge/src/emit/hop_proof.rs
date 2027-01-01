use super::cost_bound::{split_top_level, CostNode};
use super::evidence::{
    emit_agm_evidence, emit_bad_event_evidence, emit_hcoeff_evidence, emit_indiff_evidence,
    emit_qrom_o2h_evidence, emit_reduction_evidence, emit_statistical_evidence, non_empty_detail,
};
use super::hop_cert::extract_arities;
use super::ident::{lean_string, lean_string_list};
use super::rat::RatBoundRepr;
use crate::crypto_expr::{find_rewrite_path, sexp_to_deep_crypto_expr, RewriteDir};
use proofoven_ir::TheoremItem;
use proofoven_prover::{HopStatus, HopVerification};
use proofoven_rewrite::RewriteProofTrace;

fn emit_hop_evidence(hop: &HopVerification, item: Option<&TheoremItem>) -> String {
    let detail_text = non_empty_detail(hop, "hop");
    let detail = lean_string(detail_text);
    let strat_lower = hop.strategy.to_ascii_lowercase();

    if strat_lower.contains("hybrid") {
        let count_expr = lean_string(&extract_leading_factor_str(&hop.loss_expr));
        let inner = if hop.status != HopStatus::Verified
            || strat_lower.contains("admit")
            || strat_lower.contains("sorry")
        {
            format!("(.admitHop {detail})")
        } else if let Some(trace) = &hop.proof_trace {
            emit_rewrite_trace_evidence(trace, &hop.strategy)
        } else if detail_text.to_ascii_lowercase().contains("bad") {
            format!("({})", emit_bad_event_evidence(hop))
        } else if detail_text.to_ascii_lowercase().contains("stat") {
            format!("({})", emit_statistical_evidence(hop))
        } else if detail_text.to_ascii_lowercase().contains("o2h")
            || detail_text.to_ascii_lowercase().contains("qrom")
        {
            format!("({})", emit_qrom_o2h_evidence(hop))
        } else {
            format!("({})", emit_reduction_evidence(hop, item))
        };
        return format!(".hybridLift {count_expr} {inner}");
    }

    if hop.status != HopStatus::Verified
        || strat_lower.contains("admit")
        || strat_lower.contains("sorry")
        || strat_lower.contains("todo")
    {
        return format!(".admitHop {detail}");
    }

    if strat_lower.contains("fork")
        || strat_lower.contains("rewinding")
        || strat_lower.contains("special_sound")
    {
        let arities = extract_arities(detail_text)
            .into_iter()
            .filter_map(|c| match c {
                CostNode::Const(n) if n > 0 => Some(n.to_string()),
                _ => None,
            })
            .collect::<Vec<_>>();
        let arities_lit = if arities.is_empty() {
            "[2]".to_string()
        } else {
            format!("[{}]", arities.join(", "))
        };
        return format!(".treeForking {arities_lit}");
    }

    if strat_lower.contains("h_coeff") || strat_lower.contains("hcoeff") {
        return emit_hcoeff_evidence(hop);
    }

    if strat_lower.contains("indiff") {
        return emit_indiff_evidence(hop);
    }

    if strat_lower == "agm"
        || strat_lower.starts_with("agm_")
        || strat_lower == "ggm"
        || strat_lower.starts_with("ggm_")
    {
        return emit_agm_evidence(hop);
    }

    if strat_lower.contains("o2h")
        || strat_lower.contains("qrom")
        || strat_lower.contains("quantum_ro")
    {
        return emit_qrom_o2h_evidence(hop);
    }

    if strat_lower.contains("bad")
        || strat_lower.contains("failure")
        || strat_lower.contains("collision")
        || strat_lower.contains("upto")
        || strat_lower.contains("up_to")
    {
        return emit_bad_event_evidence(hop);
    }

    if strat_lower.contains("stat")
        || strat_lower.contains("tvd")
        || strat_lower.contains("leftover")
        || strat_lower.contains("lhl")
        || strat_lower.contains("entropy")
        || strat_lower.contains("schwartz")
        || strat_lower.contains("birthday")
    {
        return emit_statistical_evidence(hop);
    }

    if strat_lower.contains("lean") {
        return format!(".leanWitness {detail}");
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
        return emit_reduction_evidence(hop, item);
    }

    if let Some(trace) = &hop.proof_trace {
        return emit_rewrite_trace_evidence(trace, &hop.strategy);
    }

    let label = if hop.strategy.trim().is_empty() {
        "equiv".to_string()
    } else {
        hop.strategy.clone()
    };
    format!(".equivStrategy {}", lean_string_list(&[label]))
}

fn emit_rewrite_trace_evidence(trace: &RewriteProofTrace, fallback_strategy: &str) -> String {
    if !trace.steps.is_empty() {
        let lhs_expr = sexp_to_deep_crypto_expr(&trace.lhs);
        let rhs_expr = sexp_to_deep_crypto_expr(&trace.rhs);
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
        if trace.reversed {
            format!(
                "(.cryptoExprEquiv {} {} [{steps}] true)",
                lhs_expr.to_lean(),
                rhs_expr.to_lean()
            )
        } else {
            format!(
                "(.cryptoExprEquiv {} {} [{steps}])",
                lhs_expr.to_lean(),
                rhs_expr.to_lean()
            )
        }
    } else if trace.lhs == trace.rhs && !trace.lhs.trim().is_empty() {
        let expr = sexp_to_deep_crypto_expr(&trace.lhs);
        let e_lean = expr.to_lean();
        format!("(.cryptoExprEquiv {e_lean} {e_lean} [])")
    } else {
        let labels = if trace.used_rules.is_empty() {
            vec![fallback_strategy.to_string()]
        } else {
            trace.used_rules.clone()
        };
        format!("(.equivStrategy {})", lean_string_list(&labels))
    }
}

fn extract_leading_factor_str(loss: &str) -> String {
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

pub(super) fn emit_hop_proof(hop: &HopVerification, item: Option<&TheoremItem>) -> String {
    let from = lean_string(&hop.from_game);
    let to = lean_string(&hop.to_game);
    let loss = RatBoundRepr::parse(&hop.loss_expr).to_lean();
    let evidence = emit_hop_evidence(hop, item);
    format!(
        "{{ fromGame := {from}, toGame := {to}, loss := {loss}, evidence := {evidence} }}"
    )
}

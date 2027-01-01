//! Hop evidence construction helpers for V1 certificate emission.

use super::bound_parse::parse_rat_bound;
use super::convert::convert_expr;
use super::extract::{
    allowed_axioms_vec, extract_assumption_name, extract_bracket_kv, extract_leading_factor_str,
    infer_advantage_factor, infer_o2h_query_count, infer_o2h_variant, infer_stat_method,
    is_quantum_threat_item, non_empty_detail,
};
use crate::crypto_expr::{
    find_rewrite_path, sexp_to_deep_crypto_expr, RewriteDir as BridgeRewriteDir,
};
use crate::emit::sanitize_ident;
use proofoven_certcheck::{
    lookup_rule, lookup_rule_ref, AgmEvidence, BadEventEvidence, CryptoExprStep, ExprPath,
    HCoeffEvidence, HopEvidence, IndiffEvidence, LeanWitnessEvidence, QromO2hEvidence, RatBound,
    ReductionEndpointTrace, ReductionEvidence, RewriteDir, StatMethod, StatisticalEvidence,
};
use proofoven_ir::{TheoremItem, TypedIr};
use proofoven_prover::{HopStatus, HopVerification, ReductionEndpointTraceIR};
use std::collections::BTreeSet;

fn convert_rewrite_trace(
    trace: &proofoven_rewrite::RewriteProofTrace,
    fallback_label: &str,
) -> HopEvidence {
    if !trace.steps.is_empty() {
        let lhs_deep = sexp_to_deep_crypto_expr(&trace.lhs);
        let rhs_deep = sexp_to_deep_crypto_expr(&trace.rhs);
        let lhs = convert_expr(&lhs_deep);
        let rhs = convert_expr(&rhs_deep);

        let mut steps = Vec::with_capacity(trace.steps.len());
        for st in &trace.steps {
            let bridge_dir = BridgeRewriteDir::from_str(&st.direction);
            let dir = match bridge_dir {
                BridgeRewriteDir::Forward => RewriteDir::Forward,
                BridgeRewriteDir::Backward => RewriteDir::Backward,
            };
            let before_deep = sexp_to_deep_crypto_expr(&st.before);
            let after_deep = sexp_to_deep_crypto_expr(&st.after);
            let before_ce = convert_expr(&before_deep);
            let indices = find_rewrite_path(&st.rule_id, bridge_dir, &before_deep, &after_deep)
                .unwrap_or_default();
            let path = ExprPath::from_indices(&indices, &before_ce).unwrap_or(ExprPath::Here);
            steps.push(CryptoExprStep {
                rule_id: st.rule_id.clone(),
                dir,
                path,
            });
        }
        return HopEvidence::CryptoExprEquiv {
            lhs,
            rhs,
            steps,
            reversed: trace.reversed,
        };
    }

    if trace.lhs == trace.rhs && !trace.lhs.trim().is_empty() {
        let expr = convert_expr(&sexp_to_deep_crypto_expr(&trace.lhs));
        return HopEvidence::CryptoExprEquiv {
            lhs: expr.clone(),
            rhs: expr,
            steps: Vec::new(),
            reversed: false,
        };
    }

    // If trace carries a registered rule ID in `used_rules`, instantiate its canonical 1-step witness.
    for rule_id in &trace.used_rules {
        if let Some(rule) = lookup_rule(rule_id) {
            return HopEvidence::CryptoExprEquiv {
                lhs: rule.lhs,
                rhs: rule.rhs,
                steps: vec![CryptoExprStep {
                    rule_id: rule_id.clone(),
                    dir: RewriteDir::Forward,
                    path: ExprPath::Here,
                }],
                reversed: false,
            };
        }
    }

    HopEvidence::LeanWitness(LeanWitnessEvidence {
        theorem_name: format!("equiv_{}", sanitize_ident(fallback_label)),
        axioms: allowed_axioms_vec(),
    })
}

fn find_registered_rule_in_text(text: &str) -> Option<String> {
    for tok in text.split(|c: char| !c.is_ascii_alphanumeric() && c != '_') {
        if tok.starts_with("rw_") && lookup_rule_ref(tok).is_some() {
            return Some(tok.to_string());
        }
    }
    None
}

pub(super) fn convert_hop_evidence(
    hop: &HopVerification,
    loss: &RatBound,
    item: Option<&TheoremItem>,
    ir: &TypedIr,
    assumptions_out: &mut BTreeSet<String>,
) -> HopEvidence {
    let detail_text = non_empty_detail(hop, "hop");
    let strat_lower = hop.strategy.to_ascii_lowercase();

    if strat_lower.contains("hybrid") {
        let count_expr = extract_leading_factor_str(&hop.loss_expr);
        let inner = if hop.status != HopStatus::Verified
            || strat_lower.contains("admit")
            || strat_lower.contains("sorry")
        {
            HopEvidence::Admit {
                reason: detail_text.to_string(),
            }
        } else if let Some(trace) = &hop.proof_trace {
            convert_rewrite_trace(trace, &hop.strategy)
        } else if detail_text.to_ascii_lowercase().contains("bad") {
            build_bad_event(hop, loss)
        } else if detail_text.to_ascii_lowercase().contains("stat") {
            build_statistical(hop, loss)
        } else if detail_text.to_ascii_lowercase().contains("o2h")
            || detail_text.to_ascii_lowercase().contains("qrom")
        {
            build_qrom_o2h(hop, loss)
        } else {
            build_reduction(hop, loss, item, assumptions_out)
        };
        return HopEvidence::HybridLift {
            count_expr,
            inner: Box::new(inner),
        };
    }

    if hop.status != HopStatus::Verified
        || strat_lower.contains("admit")
        || strat_lower.contains("sorry")
        || strat_lower.contains("todo")
    {
        return HopEvidence::Admit {
            reason: detail_text.to_string(),
        };
    }

    if strat_lower.contains("h_coeff") || strat_lower.contains("hcoeff") {
        let kv = extract_bracket_kv(&hop.detail, "h_coeff[");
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
            .unwrap_or_else(|| detail_text.to_string());
        return HopEvidence::HCoeff(HCoeffEvidence {
            bad_flag: model_str,
            bad_prob_bound: parse_rat_bound(&bad_str),
            ratio_deficit_bound: parse_rat_bound(&ratio_str),
        });
    }

    if strat_lower.contains("indiff") {
        let kv = extract_bracket_kv(&hop.detail, "indiff[");
        let simulator = kv
            .get("sim")
            .filter(|s| !s.is_empty())
            .cloned()
            .unwrap_or_else(|| "Sim".to_string());
        let low = hop.detail.to_ascii_lowercase().replace(' ', "");
        let sim_isolated = !(low.contains("sim_isolated=false")
            || low.contains("simisolated=false")
            || low.contains("secretescape"));
        return HopEvidence::Indiff(IndiffEvidence {
            construction: hop.from_game.clone(),
            ideal_primitive: hop.to_game.clone(),
            simulator,
            sim_isolated,
            dist_bound: loss.clone(),
        });
    }

    if strat_lower == "agm"
        || strat_lower.starts_with("agm_")
        || strat_lower == "ggm"
        || strat_lower.starts_with("ggm_")
    {
        let kv = extract_bracket_kv(&hop.detail, "agm[");
        let field_bits = kv
            .get("bits")
            .and_then(|s| s.parse::<u64>().ok())
            .filter(|&v| v > 0)
            .unwrap_or(256);
        let poly_degree = kv
            .get("deg")
            .and_then(|s| s.parse::<u64>().ok())
            .filter(|&v| v > 0)
            .unwrap_or(1);
        let group_name = kv
            .get("scheme")
            .filter(|s| !s.is_empty())
            .cloned()
            .unwrap_or_else(|| "G".to_string());
        let assumption_name = extract_assumption_name(hop, item);
        assumptions_out.insert(assumption_name.clone());
        return HopEvidence::Agm(AgmEvidence {
            group_name,
            assumption_name,
            poly_degree,
            field_bits,
            extract_bound: loss.clone(),
            quantum_threat: is_quantum_threat_item(item, ir),
        });
    }

    if strat_lower.contains("o2h")
        || strat_lower.contains("qrom")
        || strat_lower.contains("quantum_ro")
    {
        return build_qrom_o2h(hop, loss);
    }

    if strat_lower.contains("bad")
        || strat_lower.contains("failure")
        || strat_lower.contains("collision")
        || strat_lower.contains("upto")
        || strat_lower.contains("up_to")
    {
        return build_bad_event(hop, loss);
    }

    if strat_lower.contains("stat")
        || strat_lower.contains("tvd")
        || strat_lower.contains("leftover")
        || strat_lower.contains("lhl")
        || strat_lower.contains("entropy")
        || strat_lower.contains("schwartz")
        || strat_lower.contains("birthday")
    {
        return build_statistical(hop, loss);
    }

    if strat_lower.contains("fork")
        || strat_lower.contains("rewinding")
        || strat_lower.contains("special_sound")
    {
        if item.is_some_and(|i| !i.assuming.is_empty()) {
            return build_reduction(hop, loss, item, assumptions_out);
        }
        return HopEvidence::Statistical(StatisticalEvidence {
            method: StatMethod::Custom("tree_forking".to_string()),
            detail: detail_text.to_string(),
            distance_max: loss.clone(),
        });
    }

    if strat_lower.contains("lean") {
        return HopEvidence::LeanWitness(LeanWitnessEvidence {
            theorem_name: detail_text.to_string(),
            axioms: allowed_axioms_vec(),
        });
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
        return build_reduction(hop, loss, item, assumptions_out);
    }

    if let Some(trace) = &hop.proof_trace {
        return convert_rewrite_trace(trace, detail_text);
    }

    // Check if the hop cites a canonical rewrite rule ID directly in detail/strategy.
    if loss.is_zero() {
        if let Some(rule_id) =
            find_registered_rule_in_text(&hop.detail).or_else(|| find_registered_rule_in_text(&hop.strategy))
        {
            if let Some(rule) = lookup_rule(&rule_id) {
                return HopEvidence::CryptoExprEquiv {
                    lhs: rule.lhs,
                    rhs: rule.rhs,
                    steps: vec![CryptoExprStep {
                        rule_id,
                        dir: RewriteDir::Forward,
                        path: ExprPath::Here,
                    }],
                    reversed: false,
                };
            }
        }
    }

    // Spec 14 PRF-16: Never fabricate a synthetic `LeanWitness` when a rewrite hop has no
    // replayable trace and no registered rule ID; emit an explicit `Admit` so L3 rejects it.
    if loss.is_zero() {
        HopEvidence::Admit {
            reason: format!("unverified zero-loss hop without replayable trace: {detail_text}"),
        }
    } else {
        HopEvidence::Statistical(StatisticalEvidence {
            method: StatMethod::Custom(non_empty_detail(hop, "equiv").to_string()),
            detail: detail_text.to_string(),
            distance_max: loss.clone(),
        })
    }
}

fn build_bad_event(hop: &HopVerification, loss: &RatBound) -> HopEvidence {
    let flag = non_empty_detail(hop, "bad_event").to_string();
    let low = hop.detail.to_ascii_lowercase().replace(' ', "");
    let identical_outside = !(low.contains("identicaloutside=false")
        || low.contains("identical_outside=false")
        || low.contains("diff_outside"));
    HopEvidence::BadEvent(BadEventEvidence {
        bad_flag: flag,
        identical_outside,
        pr_bad_bound: loss.clone(),
    })
}

fn build_statistical(hop: &HopVerification, loss: &RatBound) -> HopEvidence {
    HopEvidence::Statistical(StatisticalEvidence {
        method: infer_stat_method(hop),
        detail: non_empty_detail(hop, "statistical").to_string(),
        distance_max: loss.clone(),
    })
}

fn convert_reduction_endpoint_trace(
    trace: &ReductionEndpointTraceIR,
) -> ReductionEndpointTrace {
    let lhs = convert_expr(&trace.lhs);
    let rhs = convert_expr(&trace.rhs);
    let mut steps = Vec::with_capacity(trace.steps.len());
    for st in &trace.steps {
        let bridge_dir = BridgeRewriteDir::from_str(&st.direction);
        let dir = match bridge_dir {
            BridgeRewriteDir::Forward => RewriteDir::Forward,
            BridgeRewriteDir::Backward => RewriteDir::Backward,
        };
        let before_deep = sexp_to_deep_crypto_expr(&st.before);
        let after_deep = sexp_to_deep_crypto_expr(&st.after);
        let before_ce = convert_expr(&before_deep);
        let indices = find_rewrite_path(&st.rule_id, bridge_dir, &before_deep, &after_deep)
            .unwrap_or_default();
        let path = ExprPath::from_indices(&indices, &before_ce).unwrap_or(ExprPath::Here);
        steps.push(CryptoExprStep {
            rule_id: st.rule_id.clone(),
            dir,
            path,
        });
    }
    if trace.reversed {
        ReductionEndpointTrace {
            lhs: rhs,
            rhs: lhs,
            steps,
        }
    } else {
        ReductionEndpointTrace { lhs, rhs, steps }
    }
}

fn build_reduction(
    hop: &HopVerification,
    loss: &RatBound,
    item: Option<&TheoremItem>,
    assumptions_out: &mut BTreeSet<String>,
) -> HopEvidence {
    let assumption_name = extract_assumption_name(hop, item);
    if !assumption_name.trim().is_empty() {
        assumptions_out.insert(assumption_name.clone());
    }
    let adversary_name = format!("B_{}", sanitize_ident(&assumption_name));
    let advantage_factor = infer_advantage_factor(&hop.loss_expr);
    let real_endpoint_trace = hop
        .reduction_real_trace
        .as_ref()
        .map(convert_reduction_endpoint_trace);
    let ideal_endpoint_trace = hop
        .reduction_ideal_trace
        .as_ref()
        .map(convert_reduction_endpoint_trace);
    HopEvidence::Reduction(ReductionEvidence {
        assumption_name,
        adversary_name,
        advantage_factor,
        reduction_loss_term: loss.clone(),
        real_endpoint_trace,
        ideal_endpoint_trace,
    })
}

fn build_qrom_o2h(hop: &HopVerification, loss: &RatBound) -> HopEvidence {
    HopEvidence::QromO2h(QromO2hEvidence {
        variant: infer_o2h_variant(hop),
        query_count: infer_o2h_query_count(hop),
        detail: non_empty_detail(hop, "qrom_o2h").to_string(),
        extract_bound: loss.clone(),
    })
}

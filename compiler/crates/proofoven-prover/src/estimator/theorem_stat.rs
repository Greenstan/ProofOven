use std::collections::BTreeMap;

use crate::bound_algebra::BoundExpr;
use crate::types::{AssumptionBitSecurity, SecurityRegime};
use crate::verdict_status::EstimateStatus;

use super::lookup::normalize_ident_key;
use super::numer::NumerShape;
use super::numer_eval::{eval_log2_numeric_str, eval_numer_expr_log2, eval_numeric_str};
use super::types::{floor1, push_issue, round1, EstimatorIssue, RefineProfile};

#[allow(clippy::too_many_arguments)]
pub(super) fn evaluate_constant_and_stat_terms(
    bound: &BoundExpr,
    target_bits: f64,
    is_quantum: bool,
    delta: f64,
    delta_defined: bool,
    q_param: f64,
    q_defined: bool,
    q_h: f64,
    q_h_defined: bool,
    lambda_opt: Option<f64>,
    stat_profile_params: &BTreeMap<String, String>,
    active_terms: &mut Vec<f64>,
    worst_provable: &mut f64,
    worst_direct: &mut f64,
    worst_gap: &mut f64,
    bottleneck: &mut String,
    components: &mut Vec<AssumptionBitSecurity>,
    overall_conditional: &mut Vec<String>,
    issues: &mut Vec<EstimatorIssue>,
) {
    // 2. Evaluate exact constant statistical loss (e.g. `1/4` -> 2 bits, `1/2^100` -> 100 bits).
    if bound.exact_constant.is_pos() {
        let bits = bound.exact_constant.neg_log2_abs().max(0.0);
        active_terms.push(bits);
        let meets = bits > 0.0 && bits + 1e-9 >= target_bits;
        if bits < *worst_provable {
            *worst_provable = bits;
            *worst_direct = bits;
            *worst_gap = 0.0;
            *bottleneck = "StatisticalConstant".to_string();
        }
        components.push(AssumptionBitSecurity {
            assumption: "StatisticalConstant".to_string(),
            estimator: "ExactProbability".to_string(),
            status: EstimateStatus::Ok,
            key_cap_derived: false,
            family_id: "statistical".to_string(),
            direct_classical_bits: floor1(bits),
            tightness_loss_bits: 0.0,
            provable_classical_bits: floor1(bits),
            direct_quantum_bits: Some(floor1(bits)),
            provable_quantum_bits: Some(floor1(bits)),
            meets_target: meets,
            conditional_on: Vec::new(),
        });
    }

    // 3. Evaluate statistical terms (e.g. `(delta + q_H)^2 / 2^lambda`) in log2 space.
    for (st, coeff_exact) in &bound.exact_stat_terms {
        let coeff_log2 = if coeff_exact.is_pos() {
            -coeff_exact.neg_log2_abs()
        } else {
            0.0
        };
        match st {
            crate::bound_algebra::StatTerm::Pow2Ratio { numer, pow2_sym } => {
                // AUD-EST-04 / AUD-EST-6: never substitute `ro_output_bits` or `target_bits` for `lambda`.
                let mut exp_missing = false;
                let base_lam = if pow2_sym == "lambda" {
                    if let Some(l) = lambda_opt {
                        l
                    } else {
                        exp_missing = true;
                        push_issue(
                            issues,
                            "E_NAME_UNDEFINED",
                            format!(
                                "statistical term '{}' references undefined symbol 'lambda'",
                                st.format_atom()
                            ),
                            "Declare `secparam lambda = ...` or set `lambda` in `refine ... profile:`.".to_string(),
                        );
                        0.0
                    }
                } else if let Some(v) = eval_numeric_str(pow2_sym) {
                    v
                } else if let Some(v) = stat_profile_params
                    .get(&normalize_ident_key(pow2_sym))
                    .and_then(|s| eval_numeric_str(s))
                {
                    v
                } else {
                    exp_missing = true;
                    push_issue(
                        issues,
                        "E_NAME_UNDEFINED",
                        format!(
                            "statistical term '{}' references undefined exponent symbol '{pow2_sym}'",
                            st.format_atom()
                        ),
                        format!("Define `{pow2_sym}` in `refine ... profile:` / `params:`."),
                    );
                    0.0
                };
                let mut numer_missing = false;
                let numer_parsed = eval_numer_expr_log2(
                    numer,
                    delta,
                    delta_defined,
                    q_param,
                    q_defined,
                    q_h,
                    q_h_defined,
                    lambda_opt,
                    &stat_profile_params,
                    &mut |sym: &str| {
                        numer_missing = true;
                        push_issue(
                            issues,
                            "E_NAME_UNDEFINED",
                            format!(
                                "statistical term '{}' references undefined symbol '{sym}'",
                                st.format_atom()
                            ),
                            format!("Define `{sym}` in `refine ... profile:` / `params:`."),
                        );
                    },
                );
                let (bits, q_bits, estimator_label, bottleneck_prefix, is_unknown) =
                    match numer_parsed {
                        Ok((numer_log2, shape)) => {
                            if exp_missing || numer_missing {
                                (0.0, 0.0, "UnknownTerm(unmodeled)", "UnknownStat/", true)
                            } else {
                                let bits_c = (base_lam - coeff_log2 - numer_log2).max(0.0);
                                match shape {
                                    NumerShape::Poly { degree: 0 } => {
                                        (bits_c, bits_c, "ExactProbability", "Stat/", false)
                                    }
                                    NumerShape::Poly { degree: 1 } => {
                                        let qb = (base_lam - coeff_log2 - 2.0 * numer_log2)
                                            .max(0.0)
                                            .min((bits_c * 0.5).max(0.0));
                                        (bits_c, qb, "GroverBound", "LinearStat/", false)
                                    }
                                    NumerShape::Poly { degree: 2 } => {
                                        let qb = (base_lam - coeff_log2 - 1.5 * numer_log2)
                                            .max(0.0)
                                            .min((bits_c * 2.0 / 3.0).max(0.0));
                                        (bits_c, qb, "BirthdayBound", "Birthday/", false)
                                    }
                                    NumerShape::Poly { degree: _ } => {
                                        let qb = bits_c
                                            .min((base_lam - coeff_log2 - 1.5 * numer_log2).max(0.0))
                                            .min((bits_c * 2.0 / 3.0).max(0.0))
                                            .min((base_lam * 0.5).max(0.0))
                                            .max(0.0);
                                        (bits_c, qb, "QromBound", "Qrom/", false)
                                    }
                                }
                            }
                        }
                        Err(ref reason) => {
                            push_issue(
                                issues,
                                "E_REFINE_PARAM_MISMATCH",
                                format!(
                                    "statistical term '{}' has an unsupported numerator '{numer}': {reason}",
                                    st.format_atom()
                                ),
                                "Use a polynomial expression over profile parameters (e.g. `q_H / 2^lambda` or `q_H^2 / 2^lambda`).".to_string(),
                            );
                            (0.0, 0.0, "UnknownTerm(unmodeled)", "UnknownStat/", true)
                        }
                    };
                let active_bits = if is_quantum { q_bits } else { bits };
                active_terms.push(active_bits);
                let meets = active_bits > 0.0 && active_bits + 1e-9 >= target_bits && !is_unknown;
                if active_bits < *worst_provable {
                    *worst_provable = active_bits;
                    *worst_direct = active_bits;
                    *worst_gap = 0.0;
                    *bottleneck = format!("{bottleneck_prefix}{}", st.format_atom());
                }
                let cond = if is_unknown && numer_parsed.is_err() {
                    vec![format!(
                        "unknown statistical term `{}` (0 bits proven)",
                        st.format_atom()
                    )]
                } else {
                    Vec::new()
                };
                for c in &cond {
                    if !overall_conditional.iter().any(|x| x == c) {
                        overall_conditional.push(c.clone());
                    }
                }
                components.push(AssumptionBitSecurity {
                    assumption: st.format_atom(),
                    estimator: estimator_label.to_string(),
                    status: if is_unknown {
                        EstimateStatus::UnknownTerm
                    } else {
                        EstimateStatus::Ok
                    },
                    key_cap_derived: false,
                    family_id: "statistical".to_string(),
                    direct_classical_bits: floor1(bits),
                    tightness_loss_bits: 0.0,
                    provable_classical_bits: floor1(bits),
                    direct_quantum_bits: Some(floor1(q_bits)),
                    provable_quantum_bits: Some(floor1(q_bits)),
                    meets_target: meets,
                    conditional_on: cond,
                });
            }
            crate::bound_algebra::StatTerm::Negl(_) => {
                // Asymptotic `negl(lambda)` cannot satisfy a concrete target without refinement.
                let bits = 0.0;
                active_terms.push(bits);
                if bits < *worst_provable {
                    *worst_provable = bits;
                    *worst_direct = bits;
                    *worst_gap = 0.0;
                    *bottleneck = st.format_atom();
                }
                let cond = vec![format!(
                    "asymptotic `{}` bound (0 bits proven without a refined concrete bound)",
                    st.format_atom()
                )];
                for c in &cond {
                    if !overall_conditional.iter().any(|x| x == c) {
                        overall_conditional.push(c.clone());
                    }
                }
                components.push(AssumptionBitSecurity {
                    assumption: st.format_atom(),
                    estimator: "AsymptoticNegligible".to_string(),
                    status: EstimateStatus::AsymptoticNegligible,
                    key_cap_derived: false,
                    family_id: "statistical".to_string(),
                    direct_classical_bits: 0.0,
                    tightness_loss_bits: 0.0,
                    provable_classical_bits: 0.0,
                    direct_quantum_bits: Some(0.0),
                    provable_quantum_bits: Some(0.0),
                    meets_target: false,
                    conditional_on: cond,
                });
            }
            crate::bound_algebra::StatTerm::Raw(r) => {
                if let Some(val) = eval_numeric_str(r) {
                    if val > 0.0 && val < 1.0 {
                        let bits = (-(val * coeff_exact.to_f64()).log2()).max(0.0);
                        // R5-EST-04: quantum mode applies Grover factor to raw statistical terms.
                        let active_bits = if is_quantum { bits * 0.5 } else { bits };
                        active_terms.push(active_bits);
                        if active_bits < *worst_provable {
                            *worst_provable = active_bits;
                            *worst_direct = active_bits;
                            *worst_gap = 0.0;
                            *bottleneck = r.clone();
                        }
                        components.push(AssumptionBitSecurity {
                            assumption: r.clone(),
                            estimator: "ExactProbability".to_string(),
                            status: EstimateStatus::Ok,
                            key_cap_derived: false,
                            family_id: "statistical".to_string(),
                            direct_classical_bits: floor1(bits),
                            tightness_loss_bits: 0.0,
                            provable_classical_bits: floor1(bits),
                            direct_quantum_bits: Some(floor1(bits * 0.5)),
                            provable_quantum_bits: Some(floor1(bits * 0.5)),
                            meets_target: active_bits > 0.0 && active_bits + 1e-9 >= target_bits,
                            conditional_on: Vec::new(),
                        });
                    } else {
                        active_terms.push(0.0);
                        let cond = vec![format!(
                            "unknown statistical term `{r}` (0 bits proven)"
                        )];
                        for c in &cond {
                            if !overall_conditional.iter().any(|x| x == c) {
                                overall_conditional.push(c.clone());
                            }
                        }
                        if 0.0 < *worst_provable {
                            *worst_provable = 0.0;
                            *worst_direct = 0.0;
                            *worst_gap = 0.0;
                            *bottleneck = r.clone();
                        }
                        components.push(AssumptionBitSecurity {
                            assumption: r.clone(),
                            estimator: "UnknownTerm(unmodeled)".to_string(),
                            status: EstimateStatus::UnknownTerm,
                            key_cap_derived: false,
                            family_id: "statistical".to_string(),
                            direct_classical_bits: 0.0,
                            tightness_loss_bits: 0.0,
                            provable_classical_bits: 0.0,
                            direct_quantum_bits: Some(0.0),
                            provable_quantum_bits: Some(0.0),
                            meets_target: false,
                            conditional_on: cond,
                        });
                    }
                } else {
                    if r.starts_with("invalid_") {
                        push_issue(
                            issues,
                            "E_REFINE_PARAM_MISMATCH",
                            format!("invalid bound term '{r}' could not be evaluated"),
                            "Fix cyclic or malformed constant/arithmetic expressions in `bound:`.".to_string(),
                        );
                    }
                    active_terms.push(0.0);
                    let cond = vec![format!("unknown statistical term `{r}` (0 bits proven)")];
                    for c in &cond {
                        if !overall_conditional.iter().any(|x| x == c) {
                            overall_conditional.push(c.clone());
                        }
                    }
                    if 0.0 < *worst_provable {
                        *worst_provable = 0.0;
                        *worst_direct = 0.0;
                        *worst_gap = 0.0;
                        *bottleneck = r.clone();
                    }
                    components.push(AssumptionBitSecurity {
                        assumption: r.clone(),
                        estimator: "UnknownTerm(unmodeled)".to_string(),
                        status: EstimateStatus::UnknownTerm,
                        key_cap_derived: false,
                        family_id: "statistical".to_string(),
                        direct_classical_bits: 0.0,
                        tightness_loss_bits: 0.0,
                        provable_classical_bits: 0.0,
                        direct_quantum_bits: Some(0.0),
                        provable_quantum_bits: Some(0.0),
                        meets_target: false,
                        conditional_on: cond,
                    });
                }
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn apply_mac_tag_cap(
    profile: &RefineProfile,
    stat_profile_params: &BTreeMap<String, String>,
    is_quantum: bool,
    target_bits: f64,
    regime: &mut SecurityRegime,
    total_provable: &mut f64,
    worst_direct: &mut f64,
    worst_gap: &mut f64,
    bottleneck: &mut String,
    components: &mut Vec<AssumptionBitSecurity>,
) {
    if let Some(tag_bits) = profile.scheme_mac_tag_bits {
        let tag_bits_pos = tag_bits.max(0.0);
        let q_v_log2 = stat_profile_params
            .get("qv")
            .and_then(|s| eval_log2_numeric_str(s))
            .filter(|v| v.is_finite())
            .map(|v| v.max(0.0))
            .unwrap_or(0.0);
        let cap_c = (tag_bits_pos - q_v_log2).max(0.0);
        let cap_q = (tag_bits_pos * 0.5 - q_v_log2).max(0.0);
        let active_cap = if is_quantum { cap_q } else { cap_c };
        if active_cap + 1e-9 < *total_provable || *regime == SecurityRegime::PerfectIT {
            if *regime == SecurityRegime::PerfectIT {
                *regime = SecurityRegime::StatisticalIT;
            }
            *total_provable = active_cap;
            *worst_direct = if is_quantum {
                tag_bits_pos * 0.5
            } else {
                tag_bits_pos
            };
            *worst_gap = (*worst_direct - active_cap).max(0.0);
            *bottleneck = format!("MacTagCap({tag_bits_pos:.0}-bit)");
            components.push(AssumptionBitSecurity {
                assumption: format!("MacTagCap({tag_bits_pos:.0}-bit, q_V=2^{q_v_log2:.1})"),
                estimator: format!("TagGuessingBound({tag_bits_pos:.0}-bit)"),
                status: EstimateStatus::Ok,
                key_cap_derived: false,
                family_id: "mac_tag_cap".to_string(),
                direct_classical_bits: floor1(tag_bits_pos),
                tightness_loss_bits: round1(q_v_log2),
                provable_classical_bits: floor1(cap_c),
                direct_quantum_bits: Some(floor1(tag_bits_pos * 0.5)),
                provable_quantum_bits: Some(floor1(cap_q)),
                meets_target: active_cap > 0.0 && active_cap + 1e-9 >= target_bits,
                conditional_on: Vec::new(),
            });
        }
    }
}

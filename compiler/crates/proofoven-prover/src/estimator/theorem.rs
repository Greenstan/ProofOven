use std::collections::{BTreeMap, BTreeSet};

use proofoven_ir::OvenVerdict;

use crate::bound_algebra::BoundExpr;
use crate::types::{AssumptionBitSecurity, ComplexityEstimate, ProverConfig, SecurityRegime};

use super::disjunct::evaluate_disjunction_or_single;
use super::lookup::normalize_ident_key;
use super::numer_eval::eval_sym_coeff;
use super::recommendations::build_suggestions;
use super::resolve_helpers::lookup_sub_unit_profile_multiplier;
use super::theorem_stat::{apply_mac_tag_cap, evaluate_constant_and_stat_terms};
use super::types::{
    floor1, push_issue, push_issue_with_verdict, round1, union_bound_bits, EstimatorIssue,
    RefineProfile,
};

/// Compute concrete bit-security & tightness dossier for a theorem's proved bound.
pub fn estimate_theorem(
    target_name: &str,
    bound: &BoundExpr,
    profile: &RefineProfile,
    cfg: &ProverConfig,
    has_forking_root_loss: bool,
) -> ComplexityEstimate {
    estimate_theorem_with_issues(target_name, bound, profile, cfg, has_forking_root_loss).0
}

/// Same as [`estimate_theorem`], also returning estimator configuration diagnostics.
pub fn estimate_theorem_with_issues(
    target_name: &str,
    bound: &BoundExpr,
    profile: &RefineProfile,
    cfg: &ProverConfig,
    has_forking_root_loss: bool,
) -> (ComplexityEstimate, Vec<EstimatorIssue>) {
    let forked_assumps: BTreeSet<String> = if has_forking_root_loss {
        bound.adv_terms.keys().map(|k| k.name.clone()).collect()
    } else {
        BTreeSet::new()
    };
    estimate_theorem_with_issues_forked(target_name, bound, profile, cfg, &forked_assumps)
}

/// Same as [`estimate_theorem_with_issues`], applying the forking root exponent (`alpha = 0.5`)
/// only to assumptions present in `forked_assumps` (`AUD-PRV-03`).
pub fn estimate_theorem_with_issues_forked(
    target_name: &str,
    bound: &BoundExpr,
    profile: &RefineProfile,
    cfg: &ProverConfig,
    forked_assumps: &BTreeSet<String>,
) -> (ComplexityEstimate, Vec<EstimatorIssue>) {
    let mut regime = bound.classify_regime();
    let metric = profile.metric.unwrap_or(cfg.metric);
    // DS:EXT-GW5-141: Source `refine target:` may tighten an explicit CLI `--target-bits`,
    // never weaken it.
    let target_bits = if cfg.target_bits_explicit {
        profile
            .target_bits
            .map_or(cfg.target_bits, |src_t| src_t.max(cfg.target_bits))
    } else {
        profile.target_bits.unwrap_or(cfg.target_bits)
    };
    let is_quantum = profile.quantum_target || cfg.quantum;
    let delta_defined = profile.delta.is_some();
    let q_defined = profile.q.is_some();
    let q_h_defined = profile.q_h.is_some();
    let delta = profile.delta.unwrap_or(1.0);
    let q_param = profile.q.unwrap_or(1.0);
    let q_h = profile.q_h.unwrap_or(1.0);
    // AUD-EST-6: never silently fall back to `target_bits` for `lambda`.
    let lambda_opt = profile.lambda;
    let lambda_for_catalog = lambda_opt.unwrap_or(128.0);

    let mut components = Vec::new();
    let mut suggestions = Vec::new();
    let mut overall_conditional: Vec<String> = Vec::new();
    let mut issues: Vec<EstimatorIssue> = Vec::new();

    for (k, msg) in &profile.invalid_profile_params {
        push_issue(
            &mut issues,
            "E_REFINE_PARAM_MISMATCH",
            format!("invalid profile parameter '{k}': {msg}"),
            format!("Fix or remove '{k}' in `refine ... profile:`."),
        );
    }
    for (k, msg) in &profile.invalid_params {
        push_issue(
            &mut issues,
            "E_REFINE_PARAM_MISMATCH",
            format!("invalid parameter '{k}': {msg}"),
            format!("Fix or remove '{k}' in `refine ... params:`."),
        );
    }

    // Missing `bound:` is Unknown/unestablished, never `0` -> `∞ (IT)`.
    if profile.bound_missing {
        let label = "missing bound: no `bound:` declared".to_string();
        overall_conditional.push(label);
        return (
            ComplexityEstimate {
                target_name: target_name.to_string(),
                regime: SecurityRegime::StatisticalIT,
                metric,
                target_bits,
                quantum_mode: is_quantum,
                meets_target: false,
                overall_provable_bits: 0.0,
                tightness_gap_bits: 0.0,
                bottleneck: "Unknown (missing bound)".to_string(),
                components,
                param_fix_suggestions: suggestions,
                conditional_on: overall_conditional,
            },
            issues,
        );
    }

    // DEEP-LAT-05: Negative bound terms fail closed as Burnt.
    let has_negative_bound = bound.has_negative_term();
    if has_negative_bound {
        push_issue_with_verdict(
            &mut issues,
            "E_REFINE_PARAM_MISMATCH",
            OvenVerdict::Burnt,
            format!(
                "bound '{}' contains a negative term (invalid advantage bound)",
                bound.format_canonical()
            ),
            "Advantage bounds must be strictly non-negative sums of non-negative terms."
                .to_string(),
        );
    }

    // Information-theoretic fast path (only when no negative/invalid terms).
    if regime == SecurityRegime::PerfectIT && !has_negative_bound {
        let meets = issues.is_empty();
        return (
            ComplexityEstimate {
                target_name: target_name.to_string(),
                regime,
                metric,
                target_bits,
                quantum_mode: is_quantum,
                meets_target: meets,
                overall_provable_bits: if meets { f64::INFINITY } else { 0.0 },
                tightness_gap_bits: 0.0,
                bottleneck: if meets {
                    "None (Information-Theoretic Perfect)".to_string()
                } else {
                    "InvalidProfileParams".to_string()
                },
                components,
                param_fix_suggestions: suggestions,
                conditional_on: overall_conditional,
            },
            issues,
        );
    }

    let mut active_terms: Vec<f64> = Vec::new();
    let mut worst_provable = f64::INFINITY;
    let mut worst_direct = f64::INFINITY;
    let mut bottleneck = String::new();
    let mut worst_gap = 0.0;
    // H1 / RT-W14-28: Build ONE canonical normalized map for `profile:` statistical/query keys,
    // keeping algebraic `params:` isolated so `params: Q_H = 1` or `params: q = 3329` can never
    // shadow `profile:` keys via case-ordering. Backwards-compat: direct `RefineProfile.explicit_params`
    // entries (excluding `q`) remain visible when not overridden by `explicit_profile_params`.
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
        && !profile
            .invalid_profile_params
            .iter()
            .any(|(k, _)| normalize_ident_key(k) == "delta")
    {
        push_issue(
            &mut issues,
            "E_REFINE_PARAM_MISMATCH",
            format!(
                "invalid profile parameter 'delta = {d}': symbolic hybrid/query multipliers must be finite and >= 1"
            ),
            "Set `delta` in `refine ... profile:` to a finite value >= 1.".to_string(),
        );
    }

    // FAM-27 (DS:EXT-GW5-47): Bound algebra assumes all symbolic hybrid/query multipliers
    // referenced in the theorem's bound satisfy `>= 1`.
    for coeff in bound.adv_terms.values() {
        for mono in coeff.terms.keys() {
            for var in mono.keys() {
                if let Some(raw_val) = lookup_sub_unit_profile_multiplier(var, profile, &stat_profile_params)
                    && !profile
                        .invalid_profile_params
                        .iter()
                        .any(|(k, _)| normalize_ident_key(k) == normalize_ident_key(var))
                {
                    push_issue(
                        &mut issues,
                        "E_REFINE_PARAM_MISMATCH",
                        format!(
                            "invalid profile parameter '{var} = {raw_val}': symbolic hybrid/query multipliers must be finite and >= 1"
                        ),
                        format!("Set `{var}` in `refine ... profile:` to a finite value >= 1."),
                    );
                }
            }
        }
    }

    // 1. Evaluate every computational assumption term (incl. disjunction combiners `A | B`).
    for (adv_key, coeff) in &bound.adv_terms {
        let name = &adv_key.name;

        // Evaluate multiplicative tightness factor L(delta, q, q_H, lambda, custom profile params)
        // once per term so missing coeff symbols are reported once.
        let (mult_factor, missing_vars) = eval_sym_coeff(
            coeff,
            delta,
            delta_defined,
            q_param,
            q_defined,
            q_h,
            q_h_defined,
            lambda_opt,
            &stat_profile_params,
        );
        for var in &missing_vars {
            push_issue(
                &mut issues,
                "E_NAME_UNDEFINED",
                format!(
                    "bound coefficient for Adv({name}) references undefined symbol '{var}' (not defined in profile or params)"
                ),
                format!("Define `{var}` in `refine ... profile:` / `params:` or remove it from the bound."),
            );
        }
        let mult_loss_bits = if missing_vars.is_empty() {
            mult_factor.max(1.0).log2()
        } else {
            0.0
        };
        let coeff_has_missing_vars = !missing_vars.is_empty();
        let root_exp = adv_key.root_exponent();
        let combined = evaluate_disjunction_or_single(
            name,
            profile,
            lambda_for_catalog,
            metric,
            mult_loss_bits,
            coeff_has_missing_vars,
            adv_key.exp_den,
            root_exp,
            forked_assumps,
            is_quantum,
            &mut issues,
        );
        let (
            est_label,
            est_status,
            key_cap_derived,
            family_id,
            direct_c,
            direct_q,
            provable_c,
            provable_q,
            active_provable,
            active_direct,
            comp_hard,
            comp_cond,
        ) = (
            combined.est_label,
            combined.est_status,
            combined.key_cap_derived,
            combined.family_id,
            combined.direct_c,
            combined.direct_q,
            combined.provable_c,
            combined.provable_q,
            combined.active_provable,
            combined.active_direct,
            combined.comp_hard,
            combined.comp_cond,
        );

        for c in &comp_cond {
            if !overall_conditional.iter().any(|x| x == c) {
                overall_conditional.push(c.clone());
            }
        }

        let eff_loss_c = (direct_c - provable_c).max(0.0);

        active_terms.push(active_provable);
        let meets_target = active_provable > 0.0
            && active_provable + 1e-9 >= target_bits
            && !comp_hard
            && missing_vars.is_empty();
        if active_provable < worst_provable {
            worst_provable = active_provable;
            worst_direct = active_direct;
            worst_gap = (active_direct - active_provable).max(0.0);
            bottleneck = name.clone();
        }

        components.push(AssumptionBitSecurity {
            assumption: name.clone(),
            estimator: est_label,
            status: est_status,
            key_cap_derived,
            family_id,
            direct_classical_bits: floor1(direct_c),
            tightness_loss_bits: round1(eff_loss_c),
            provable_classical_bits: floor1(provable_c),
            direct_quantum_bits: direct_q.map(floor1),
            provable_quantum_bits: provable_q.map(floor1),
            meets_target,
            conditional_on: comp_cond,
        });
    }

    evaluate_constant_and_stat_terms(
        bound,
        target_bits,
        is_quantum,
        delta,
        delta_defined,
        q_param,
        q_defined,
        q_h,
        q_h_defined,
        lambda_opt,
        &stat_profile_params,
        &mut active_terms,
        &mut worst_provable,
        &mut worst_direct,
        &mut worst_gap,
        &mut bottleneck,
        &mut components,
        &mut overall_conditional,
        &mut issues,
    );


    // 4. Compute union-bound total across advantage terms first, then apply
    //    FAM-26 (Opus:RT-7-1, DS:EXT-GW5-107) concrete MAC tag-size cap strictly
    //    as an upper-bound ceiling so we never double-count `q_V / 2^tag_bits`.
    let mut total_provable = if has_negative_bound {
        0.0
    } else {
        union_bound_bits(&active_terms)
    };
    apply_mac_tag_cap(
        profile,
        &stat_profile_params,
        is_quantum,
        target_bits,
        &mut regime,
        &mut total_provable,
        &mut worst_direct,
        &mut worst_gap,
        &mut bottleneck,
        &mut components,
    );
    if !total_provable.is_finite() {
        total_provable = 0.0;
        worst_direct = 0.0;
        bottleneck = "Unconstrained (unknown bound)".to_string();
        let label = "unconstrained bound (0 bits proven)".to_string();
        if !overall_conditional.iter().any(|x| x == &label) {
            overall_conditional.push(label);
        }
    }

    let has_hard_issue = !issues.is_empty()
        || components.iter().any(|c| c.status.is_hard_issue());
    let meets_target = regime == SecurityRegime::PerfectIT
        || (total_provable > 0.0 && total_provable + 1e-9 >= target_bits && !has_hard_issue);

    // 4. Generate concrete actionable parameter fix suggestions when below target.
    if total_provable + 1e-9 < target_bits {
        suggestions.extend(build_suggestions(
            &bottleneck,
            worst_direct,
            total_provable,
            worst_gap,
            target_bits,
            is_quantum,
            profile,
        ));
    }

    (
        ComplexityEstimate {
            target_name: target_name.to_string(),
            regime,
            metric,
            target_bits,
            quantum_mode: is_quantum,
            meets_target,
            overall_provable_bits: floor1(total_provable),
            tightness_gap_bits: round1(worst_gap),
            bottleneck,
            components,
            param_fix_suggestions: suggestions,
            conditional_on: overall_conditional,
        },
        issues,
    )
}


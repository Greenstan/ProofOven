use proofoven_ir::assumptions::{lookup_assumption_meta, AssumptionClass};
use proofoven_ir::primitives::all_primitives;

use crate::types::SecurityMetric;
use crate::verdict_status::EstimateStatus;

use super::lookup::{normalize_ident_key, parse_assumption_parts};
use super::native_dispatch::native_assumption_estimate;
use super::override_eval::eval_estimator_override;
use super::override_family::{
    check_estimator_family_mismatch, classify_estimator_directive_family,
    lookup_estimator_override, EstimatorDirectiveFamily,
};
use super::resolve_helpers::{
    is_zp_star_assumption, lookup_algebra_param_for_assumption, primitive_is_symmetric_kind,
};
use super::types::{
    push_issue, AssumptionEstimate, EstimatorIssue, RefineProfile, ResolvedAssumptionArg,
};

pub(super) fn classify_and_estimate_assumption(
    name: &str,
    profile: &RefineProfile,
    lambda: f64,
    metric: SecurityMetric,
    desc: Option<&ResolvedAssumptionArg>,
    issues: &mut Vec<EstimatorIssue>,
) -> AssumptionEstimate {
    let (base, args) = parse_assumption_parts(name);
    let meta = desc
        .and_then(|d| d.meta)
        .or_else(|| lookup_assumption_meta(&base));

    // Unknown or unresolved assumption arguments fail closed before overrides.
    if let Some(d) = desc
        && !d.resolved
        && meta.is_none()
    {
        return AssumptionEstimate {
            classical_bits: 0.0,
            quantum_bits: Some(0.0),
            label: "UnknownAssumption(unmodeled)".to_string(),
            status: EstimateStatus::UnknownAssumption,
            key_cap_derived: false,
            conditional_on: Vec::new(),
            keyspace_cappable: false,
            unverified: true,
            missing_generic_params: false,
        };
    }
    if let Some(d) = desc
        && !d.resolved
        && lookup_algebra_param_for_assumption(&args, &profile.algebra_order_bits_by_name)
            .is_none()
        && lookup_algebra_param_for_assumption(&args, &profile.algebra_secparam_by_name).is_none()
    {
        return AssumptionEstimate {
            classical_bits: 0.0,
            quantum_bits: Some(0.0),
            label: "UnknownAssumptionArg(unresolved)".to_string(),
            status: EstimateStatus::UnknownAssumption,
            key_cap_derived: false,
            conditional_on: Vec::new(),
            keyspace_cappable: false,
            unverified: true,
            missing_generic_params: false,
        };
    }

    let shor_broken = meta.is_some_and(|m| m.shor_broken);
    let keyspace_for_family = meta.is_some_and(|m| m.keyspace_cappable)
        || desc.is_some_and(|d| d.user_defined)
        || desc.is_some_and(|d| {
            d.primitive_id.is_some_and(|pid| {
                all_primitives()
                    .iter()
                    .find(|p| p.name == pid)
                    .is_some_and(primitive_is_symmetric_kind)
            })
        });
    let is_known_family = meta.is_some()
        || desc.is_some_and(|d| d.user_declared_assumption)
        || profile
            .declared_assumptions
            .iter()
            .any(|a| normalize_ident_key(a) == normalize_ident_key(&base));

    if is_known_family {
        if let Some(spec) = lookup_estimator_override(name, &profile.estimators) {
            let (_, parsed_args) = parse_assumption_parts(name);
            let is_zp_star = is_zp_star_assumption(&parsed_args, desc, profile);
            if check_estimator_family_mismatch(name, spec).is_some() {
                let mut label = "InvalidEstimatorOverride(family-mismatch)".to_string();
                if shor_broken {
                    label.push_str(" [Shor-broken]");
                }
                return AssumptionEstimate::new(
                    0.0,
                    Some(0.0),
                    label,
                    EstimateStatus::InvalidOverride,
                    Vec::new(),
                    false,
                    true,
                );
            }
            if is_zp_star
                && meta.is_some_and(|m| m.class == AssumptionClass::GroupDlog)
                && matches!(
                    classify_estimator_directive_family(spec),
                    EstimatorDirectiveFamily::GroupDlog
                )
            {
                push_issue(
                    issues,
                    "E_REFINE_PARAM_MISMATCH",
                    format!(
                        "assumption '{name}' over multiplicative group Z_p^* cannot use elliptic-curve/generic-group estimator '{spec}' (requires finite-field modulus p)"
                    ),
                    "Specify a prime modulus bit-length (e.g. `Z_p_star(p = 3072)`) instead of an elliptic-curve estimator override.".to_string(),
                );
                return AssumptionEstimate::new(
                    0.0,
                    Some(0.0),
                    "InvalidEstimatorOverride(zp-star-mismatch)".to_string(),
                    EstimateStatus::InvalidOverride,
                    vec![format!("Z_p^* assumption `{name}` cannot use `{spec}`")],
                    false,
                    true,
                );
            }
            if let Some((c, q_bits, mut label)) =
                eval_estimator_override(spec, name, profile, lambda, metric)
            {
                let mut baseline_issues = Vec::new();
                let baseline = native_assumption_estimate(
                    name,
                    meta,
                    desc,
                    profile,
                    lambda,
                    metric,
                    &mut baseline_issues,
                );
                // DEEP-LAT-03 / RT-W14-33: Never use string-prefix heuristics to suppress
                // `E_REFINE_PARAM_MISMATCH` on missing/invalid baseline parameters (such as
                // `CDH(Z_p^*)` without `p`). Only an unparameterized catalogued non-broken
                // non-Z_p^* assumption flagged via the typed `missing_generic_params` bit may
                // accept a matching-family override as its concrete parameter specification.
                let is_untrusted_baseline = meta.is_none()
                    || desc.is_some_and(|d| d.user_defined)
                    || meta.is_some_and(|m| m.broken)
                    || is_zp_star;
                let allow_param_supplying_override =
                    baseline.missing_generic_params && !is_untrusted_baseline;
                if !baseline_issues.is_empty() && !allow_param_supplying_override {
                    issues.extend(baseline_issues);
                    return baseline;
                }
                if !allow_param_supplying_override {
                    let mut raised = false;
                    if c > baseline.classical_bits + 1e-6 {
                        raised = true;
                    }
                    if let (Some(oq), Some(bq)) = (q_bits, baseline.quantum_bits) {
                        if oq > bq + 1e-6 {
                            raised = true;
                        }
                    }
                    if raised {
                        push_issue(
                            issues,
                            "E_REFINE_PARAM_MISMATCH",
                            format!(
                                "estimator override '{spec}' for '{name}' may only lower the native estimate ({} b classical / {} b quantum), not raise it",
                                baseline.classical_bits, baseline.quantum_bits.unwrap_or(0.0)
                            ),
                            "Use an override that claims a stronger (lower) attack cost, or remove the override.".to_string(),
                        );
                        return baseline;
                    }
                    if is_untrusted_baseline || baseline.unverified {
                        return AssumptionEstimate::new(
                            c,
                            q_bits,
                            label,
                            baseline.status,
                            baseline.conditional_on,
                            keyspace_for_family && !shor_broken,
                            baseline.unverified,
                        );
                    }
                }
                if shor_broken {
                    if q_bits.unwrap_or(0.0) > 0.0 && !label.ends_with("[Shor-broken]") {
                        label.push_str(" [Shor-broken]");
                    }
                    return AssumptionEstimate::new(
                        c,
                        Some(0.0),
                        label,
                        EstimateStatus::Ok,
                        Vec::new(),
                        keyspace_for_family && !shor_broken,
                        false,
                    );
                }
                return AssumptionEstimate::new(
                    c,
                    q_bits,
                    label,
                    EstimateStatus::Ok,
                    Vec::new(),
                    keyspace_for_family,
                    false,
                );
            }
            push_issue(
                issues,
                "E_REFINE_PARAM_MISMATCH",
                format!("invalid estimator override '{spec}' for assumption '{name}'"),
                "Use a recognized estimator family and directive (e.g. `GNFS(3072)`, `PollardRho(P-256)`, `CoreSVP(n=256,k=3,q=3329,eta=2)`, `Grover(128)`).".to_string(),
            );
            return AssumptionEstimate::new(
                0.0,
                Some(0.0),
                "InvalidEstimatorOverride(syntax)".to_string(),
                EstimateStatus::InvalidOverride,
                Vec::new(),
                false,
                true,
            );
        }
    }

    native_assumption_estimate(name, meta, desc, profile, lambda, metric, issues)
}


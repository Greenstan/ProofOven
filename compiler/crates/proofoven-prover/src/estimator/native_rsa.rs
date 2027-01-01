use std::collections::BTreeMap;

use proofoven_ir::OvenVerdict;

use crate::verdict_status::EstimateStatus;

use super::primitives::estimate_gnfs;
use super::resolve_helpers::eval_num_with_env;
use super::types::{
    key_norm, push_issue, push_issue_with_verdict, AssumptionEstimate, EstimatorIssue,
    RefineProfile, ResolvedAssumptionArg,
};

#[allow(clippy::too_many_arguments)]
pub(super) fn estimate_factoring_rsa_assumption(
    name: &str,
    base_key: &str,
    args: &[String],
    desc: Option<&ResolvedAssumptionArg>,
    profile: &RefineProfile,
    lambda: f64,
    conditional: Vec<String>,
    issues: &mut Vec<EstimatorIssue>,
) -> AssumptionEstimate {
    // DS:EXT-GW5-106: Validate explicit RSA public exponent `e` (named or 2nd positional).
    let mut rsa_named: BTreeMap<String, String> = BTreeMap::new();
    if let Some(d) = desc {
        for (k, v) in &d.named_params {
            rsa_named.insert(key_norm(k), v.clone());
        }
    }
    for a in args {
        if let Some((k, v)) = a.split_once('=') {
            rsa_named
                .entry(key_norm(k.trim()))
                .or_insert_with(|| v.trim().to_string());
        }
    }
    let pos_args: Vec<&str> = args
        .iter()
        .filter(|a| !a.contains('='))
        .map(String::as_str)
        .collect();
    let e_raw = rsa_named
        .get("e")
        .or_else(|| rsa_named.get("exp"))
        .or_else(|| rsa_named.get("exponent"))
        .or_else(|| rsa_named.get("pubexp"))
        .map(String::as_str)
        .or_else(|| {
            matches!(
                base_key,
                "rsa" | "strongrsa" | "textbookrsa" | "rsaoaep" | "rsapss"
            )
            .then(|| pos_args.get(1).copied())
            .flatten()
        });
    if let Some(e_str) = e_raw {
        let bad_e = match eval_num_with_env(e_str, &profile.numeric_env) {
            Some(ev) => {
                !ev.is_finite()
                    || ev <= 1.0 + 1e-9
                    || (ev - ev.round()).abs() > 1e-9
                    || (ev.round() as i128) % 2 == 0
            }
            None => true,
        };
        if bad_e {
            push_issue_with_verdict(
                issues,
                "E_REFINE_PARAM_MISMATCH",
                OvenVerdict::Burnt,
                format!(
                    "invalid RSA public exponent e = '{e_str}' for assumption '{name}': requires an odd integer e >= 3"
                ),
                "Use a valid odd RSA public exponent such as `e = 65537` (or `e = 3`).".to_string(),
            );
            return AssumptionEstimate {
                classical_bits: 0.0,
                quantum_bits: Some(0.0),
                label: format!("Broken(RSA-invalid-e={e_str})"),
                status: EstimateStatus::broken(format!("RSA-invalid-e={e_str}")),
                key_cap_derived: false,
                conditional_on: vec![format!("invalid RSA exponent e = {e_str}")],
                keyspace_cappable: false,
                unverified: true,
                missing_generic_params: false,
            };
        }
    }
    let bits = desc
        .and_then(|d| d.modulus_bits)
        .or_else(|| {
            rsa_named
                .get("bits")
                .or_else(|| rsa_named.get("n"))
                .or_else(|| rsa_named.get("modulus"))
                .or_else(|| rsa_named.get("rsabits"))
                .and_then(|v| eval_num_with_env(v, &profile.numeric_env))
                .filter(|v| *v >= 16.0)
        })
        .or(profile.rsa_bits)
        .or_else(|| {
            pos_args
                .first()
                .and_then(|v| eval_num_with_env(v, &profile.numeric_env))
                .filter(|v| *v >= 16.0)
        });
    if let Some(bits) = bits {
        let (c, q) = estimate_gnfs(bits);
        return AssumptionEstimate {
            classical_bits: c,
            quantum_bits: Some(q),
            label: format!("GNFS({bits:.0})"),
            status: EstimateStatus::Ok,
            key_cap_derived: false,
            conditional_on: conditional,
            keyspace_cappable: false,
            unverified: false,
            missing_generic_params: false,
        };
    }
    if desc.is_some_and(|d| {
        d.is_group_or_curve || d.is_generic_symbol || d.arg_name.is_some()
    }) {
        let assumed_bits = if lambda >= 128.0 { 3072.0 } else { 2048.0 };
        let (c, q) = estimate_gnfs(assumed_bits);
        return AssumptionEstimate {
            classical_bits: c,
            quantum_bits: Some(q),
            label: format!("GNFS(assumed N={assumed_bits:.0})"),
            status: EstimateStatus::Ok,
            key_cap_derived: false,
            conditional_on: vec![format!(
                "{name} uses an unspecified/assumed {assumed_bits:.0}-bit modulus (provide `params: modulus = RSA-{assumed_bits:.0}` for a concrete size)"
            )],
            keyspace_cappable: false,
            unverified: false,
            missing_generic_params: false,
        };
    }
    push_issue(
        issues,
        "E_REFINE_PARAM_MISMATCH",
        format!(
            "estimator for assumption '{name}' is missing required modulus bits (provide `RSA(bits)`, `params: modulus = RSA-3072`, or an `estimators:` override)"
        ),
        format!("Add `params: modulus = RSA-3072` (or the intended size) in `refine` for '{name}'."),
    );
    return AssumptionEstimate::missing_generic(conditional);
}

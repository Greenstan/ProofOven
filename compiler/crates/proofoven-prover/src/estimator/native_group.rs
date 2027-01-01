use proofoven_ir::assumptions::AssumptionMeta;
use proofoven_ir::OvenVerdict;

use crate::verdict_status::EstimateStatus;

use super::detect::{extract_zp_star_bits_from_text, parse_bit_width_str};
use super::lookup::{lookup_curve_exact, CurveInfo};
use super::primitives::{estimate_gnfs, estimate_pollard_rho};
use super::resolve_helpers::{
    eval_num_with_env, is_zp_star_assumption, lookup_algebra_param_for_assumption,
    parse_numeric_args_with_env,
};
use super::types::{
    push_issue, push_issue_with_verdict, AssumptionEstimate, EstimatorIssue, RefineProfile,
    ResolvedAssumptionArg,
};

#[allow(clippy::too_many_arguments)]
pub(super) fn estimate_group_dlog_assumption(
    name: &str,
    meta: AssumptionMeta,
    args: &[String],
    desc: Option<&ResolvedAssumptionArg>,
    profile: &RefineProfile,
    lambda: f64,
    conditional: Vec<String>,
    issues: &mut Vec<EstimatorIssue>,
) -> AssumptionEstimate {
    let is_zp_star = is_zp_star_assumption(&args, desc, profile);
    if is_zp_star {
        if meta.decision {
            push_issue_with_verdict(
                issues,
                "E_REFINE_PARAM_MISMATCH",
                OvenVerdict::Burnt,
                format!(
                    "decisional assumption '{name}' is broken in multiplicative group Z_p^* (Legendre symbol distinguisher achieves advantage >= 1/4)"
                ),
                "Use a prime-order subgroup (e.g. `PrimeOrderGroup` or an elliptic curve like `Curve.P256`) instead of full `Z_p^*`.".to_string(),
            );
            return AssumptionEstimate {
                classical_bits: 0.0,
                quantum_bits: Some(0.0),
                label: "Broken(DDH-in-Zp*)".to_string(),
                status: EstimateStatus::broken("DDH-in-Zp*"),
                key_cap_derived: false,
                conditional_on: vec!["DDH is broken in full Z_p^*".to_string()],
                keyspace_cappable: false,
                unverified: true,
                missing_generic_params: false,
            };
        }
        let p_bits = desc
            .and_then(|d| d.zp_star_bits)
            .or(profile.algebra_zp_star_bits)
            .or_else(|| {
                desc.and_then(|d| {
                    d.named_params
                        .get("p")
                        .or_else(|| d.named_params.get("pbits"))
                        .or_else(|| d.named_params.get("bits"))
                        .and_then(|v| {
                            parse_bit_width_str(v)
                                .or_else(|| eval_num_with_env(v, &profile.numeric_env))
                        })
                })
            })
            .or_else(|| {
                parse_numeric_args_with_env(&args, &profile.numeric_env)
                    .into_iter()
                    .find(|b| *b >= 16.0)
            })
            .or_else(|| {
                args.iter()
                    .find_map(|a| extract_zp_star_bits_from_text(a))
            })
            .or_else(|| {
                profile
                    .group_param
                    .as_deref()
                    .and_then(extract_zp_star_bits_from_text)
            });
        if let Some(p_bits) = p_bits {
            let (c, q) = estimate_gnfs(p_bits);
            return AssumptionEstimate {
                classical_bits: c,
                quantum_bits: Some(q),
                label: format!("GNFS-Zp*({p_bits:.0}-bit)"),
                status: EstimateStatus::Ok,
                key_cap_derived: false,
                conditional_on: conditional,
                keyspace_cappable: false,
                unverified: false,
                missing_generic_params: false,
            };
        }
        push_issue(
            issues,
            "E_REFINE_PARAM_MISMATCH",
            format!(
                "estimator for assumption '{name}' over Z_p^* is missing required prime modulus bit-length p"
            ),
            "Specify modulus bit length (e.g. `Z_p_star(p = 3072)`).".to_string(),
        );
        return AssumptionEstimate::new(
            0.0,
            Some(0.0),
            "Unestablished(missing-zp-modulus)".to_string(),
            EstimateStatus::unestablished("missing-zp-modulus"),
            conditional,
            false,
            true,
        );
    }

    let is_sym_pairing = desc.is_some_and(|d| d.is_symmetric_pairing)
        || profile.algebra_is_symmetric_pairing
        || profile
            .group_param
            .as_deref()
            .is_some_and(proofoven_ir::assumptions::is_symmetric_pairing_name)
        || args
            .iter()
            .any(|a| proofoven_ir::assumptions::is_symmetric_pairing_name(a));
    if is_sym_pairing && meta.decision {
        push_issue_with_verdict(
            issues,
            "E_REFINE_PARAM_MISMATCH",
            OvenVerdict::Burnt,
            format!(
                "decisional assumption '{name}' is broken in a symmetric (Type-1) bilinear pairing"
            ),
            "Use an asymmetric (Type-3) pairing group such as `BLS12-381`.".to_string(),
        );
        return AssumptionEstimate {
            classical_bits: 0.0,
            quantum_bits: Some(0.0),
            label: "Broken(DDH-in-SymmetricPairing)".to_string(),
            status: EstimateStatus::broken("DDH-in-SymmetricPairing"),
            key_cap_derived: false,
            conditional_on: vec!["DDH is broken in symmetric pairing groups".to_string()],
            keyspace_cappable: false,
            unverified: true,
            missing_generic_params: false,
        };
    }

    // Kimi:RT-7-17: Resolve ALL curves in `desc.known_curves` (pairing check across
    // every curve; minimum bit-security with canonical tie-break for multi-group calls).
    let mut resolved_curves: Vec<CurveInfo> = Vec::new();
    if let Some(d) = desc {
        for cname in &d.known_curves {
            if let Some(ci) = lookup_curve_exact(cname)
                && !resolved_curves.iter().any(|x| x.canonical == ci.canonical)
            {
                resolved_curves.push(ci);
            }
        }
        if resolved_curves.is_empty()
            && let Some(cname) = d.known_curve.as_deref()
            && let Some(ci) = lookup_curve_exact(cname)
        {
            resolved_curves.push(ci);
        }
    }
    let group_arg_matches_default_g = desc
        .and_then(|d| d.arg_name.as_deref())
        .is_none_or(|a| {
            let trimmed = a.trim();
            trimmed.is_empty()
                || trimmed.eq_ignore_ascii_case("g")
                || !meta.requires_pairing
        });
    if resolved_curves.is_empty()
        && group_arg_matches_default_g
        && let Some(raw) = profile.group_param.as_deref()
        && let Some(ci) = lookup_curve_exact(raw)
    {
        resolved_curves.push(ci);
    }

    if group_arg_matches_default_g
        && let Some(raw) = profile.group_param.as_deref()
        && !is_zp_star
        && lookup_curve_exact(raw).is_none()
        && !proofoven_ir::assumptions::is_symmetric_pairing_name(raw)
    {
        push_issue(
            issues,
            "E_REFINE_PARAM_MISMATCH",
            format!(
                "unrecognized group/curve '{raw}' for assumption '{name}' (refusing to fall back to generic 256-bit Pollard-rho)"
            ),
            "Use a recognized curve (`Curve.P256`, `Curve.P384`, `Curve25519`, `Ristretto255`, `BLS12-381`, etc.).".to_string(),
        );
        return AssumptionEstimate {
            classical_bits: 0.0,
            quantum_bits: Some(0.0),
            label: "UnrecognizedGroup".to_string(),
            status: EstimateStatus::UnrecognizedGroup,
            key_cap_derived: false,
            conditional_on: vec![format!("unrecognized group `{raw}`")],
            keyspace_cappable: false,
            unverified: true,
            missing_generic_params: false,
        };
    }

    if meta.requires_pairing
        && let Some(non_pairing) = resolved_curves.iter().find(|ci| !ci.pairing_friendly)
    {
        push_issue_with_verdict(
            issues,
            "E_REFINE_PARAM_MISMATCH",
            OvenVerdict::Burnt,
            format!(
                "pairing assumption '{name}' cannot be instantiated on non-pairing-friendly curve '{}'",
                non_pairing.canonical
            ),
            "Use a pairing-friendly curve (`BLS12-381` or `BN254`).".to_string(),
        );
        return AssumptionEstimate {
            classical_bits: 0.0,
            quantum_bits: Some(0.0),
            label: "Inapplicable(non-pairing-curve)".to_string(),
            status: EstimateStatus::inapplicable("non-pairing-curve"),
            key_cap_derived: false,
            conditional_on: vec![format!("{} is not pairing-friendly", non_pairing.canonical)],
            keyspace_cappable: false,
            unverified: true,
            missing_generic_params: false,
        };
    }

    if !resolved_curves.is_empty() {
        let mut best: Option<(f64, f64, &'static str, &'static str)> = None;
        for ci in &resolved_curves {
            let (c, q, label) = estimate_pollard_rho(ci.canonical);
            let replace = match best {
                None => true,
                Some((bc, bq, _, bname)) => {
                    c < bc - 1e-12
                        || ((c - bc).abs() <= 1e-12 && q < bq - 1e-12)
                        || ((c - bc).abs() <= 1e-12
                            && (q - bq).abs() <= 1e-12
                            && ci.canonical < bname)
                }
            };
            if replace {
                best = Some((c, q, label, ci.canonical));
            }
        }
        let Some((c, q, label, _)) = best else {
            return AssumptionEstimate {
                classical_bits: 0.0,
                quantum_bits: Some(0.0),
                label: "Unresolved(no-curve-estimate)".to_string(),
                status: EstimateStatus::inapplicable("no-curve-estimate"),
                key_cap_derived: false,
                conditional_on: conditional,
                keyspace_cappable: false,
                unverified: true,
                missing_generic_params: false,
            };
        };
        return AssumptionEstimate {
            classical_bits: c,
            quantum_bits: Some(q),
            label: label.to_string(),
            status: EstimateStatus::Ok,
            key_cap_derived: false,
            conditional_on: conditional,
            keyspace_cappable: false,
            unverified: false,
            missing_generic_params: false,
        };
    }

    // Explicit numeric argument (including scoped `const`, e.g. `const DSIZE = 64`
    // in `DLOG(DSIZE)`, and tiny sizes `DDH(8)`/`DLOG(8)`) ALWAYS takes precedence
    // over ambient algebra `order_bits`/`secparam` (`DS:EXT-GW5-46/59/88`, `Kimi:RT-7-10/11`).
    let nums = parse_numeric_args_with_env(&args, &profile.numeric_env);
    if let Some(bits) = nums.first().copied() {
        if !bits.is_finite() || bits <= 0.0 {
            push_issue_with_verdict(
                issues,
                "E_REFINE_PARAM_MISMATCH",
                OvenVerdict::Burnt,
                format!(
                    "invalid group order bit-length {bits} for assumption '{name}': must be finite and > 0"
                ),
                "Provide a positive group order bit-length (e.g. `Curve.P256` for 256 bits).".to_string(),
            );
            return AssumptionEstimate {
                classical_bits: 0.0,
                quantum_bits: Some(0.0),
                label: "Broken(invalid-group-bits)".to_string(),
                status: EstimateStatus::broken("invalid-group-bits"),
                key_cap_derived: false,
                conditional_on: vec![format!("invalid group size `{bits}`")],
                keyspace_cappable: false,
                unverified: true,
                missing_generic_params: false,
            };
        }
        if bits < 16.0 {
            let c = 0.5 * bits.max(1.0).log2();
            return AssumptionEstimate {
                classical_bits: c,
                quantum_bits: Some(0.0),
                label: format!("PollardRho/GGM({bits:.0}-bit)"),
                status: EstimateStatus::Ok,
                key_cap_derived: false,
                conditional_on: conditional,
                keyspace_cappable: false,
                unverified: false,
                missing_generic_params: false,
            };
        }
        // AUD-EST-02: bare numeric > 521 bits is ambiguous with a Z_p^* GNFS modulus.
        if bits > 521.0 {
            push_issue(
                issues,
                "E_REFINE_PARAM_MISMATCH",
                format!(
                    "bare numeric argument {bits:.0} on '{name}' is ambiguous between subgroup order bits and a Z_p^* GNFS modulus (> 521 bits)"
                ),
                "Specify an explicit curve (e.g. `Curve.P256`) or declare `PrimeOrderGroup(order_bits = ...)` / `Z_p_star(p = ...)`.".to_string(),
            );
            return AssumptionEstimate {
                classical_bits: 0.0,
                quantum_bits: Some(0.0),
                label: "Unestablished(ambiguous-group-bits)".to_string(),
                status: EstimateStatus::unestablished("ambiguous-group-bits"),
                key_cap_derived: false,
                conditional_on: conditional,
                keyspace_cappable: false,
                unverified: true,
                missing_generic_params: false,
            };
        }
        return AssumptionEstimate {
            classical_bits: 0.5 * bits,
            quantum_bits: Some(0.0),
            label: format!("PollardRho/GGM({bits:.0}-bit)"),
            status: EstimateStatus::Ok,
            key_cap_derived: false,
            conditional_on: conditional,
            keyspace_cappable: false,
            unverified: false,
            missing_generic_params: false,
        };
    }

    // Scoped lookup: consult ONLY algebras named in this assumption's arguments.
    if let Some(order_bits) =
        lookup_algebra_param_for_assumption(&args, &profile.algebra_order_bits_by_name)
    {
        return AssumptionEstimate {
            classical_bits: 0.5 * order_bits,
            quantum_bits: Some(0.0),
            label: format!("PollardRho/GGM({order_bits:.0}-bit)"),
            status: EstimateStatus::Ok,
            key_cap_derived: false,
            conditional_on: conditional,
            keyspace_cappable: false,
            unverified: false,
            missing_generic_params: false,
        };
    }
    if let Some(sec) =
        lookup_algebra_param_for_assumption(&args, &profile.algebra_secparam_by_name)
    {
        return AssumptionEstimate {
            classical_bits: 0.5 * (2.0 * sec),
            quantum_bits: Some(0.0),
            label: format!("PollardRho/GGM(secparam={sec:.0}-bit)"),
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
        return AssumptionEstimate {
            classical_bits: lambda,
            quantum_bits: Some(0.0),
            label: format!("PollardRho/GGM(assumed {lambda:.0}-bit)"),
            status: EstimateStatus::Ok,
            key_cap_derived: false,
            conditional_on: vec![format!("{name} uses an unspecified/assumed {lambda:.0}-bit group (provide `params: G = Curve.<name>` for a concrete curve)")],
            keyspace_cappable: false,
            unverified: false,
            missing_generic_params: false,
        };
    }
    push_issue(
        issues,
        "E_REFINE_PARAM_MISMATCH",
        format!(
            "estimator for assumption '{name}' is missing required group/curve parameters (provide an algebra G with order_bits/secparam, `params: G = Curve.P256`, or an `estimators:` override)"
        ),
        format!("Add `params: G = Curve.P256` (or the intended curve) in `refine` for '{name}'."),
    );
    return AssumptionEstimate::missing_generic(conditional);
}

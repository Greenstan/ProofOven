use proofoven_ir::assumptions::AssumptionMeta;
use proofoven_ir::primitives::{all_primitives, PrimitiveKind};
use proofoven_ir::OvenVerdict;

use crate::verdict_status::EstimateStatus;

use super::lookup::{lookup_stdlib_primitive, lookup_symmetric_catalog_id};
use super::primitives::{
    estimate_catalogued_symmetric, estimate_symmetric, symmetric_status_for_name,
    symmetric_status_for_primitive,
};
use super::resolve_helpers::{
    eval_num_with_env, parse_numeric_args_with_env, primitive_is_symmetric_kind, worst_weak_dep,
};
use super::types::{
    push_issue_with_verdict, AssumptionEstimate, EstimatorIssue, RefineProfile,
    ResolvedAssumptionArg,
};

#[allow(clippy::too_many_arguments)]
pub(super) fn estimate_symmetric_assumption(
    name: &str,
    base: &str,
    meta: AssumptionMeta,
    args: &[String],
    desc: Option<&ResolvedAssumptionArg>,
    profile: &RefineProfile,
    lambda: f64,
    conditional: Vec<String>,
    issues: &mut Vec<EstimatorIssue>,
) -> AssumptionEstimate {
    if desc.is_some_and(|d| d.user_defined) {
        let user_name = desc
            .and_then(|d| d.user_defined_name.clone())
            .or_else(|| desc.and_then(|d| d.arg_name.clone()))
            .unwrap_or_else(|| name.to_string());
        let conditional = vec![format!("{user_name} (user-defined primitive)")];
        if let Some(d) = desc
            && let Some(worst) = worst_weak_dep(&d.transitive_stdlib_deps)
        {
            let (c, q_bits, lbl) = estimate_catalogued_symmetric(worst, Some(meta));
            return AssumptionEstimate {
                classical_bits: c,
                quantum_bits: Some(q_bits),
                label: lbl.to_string(),
                status: symmetric_status_for_primitive(worst),
                key_cap_derived: false,
                conditional_on: conditional,
                keyspace_cappable: true,
                unverified: false,
                missing_generic_params: false,
            };
        }
        let (c, q_bits, lbl) = estimate_symmetric(&base, Some(lambda));
        return AssumptionEstimate {
            classical_bits: c,
            quantum_bits: Some(q_bits),
            label: lbl.to_string(),
            status: symmetric_status_for_name(&base),
            key_cap_derived: false,
            conditional_on: conditional,
            keyspace_cappable: true,
            unverified: true,
            missing_generic_params: false,
        };
    }
    if let Some(pid) = desc.and_then(|d| d.primitive_id) {
        if let Some(p) = all_primitives().iter().find(|p| p.name == pid) {
            // Kimi:RT-7-15: Keyed assumptions (`PRF`, `MAC`, `PuncturedPRF`) cannot be
            // instantiated directly with an unkeyed hash primitive (`SHA256`, `SHA512`, `BLAKE3`, ...).
            if matches!(meta.id, "prf" | "mac" | "puncturedprf")
                && p.kind == PrimitiveKind::Hash
            {
                push_issue_with_verdict(
                    issues,
                    "E_REFINE_PARAM_MISMATCH",
                    OvenVerdict::Underbaked,
                    format!(
                        "keyed assumption '{name}' ({}) cannot be instantiated with unkeyed hash primitive '{}'",
                        meta.id, p.name
                    ),
                    format!(
                        "Use a keyed construction such as `HMAC_{}` instead of raw unkeyed `{}`.",
                        p.name, p.name
                    ),
                );
                return AssumptionEstimate::new(
                    0.0,
                    Some(0.0),
                    format!("Inapplicable(unkeyed-hash-{})", p.name),
                    EstimateStatus::inapplicable(format!("unkeyed-hash-{}", p.name)),
                    vec![format!(
                        "{} is unkeyed and cannot instantiate {}",
                        p.name, meta.id
                    )],
                    false,
                    true,
                );
            }
            let (c, q_bits, lbl) = estimate_catalogued_symmetric(p, Some(meta));
            return AssumptionEstimate {
                classical_bits: c,
                quantum_bits: Some(q_bits),
                label: lbl.to_string(),
                status: symmetric_status_for_primitive(p),
                key_cap_derived: false,
                conditional_on: conditional,
                keyspace_cappable: primitive_is_symmetric_kind(p),
                unverified: false,
                missing_generic_params: false,
            };
        }
    }
    if let Some(cid) = lookup_symmetric_catalog_id(&base) {
        let (c, q_bits, lbl, sym_status) = if cid == "AES192" {
            (192.0, 96.0, "Grover/KeySearch(AES-192)", EstimateStatus::Ok)
        } else if let Some(p) = all_primitives().iter().find(|p| p.name == cid) {
            if matches!(meta.id, "prf" | "mac" | "puncturedprf")
                && p.kind == PrimitiveKind::Hash
            {
                push_issue_with_verdict(
                    issues,
                    "E_REFINE_PARAM_MISMATCH",
                    OvenVerdict::Underbaked,
                    format!(
                        "keyed assumption '{name}' ({}) cannot be instantiated with unkeyed hash primitive '{}'",
                        meta.id, p.name
                    ),
                    format!(
                        "Use a keyed construction such as `HMAC_{}` instead of raw unkeyed `{}`.",
                        p.name, p.name
                    ),
                );
                return AssumptionEstimate::new(
                    0.0,
                    Some(0.0),
                    format!("Inapplicable(unkeyed-hash-{})", p.name),
                    EstimateStatus::inapplicable(format!("unkeyed-hash-{}", p.name)),
                    vec![format!(
                        "{} is unkeyed and cannot instantiate {}",
                        p.name, meta.id
                    )],
                    false,
                    true,
                );
            }
            let (c, q_bits, lbl) = estimate_catalogued_symmetric(p, Some(meta));
            (c, q_bits, lbl, symmetric_status_for_primitive(p))
        } else {
            let (c, q_bits, lbl) = estimate_symmetric(&base, Some(lambda));
            (c, q_bits, lbl, symmetric_status_for_name(&base))
        };
        return AssumptionEstimate {
            classical_bits: c,
            quantum_bits: Some(q_bits),
            label: lbl.to_string(),
            status: sym_status,
            key_cap_derived: false,
            conditional_on: conditional,
            keyspace_cappable: true,
            unverified: false,
            missing_generic_params: false,
        };
    }
    // Kimi:RT-7-16: Honor explicit numeric bit-length argument (or `hash_out_bits`)
    // on `CRHF` / `CollisionResistance` instead of falling back to GenericSymmetric/Grover 128 b.
    if meta.id == "crhf" {
        let crhf_bits = desc
            .and_then(|d| d.hash_out_bits)
            .or_else(|| {
                desc.and_then(|d| {
                    d.named_params
                        .get("bits")
                        .or_else(|| d.named_params.get("out"))
                        .or_else(|| d.named_params.get("outbits"))
                        .or_else(|| d.named_params.get("digest"))
                        .or_else(|| d.named_params.get("digestbits"))
                        .or_else(|| d.named_params.get("hashbits"))
                        .or_else(|| d.named_params.get("n"))
                        .and_then(|v| eval_num_with_env(v, &profile.numeric_env))
                })
            })
            .or_else(|| {
                parse_numeric_args_with_env(&args, &profile.numeric_env)
                    .into_iter()
                    .next()
            })
            .or(profile.scheme_hash_out_bits);
        if let Some(ob) = crhf_bits {
            if !ob.is_finite() || ob <= 0.0 {
                push_issue_with_verdict(
                    issues,
                    "E_REFINE_PARAM_MISMATCH",
                    OvenVerdict::Burnt,
                    format!(
                        "invalid hash output width {ob} bits for assumption '{name}': must be finite and > 0"
                    ),
                    "Provide a positive hash output bit width (e.g. `CRHF(256)` or `CRHF(SHA256)`).".to_string(),
                );
                return AssumptionEstimate::new(
                    0.0,
                    Some(0.0),
                    "Broken(CRHF-invalid-bits)".to_string(),
                    EstimateStatus::broken("CRHF-invalid-bits"),
                    vec![format!("invalid CRHF output width `{ob}`")],
                    false,
                    true,
                );
            }
            return AssumptionEstimate {
                classical_bits: ob * 0.5,
                quantum_bits: Some(ob / 3.0),
                label: format!("CollisionSearch({ob:.0}-bit)"),
                status: EstimateStatus::Ok,
                key_cap_derived: false,
                conditional_on: conditional,
                keyspace_cappable: false,
                unverified: false,
                missing_generic_params: false,
            };
        }
    }
    if let Some(sym) = &profile.sym_param {
        let (c, q_bits, label, sym_status) = if let Some(p) = lookup_stdlib_primitive(sym) {
            if matches!(meta.id, "prf" | "mac" | "puncturedprf")
                && p.kind == PrimitiveKind::Hash
            {
                push_issue_with_verdict(
                    issues,
                    "E_REFINE_PARAM_MISMATCH",
                    OvenVerdict::Underbaked,
                    format!(
                        "keyed assumption '{name}' ({}) cannot be instantiated with unkeyed hash primitive '{}'",
                        meta.id, p.name
                    ),
                    format!(
                        "Use a keyed construction such as `HMAC_{}` instead of raw unkeyed `{}`.",
                        p.name, p.name
                    ),
                );
                return AssumptionEstimate::new(
                    0.0,
                    Some(0.0),
                    format!("Inapplicable(unkeyed-hash-{})", p.name),
                    EstimateStatus::inapplicable(format!("unkeyed-hash-{}", p.name)),
                    vec![format!(
                        "{} is unkeyed and cannot instantiate {}",
                        p.name, meta.id
                    )],
                    false,
                    true,
                );
            }
            let (c, q_bits, lbl) = estimate_catalogued_symmetric(p, Some(meta));
            (c, q_bits, lbl, symmetric_status_for_primitive(p))
        } else {
            let (c, q_bits, lbl) = estimate_symmetric(sym, Some(lambda));
            (c, q_bits, lbl, symmetric_status_for_name(sym))
        };
        return AssumptionEstimate {
            classical_bits: c,
            quantum_bits: Some(q_bits),
            label: label.to_string(),
            status: sym_status,
            key_cap_derived: false,
            conditional_on: conditional,
            keyspace_cappable: true,
            unverified: false,
            missing_generic_params: false,
        };
    }
    let (c, q_bits, label) = estimate_symmetric(&base, Some(lambda));
    AssumptionEstimate {
        classical_bits: c,
        quantum_bits: Some(q_bits),
        label: label.to_string(),
        status: symmetric_status_for_name(&base),
        key_cap_derived: false,
        conditional_on: conditional,
        keyspace_cappable: meta.keyspace_cappable,
        unverified: false,
        missing_generic_params: false,
    }
}

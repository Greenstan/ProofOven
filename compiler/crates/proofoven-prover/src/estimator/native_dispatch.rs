use proofoven_ir::assumptions::{AssumptionClass, AssumptionMeta};
use proofoven_ir::OvenVerdict;

use crate::types::SecurityMetric;
use crate::verdict_status::EstimateStatus;

use super::lookup::{normalize_ident_key, parse_assumption_parts};
use super::native_group::estimate_group_dlog_assumption;
use super::native_lwe::estimate_lattice_lwe_assumption;
use super::native_rsa::estimate_factoring_rsa_assumption;
use super::native_sis::estimate_lattice_sis_assumption;
use super::native_symmetric::estimate_symmetric_assumption;
use super::types::{
    push_issue_with_verdict, AssumptionEstimate, EstimatorIssue, RefineProfile,
    ResolvedAssumptionArg,
};

pub(super) fn native_assumption_estimate(
    name: &str,
    meta: Option<AssumptionMeta>,
    desc: Option<&ResolvedAssumptionArg>,
    profile: &RefineProfile,
    lambda: f64,
    metric: SecurityMetric,
    issues: &mut Vec<EstimatorIssue>,
) -> AssumptionEstimate {
    let (base, args) = parse_assumption_parts(name);
    let base_key = normalize_ident_key(&base);
    let mut conditional: Vec<String> = Vec::new();

    let Some(meta) = meta else {
        let is_declared = profile
            .declared_assumptions
            .iter()
            .any(|a| normalize_ident_key(a) == base_key)
            || desc.is_some_and(|d| d.user_declared_assumption);
        if is_declared {
            conditional.push(format!(
                "{name} (user-declared assumption without catalog security model)"
            ));
            return AssumptionEstimate {
                classical_bits: 0.0,
                quantum_bits: Some(0.0),
                label: "CustomAssumption(unmodeled)".to_string(),
                status: EstimateStatus::Ok,
                key_cap_derived: false,
                conditional_on: conditional,
                keyspace_cappable: false,
                unverified: true,
                missing_generic_params: false,
            };
        }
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
    };

    // S17-A-10: Cryptanalytically broken assumptions (e.g. GGH) always score 0.0 b (Burnt).
    if meta.broken {
        push_issue_with_verdict(
            issues,
            "E_REFINE_PARAM_MISMATCH",
            OvenVerdict::Burnt,
            format!(
                "assumption '{name}' ({}) is cryptanalytically broken (0.0 b security)",
                meta.id
            ),
            format!(
                "Replace broken assumption '{}' with a sound standardized primitive.",
                meta.id
            ),
        );
        return AssumptionEstimate {
            classical_bits: 0.0,
            quantum_bits: Some(0.0),
            label: format!("Broken({})", meta.id),
            status: EstimateStatus::broken(meta.id),
            key_cap_derived: false,
            conditional_on: vec![format!("broken assumption `{}` (0 bits)", meta.id)],
            keyspace_cappable: false,
            unverified: true,
            missing_generic_params: false,
        };
    }

    match meta.class {
        AssumptionClass::GroupDlog => estimate_group_dlog_assumption(
            name,
            meta,
            &args,
            desc,
            profile,
            lambda,
            conditional,
            issues,
        ),
        AssumptionClass::FactoringRsa => estimate_factoring_rsa_assumption(
            name,
            &base_key,
            &args,
            desc,
            profile,
            lambda,
            conditional,
            issues,
        ),
        AssumptionClass::LatticeLwe => estimate_lattice_lwe_assumption(
            name,
            &base_key,
            &args,
            desc,
            profile,
            metric,
            conditional,
            issues,
        ),
        AssumptionClass::LatticeSis => estimate_lattice_sis_assumption(
            name,
            &args,
            desc,
            profile,
            conditional,
            issues,
        ),
        AssumptionClass::QuantumPhysical => {
            return AssumptionEstimate {
                classical_bits: lambda,
                quantum_bits: Some(lambda),
                label: "QuantumPhysical/QPT".to_string(),
                status: EstimateStatus::Ok,
                key_cap_derived: false,
                conditional_on: conditional,
                keyspace_cappable: false,
                unverified: false,
                missing_generic_params: false,
            };
        }
        AssumptionClass::Symmetric => estimate_symmetric_assumption(
            name,
            &base,
            meta,
            &args,
            desc,
            profile,
            lambda,
            conditional,
            issues,
        ),
    }
}

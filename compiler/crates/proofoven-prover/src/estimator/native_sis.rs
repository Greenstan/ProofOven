use std::collections::BTreeMap;

use crate::verdict_status::EstimateStatus;

use super::primitives::estimate_sis_core_svp;
use super::resolve_helpers::eval_num_with_env;
use super::types::{
    key_norm, push_issue, AssumptionEstimate, EstimatorIssue, RefineProfile, ResolvedAssumptionArg,
};

pub(super) fn estimate_lattice_sis_assumption(
    name: &str,
    args: &[String],
    desc: Option<&ResolvedAssumptionArg>,
    profile: &RefineProfile,
    mut conditional: Vec<String>,
    issues: &mut Vec<EstimatorIssue>,
) -> AssumptionEstimate {
    // Kimi:RT-7-13: Parse explicit `assuming SIS(...)` / `MSIS(...)` arguments
    // (named and positional, with scoped `NumericEnv`) as baseline parameters, and
    // reject `refine params:` values that contradict them.
    let mut n_opt: Option<u32> = None;
    let mut k_opt: Option<u32> = None;
    let mut q_opt: Option<u64> = None;
    let mut beta_opt: Option<f64> = None;
    let mut explicit_n: Option<u32> = None;
    let mut explicit_k: Option<u32> = None;
    let mut explicit_q: Option<u64> = None;
    let mut explicit_beta: Option<f64> = None;

    if args.len() == 4 && args.iter().all(|a| !a.contains('=')) {
        if let Some(nv) = eval_num_with_env(&args[0], &profile.numeric_env)
            && nv.is_finite()
            && nv >= 1.0
            && nv <= u32::MAX as f64
        {
            let v = nv.round() as u32;
            n_opt = Some(v);
            explicit_n = Some(v);
        }
        if let Some(kv) = eval_num_with_env(&args[1], &profile.numeric_env)
            && kv.is_finite()
            && kv >= 1.0
            && kv <= u32::MAX as f64
        {
            let v = kv.round() as u32;
            k_opt = Some(v);
            explicit_k = Some(v);
        }
        if let Some(qv) = eval_num_with_env(&args[2], &profile.numeric_env)
            && qv.is_finite()
            && qv >= 0.0
            && qv <= u64::MAX as f64
            && (qv - qv.round()).abs() < 1e-6
        {
            let v = qv.round() as u64;
            q_opt = Some(v);
            explicit_q = Some(v);
        }
        if let Some(bv) = eval_num_with_env(&args[3], &profile.numeric_env) {
            beta_opt = Some(bv);
            explicit_beta = Some(bv);
        }
    }

    let mut named_map: BTreeMap<String, String> = BTreeMap::new();
    if let Some(d) = desc {
        for (k, v) in &d.named_params {
            named_map.insert(key_norm(k), v.clone());
        }
    }
    for a in args {
        if let Some((k, v)) = a.split_once('=') {
            named_map
                .entry(key_norm(k.trim()))
                .or_insert_with(|| v.trim().to_string());
        }
    }
    for (k, v) in &named_map {
        match k.as_str() {
            "n" => {
                if let Some(nv) = eval_num_with_env(v, &profile.numeric_env)
                    && nv.is_finite()
                    && nv >= 1.0
                    && nv <= u32::MAX as f64
                {
                    let val = nv.round() as u32;
                    n_opt = Some(val);
                    explicit_n = Some(val);
                }
            }
            "k" => {
                if let Some(kv) = eval_num_with_env(v, &profile.numeric_env)
                    && kv.is_finite()
                    && kv >= 1.0
                    && kv <= u32::MAX as f64
                {
                    let val = kv.round() as u32;
                    k_opt = Some(val);
                    explicit_k = Some(val);
                }
            }
            "q" | "modulus" => {
                if let Some(qv) = eval_num_with_env(v, &profile.numeric_env)
                    && qv.is_finite()
                    && qv >= 0.0
                    && qv <= u64::MAX as f64
                    && (qv - qv.round()).abs() < 1e-6
                {
                    let val = qv.round() as u64;
                    q_opt = Some(val);
                    explicit_q = Some(val);
                }
            }
            "beta" | "betasis" | "bound" | "norm" => {
                if let Some(bv) = eval_num_with_env(v, &profile.numeric_env) {
                    beta_opt = Some(bv);
                    explicit_beta = Some(bv);
                }
            }
            _ => {}
        }
    }

    let mut conflicts: Vec<String> = Vec::new();
    if let (Some(decl), Some(ov)) = (explicit_n, profile.param_n)
        && decl != ov
    {
        conflicts.push(format!("n (assuming={decl}, refine={ov})"));
    }
    if let (Some(decl), Some(ov)) = (explicit_k, profile.param_k)
        && decl != ov
    {
        conflicts.push(format!("k (assuming={decl}, refine={ov})"));
    }
    if let (Some(decl), Some(ov)) = (explicit_q, profile.param_q)
        && decl != ov
    {
        conflicts.push(format!("q (assuming={decl}, refine={ov})"));
    }
    if let (Some(decl), Some(ov)) = (explicit_beta, profile.param_beta_sis)
        && (decl - ov).abs() > 1e-6
    {
        conflicts.push(format!("beta_sis (assuming={decl}, refine={ov})"));
    }
    if !conflicts.is_empty() {
        let msg = format!(
            "conflicting refine parameters contradict explicitly declared assumption '{name}': {}",
            conflicts.join(", ")
        );
        push_issue(
            issues,
            "E_REFINE_PARAM_MISMATCH",
            msg.clone(),
            "Ensure `refine ... params:` matches the parameters declared in `assuming`.".to_string(),
        );
        conditional.push(msg);
        return AssumptionEstimate::new(
            0.0,
            Some(0.0),
            "Unverified(conflicting-lattice-params)".to_string(),
            EstimateStatus::unverified("conflicting-lattice-params"),
            conditional,
            false,
            true,
        );
    }

    if let Some(n) = profile.param_n {
        n_opt = Some(n);
    }
    if let Some(k) = profile.param_k {
        k_opt = Some(k);
    }
    if let Some(q) = profile.param_q {
        q_opt = Some(q);
    }
    if let Some(beta) = profile.param_beta_sis {
        beta_opt = Some(beta);
    }

    if let (Some(n), Some(k), Some(q), Some(beta_sis)) = (n_opt, k_opt, q_opt, beta_opt) {
        if q <= 2
            || n == 0
            || k == 0
            || !beta_sis.is_finite()
            || beta_sis < 1.0
            || beta_sis >= q as f64
        {
            push_issue(
                issues,
                "E_REFINE_PARAM_MISMATCH",
                format!(
                    "invalid SIS parameters (n={n}, k={k}, q={q}, beta_sis={beta_sis}) for assumption '{name}': requires n,k > 0, q >= 3, and 1 <= beta_sis < q"
                ),
                "Provide a valid Euclidean norm bound `1 <= beta_sis < q`.".to_string(),
            );
            return AssumptionEstimate {
                classical_bits: 0.0,
                quantum_bits: Some(0.0),
                label: "Unverified(invalid-lattice-params)".to_string(),
                status: EstimateStatus::unverified("invalid-lattice-params"),
                key_cap_derived: false,
                conditional_on: vec![format!("invalid SIS parameters for `{name}`")],
                keyspace_cappable: false,
                unverified: true,
                missing_generic_params: false,
            };
        }
        let (c, q_bits, bkz) = estimate_sis_core_svp(n, k, q, beta_sis);
        if bkz == 0 {
            push_issue(
                issues,
                "E_REFINE_PARAM_MISMATCH",
                format!(
                    "SIS parameters (n={n}, k={k}, q={q}, beta_sis={beta_sis}) for assumption '{name}' could not be scored by GSA within lattice dimension"
                ),
                "Provide SIS parameters with a valid BKZ attack block size within lattice dimension.".to_string(),
            );
            return AssumptionEstimate {
                classical_bits: 0.0,
                quantum_bits: Some(0.0),
                label: "Unverified(invalid-lattice-params)".to_string(),
                status: EstimateStatus::unverified("invalid-lattice-params"),
                key_cap_derived: false,
                conditional_on: vec![format!("unverifiable SIS parameters for `{name}`")],
                keyspace_cappable: false,
                unverified: true,
                missing_generic_params: false,
            };
        }
        return AssumptionEstimate {
            classical_bits: c,
            quantum_bits: Some(q_bits),
            label: format!(
                "SIS-CoreSVP(n={n},k={k},q={q},beta_sis={beta_sis:.0},bkz={bkz})"
            ),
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
            "estimator for assumption '{name}' is missing required SIS parameters n, k, q, beta_sis"
        ),
        "Add `params: n=256,k=6,q=8380417,beta_sis=262144` (or the intended SIS parameters) in `refine`.".to_string(),
    );
    return AssumptionEstimate::missing_generic(conditional);
}

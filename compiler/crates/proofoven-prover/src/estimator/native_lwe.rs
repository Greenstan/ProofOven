use std::collections::BTreeMap;

use crate::types::SecurityMetric;
use crate::verdict_status::EstimateStatus;

use super::primitives::{
    estimate_lwe_params_core_svp_log2_q, estimate_mlwe_core_svp_log2_q, format_q_label,
};
use super::resolve_helpers::{eval_log2_with_env, eval_num_with_env, parse_numeric_args_with_env};
use super::types::{
    key_norm, push_issue, AssumptionEstimate, EstimatorIssue, RefineProfile, ResolvedAssumptionArg,
};

#[allow(clippy::too_many_arguments)]
pub(super) fn estimate_lattice_lwe_assumption(
    name: &str,
    base_key: &str,
    args: &[String],
    desc: Option<&ResolvedAssumptionArg>,
    profile: &RefineProfile,
    metric: SecurityMetric,
    mut conditional: Vec<String>,
    issues: &mut Vec<EstimatorIssue>,
) -> AssumptionEstimate {
    let nums = parse_numeric_args_with_env(&args, &profile.numeric_env);
    let mut n_opt: Option<u32> = None;
    let mut k_opt: Option<u32> = None;
    let mut q_log2_opt: Option<f64> = None;
    let mut q_exact_opt: Option<u64> = None;
    let mut eta_opt: Option<f64> = None;
    let mut sigma_opt: Option<f64> = None;
    let mut secret_sigma_opt: Option<f64> = None;
    let mut m_opt: Option<usize> = None;

    // Track explicitly declared assumption arguments separately from 1-arg shorthand
    // presets (`MLWE(768)`) so `refine ... params:` can specialize presets (`AUD-EST-05`)
    // while contradicting an explicit `assuming` argument fails closed (`RT-W14-31`).
    let mut explicit_n: Option<u32> = None;
    let mut explicit_k: Option<u32> = None;
    let mut explicit_q_log2: Option<f64> = None;
    let mut explicit_q_exact: Option<u64> = None;
    let mut explicit_eta: Option<f64> = None;
    let mut explicit_sigma: Option<f64> = None;
    let mut explicit_secret_sigma: Option<f64> = None;
    let mut explicit_m: Option<usize> = None;

    // 1. Base shorthand preset from assumption args.
    if (base_key == "mlwe" || base_key == "rlwe") && nums.len() == 1 && args.len() == 1 {
        if let Some((n, k, q, eta)) = match nums[0].round() as u32 {
            512 => Some((256, 2, 3329u64, 3.0)),
            768 => Some((256, 3, 3329u64, 2.0)),
            1024 => Some((256, 4, 3329u64, 2.0)),
            _ => None,
        } {
            n_opt = Some(n);
            k_opt = Some(k);
            q_log2_opt = Some((q as f64).log2());
            q_exact_opt = Some(q);
            eta_opt = Some(eta);
        }
    } else if (base_key == "mlwe" || base_key == "rlwe")
        && args.len() == 4
        && args.iter().all(|a| !a.contains('='))
    {
        // stdlib `MLWE(k, n, q, eta)` argument order, preserving log2_q for large moduli.
        if let Some(kv) = eval_num_with_env(&args[0], &profile.numeric_env)
            && kv.is_finite()
            && kv >= 1.0
            && kv <= u32::MAX as f64
        {
            let v = kv.round() as u32;
            k_opt = Some(v);
            explicit_k = Some(v);
        }
        if let Some(nv) = eval_num_with_env(&args[1], &profile.numeric_env)
            && nv.is_finite()
            && nv >= 1.0
            && nv <= u32::MAX as f64
        {
            let v = nv.round() as u32;
            n_opt = Some(v);
            explicit_n = Some(v);
        }
        if let Some(ql2) = eval_log2_with_env(&args[2], &profile.numeric_env) {
            let exact = eval_num_with_env(&args[2], &profile.numeric_env).and_then(|qv| {
                if qv.is_finite()
                    && qv >= 0.0
                    && qv <= u64::MAX as f64
                    && (qv - qv.round()).abs() < 1e-6
                {
                    Some(qv.round() as u64)
                } else {
                    None
                }
            });
            q_log2_opt = Some(ql2);
            q_exact_opt = exact;
            explicit_q_log2 = Some(ql2);
            explicit_q_exact = exact;
        }
        if let Some(ev) = eval_num_with_env(&args[3], &profile.numeric_env) {
            eta_opt = Some(ev);
            explicit_eta = Some(ev);
        }
    }

    // 2. Overlay `desc.named_params` (and inline `k=v` args) (`AUD-EST-11`).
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
            "q" => {
                if let Some(ql2) = eval_log2_with_env(v, &profile.numeric_env) {
                    let exact = eval_num_with_env(v, &profile.numeric_env).and_then(|qv| {
                        if qv.is_finite()
                            && qv >= 0.0
                            && qv <= u64::MAX as f64
                            && (qv - qv.round()).abs() < 1e-6
                        {
                            Some(qv.round() as u64)
                        } else {
                            None
                        }
                    });
                    q_log2_opt = Some(ql2);
                    q_exact_opt = exact;
                    explicit_q_log2 = Some(ql2);
                    explicit_q_exact = exact;
                }
            }
            "eta" => {
                if let Some(ev) = eval_num_with_env(v, &profile.numeric_env) {
                    eta_opt = Some(ev);
                    explicit_eta = Some(ev);
                }
            }
            "sigma" => {
                if let Some(sv) = eval_num_with_env(v, &profile.numeric_env) {
                    sigma_opt = Some(sv);
                    explicit_sigma = Some(sv);
                }
            }
            "secretsigma" => {
                if let Some(sv) = eval_num_with_env(v, &profile.numeric_env) {
                    secret_sigma_opt = Some(sv);
                    explicit_secret_sigma = Some(sv);
                }
            }
            "m" => {
                if let Some(mv) = eval_num_with_env(v, &profile.numeric_env)
                    && mv.is_finite()
                    && mv >= 1.0
                    && mv <= usize::MAX as f64
                {
                    let val = mv.round() as usize;
                    m_opt = Some(val);
                    explicit_m = Some(val);
                }
            }
            _ => {}
        }
    }

    // RT-W14-31: Reject `refine ... params:` values that contradict explicitly declared
    // arguments on `assuming` instead of silently overwriting weak parameters.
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
    if let (Some(decl_l2), Some(ov_l2)) = (explicit_q_log2, profile.param_q_log2) {
        let q_mismatch = match (explicit_q_exact, profile.param_q) {
            (Some(dq), Some(oq)) => dq != oq,
            _ => (decl_l2 - ov_l2).abs() > 1e-12,
        };
        if q_mismatch {
            conflicts.push(format!(
                "q (assuming={}, refine={})",
                format_q_label(decl_l2, explicit_q_exact),
                format_q_label(ov_l2, profile.param_q)
            ));
        }
    }
    if let (Some(decl), Some(ov)) = (explicit_eta, profile.param_eta)
        && (decl - ov).abs() > 1e-6
    {
        conflicts.push(format!("eta (assuming={decl}, refine={ov})"));
    }
    if let (Some(decl), Some(ov)) = (explicit_sigma, profile.param_sigma)
        && (decl - ov).abs() > 1e-6
    {
        conflicts.push(format!("sigma (assuming={decl}, refine={ov})"));
    }
    if let (Some(decl), Some(ov)) = (explicit_secret_sigma, profile.param_secret_sigma)
        && (decl - ov).abs() > 1e-6
    {
        conflicts.push(format!("secret_sigma (assuming={decl}, refine={ov})"));
    }
    if let (Some(decl), Some(ov)) = (explicit_m, profile.param_m)
        && decl != ov
    {
        conflicts.push(format!("m (assuming={decl}, refine={ov})"));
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

    // 3. Overlay partial `profile.param_*` overrides on shorthand presets (`AUD-EST-05`).
    if let Some(n) = profile.param_n {
        n_opt = Some(n);
    }
    if let Some(k) = profile.param_k {
        k_opt = Some(k);
    }
    if let Some(ql2) = profile.param_q_log2 {
        q_log2_opt = Some(ql2);
        q_exact_opt = profile.param_q;
    }
    if let Some(eta) = profile.param_eta {
        eta_opt = Some(eta);
    }
    if let Some(sigma) = profile.param_sigma {
        sigma_opt = Some(sigma);
    }
    if let Some(ss) = profile.param_secret_sigma {
        secret_sigma_opt = Some(ss);
    }
    if let Some(m) = profile.param_m {
        m_opt = Some(m);
    }

    // Reject conflicting `sigma` supplied alongside a CBD (`eta`) preset unless `eta` is explicitly overridden.
    if profile.param_sigma.is_some()
        && profile.param_eta.is_none()
        && !named_map.contains_key("eta")
        && eta_opt.is_some()
    {
        let msg = format!(
            "conflicting lattice noise parameter 'sigma' supplied for CBD/eta assumption '{name}' (eta={:.1})",
            eta_opt.unwrap_or(0.0)
        );
        push_issue(
            issues,
            "E_REFINE_PARAM_MISMATCH",
            msg.clone(),
            "Use `eta` for MLWE CBD presets or specify an explicit LWE assumption with `n`, `q`, and `sigma`.".to_string(),
        );
        conditional.push(msg);
        return AssumptionEstimate {
            classical_bits: 0.0,
            quantum_bits: Some(0.0),
            label: "Unverified(invalid-lattice-params)".to_string(),
            status: EstimateStatus::unverified("invalid-lattice-params"),
            key_cap_derived: false,
            conditional_on: conditional,
            keyspace_cappable: false,
            unverified: true,
            missing_generic_params: false,
        };
    }

    // Check explicit LWE (`sigma`) path first when `k` is not explicitly set in profile/named.
    if let Some(sigma) = sigma_opt
        && profile.param_k.is_none()
        && !named_map.contains_key("k")
        && eta_opt.is_none()
    {
        // AUD-EST-06: require explicit `n` and `q` — never default to 768 / 3329.
        if let (Some(n_u32), Some(log2_q)) = (n_opt, q_log2_opt) {
            let n_dim = n_u32 as usize;
            let m = m_opt.unwrap_or(n_dim);
            let secret_sigma = secret_sigma_opt.unwrap_or(sigma);
            if let Err(reason) = proofoven_estimators::lwe::validate_lwe_params_log2_q(
                n_dim,
                log2_q,
                sigma,
                m,
                secret_sigma,
            ) {
                push_issue(
                    issues,
                    "E_REFINE_PARAM_MISMATCH",
                    format!("{reason} (assumption '{name}')"),
                    "Use parameters in the decryption-correctness/core-SVP calibrated range: sigma > 0, sigma <= q/4, and 6*sqrt(n)*sigma*secret_sigma <= q.".to_string(),
                );
                conditional.push(reason);
                return AssumptionEstimate {
                    classical_bits: 0.0,
                    quantum_bits: Some(0.0),
                    label: "Unverified(invalid-lattice-params)".to_string(),
                    status: EstimateStatus::unverified("invalid-lattice-params"),
                    key_cap_derived: false,
                    conditional_on: conditional,
                    keyspace_cappable: false,
                    unverified: true,
                    missing_generic_params: false,
                };
            }
            let (c, q_bits, beta) = estimate_lwe_params_core_svp_log2_q(
                n_dim,
                log2_q,
                sigma,
                m,
                secret_sigma,
                metric,
            );
            let q_lbl = format_q_label(log2_q, q_exact_opt);
            return AssumptionEstimate {
                classical_bits: c,
                quantum_bits: Some(q_bits),
                label: format!(
                    "LWE-CoreSVP(n={n_dim},q={q_lbl},sigma={sigma:.2},beta={beta})"
                ),
                status: EstimateStatus::Ok,
                key_cap_derived: false,
                conditional_on: conditional,
                keyspace_cappable: false,
                unverified: false,
                missing_generic_params: false,
            };
        }
    }

    if let (Some(n), Some(k), Some(log2_q), Some(eta)) = (n_opt, k_opt, q_log2_opt, eta_opt)
    {
        if let Err(reason) =
            proofoven_estimators::lwe::validate_mlwe_cbd_params_log2_q(n, k, log2_q, eta)
        {
            push_issue(
                issues,
                "E_REFINE_PARAM_MISMATCH",
                format!("{reason} (assumption '{name}')"),
                "Use parameters in the decryption-correctness/core-SVP calibrated range: positive n,k,q, integer eta >= 1 with 3*sqrt(n*k)*eta <= q and eta < q/2 (e.g. ML-KEM-768: n=256,k=3,q=3329,eta=2).".to_string(),
            );
            conditional.push(reason);
            return AssumptionEstimate {
                classical_bits: 0.0,
                quantum_bits: Some(0.0),
                label: "Unverified(invalid-lattice-params)".to_string(),
                status: EstimateStatus::unverified("invalid-lattice-params"),
                key_cap_derived: false,
                conditional_on: conditional,
                keyspace_cappable: false,
                unverified: true,
                missing_generic_params: false,
            };
        }
        let (c, q_bits, beta) = estimate_mlwe_core_svp_log2_q(n, k, log2_q, eta, metric);
        let q_lbl = format_q_label(log2_q, q_exact_opt);
        return AssumptionEstimate {
            classical_bits: c,
            quantum_bits: Some(q_bits),
            label: format!(
                "CoreSVP(n={n},k={k},q={q_lbl},eta={eta:.1},beta={beta})"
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
            "estimator for assumption '{name}' is missing required LWE/MLWE parameters n, k, q, eta (provide `MLWE(768)` or `params: n=256,k=3,q=3329,eta=2`)"
        ),
        "Add the intended lattice parameters in `refine ... params:` or use a catalogued `estimators:` preset.".to_string(),
    );
    return AssumptionEstimate::missing_generic(conditional);
}

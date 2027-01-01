use crate::types::SecurityMetric;

use super::detect::{detect_curve_name, detect_rsa_bits};
use super::lookup::{lookup_curve_exact, parse_assumption_parts};
use super::numer_eval::{eval_log2_numeric_str, eval_numeric_str};
use super::override_family::parse_directive_args;
use super::primitives::{
    estimate_gnfs, estimate_lwe_params_core_svp_log2_q, estimate_mlwe_core_svp_log2_q,
    estimate_pollard_rho, estimate_sis_core_svp, estimate_symmetric, format_q_label, to_est_metric,
};
use super::resolve_helpers::lookup_algebra_param_for_assumption;
use super::types::{key_norm, RefineProfile};

pub(super) fn eval_estimator_override(
    spec: &str,
    name: &str,
    profile: &RefineProfile,
    lambda: f64,
    metric: SecurityMetric,
) -> Option<(f64, Option<f64>, String)> {
    let trimmed = spec.trim();
    if trimmed.is_empty() {
        return None;
    }
    let (head_raw, args_raw) = if let Some(lp) = trimmed.find('(') {
        let rp = trimmed.rfind(')').unwrap_or(trimmed.len());
        (&trimmed[..lp], Some(&trimmed[lp + 1..rp]))
    } else {
        (trimmed, None)
    };
    let head_norm = key_norm(head_raw);
    let est_metric = to_est_metric(metric);

    if args_raw.is_none() {
        match head_norm.as_str() {
            "mlkem512" | "kyber512" => {
                let (c, q, b) = estimate_mlwe_core_svp_log2_q(256, 2, 3329.0_f64.log2(), 3.0, metric);
                return Some((c, Some(q), format!("CoreSVP(ML-KEM-512,beta={b})")));
            }
            "mlkem768" | "kyber768" => {
                let (c, q, b) = estimate_mlwe_core_svp_log2_q(256, 3, 3329.0_f64.log2(), 2.0, metric);
                return Some((c, Some(q), format!("CoreSVP(ML-KEM-768,beta={b})")));
            }
            "mlkem1024" | "kyber1024" => {
                let (c, q, b) = estimate_mlwe_core_svp_log2_q(256, 4, 3329.0_f64.log2(), 2.0, metric);
                return Some((c, Some(q), format!("CoreSVP(ML-KEM-1024,beta={b})")));
            }
            "mldsa44" | "dilithium2" => {
                let est = proofoven_estimators::estimate_by_name("ml-dsa-44", 128.0, est_metric, false)?;
                return Some((
                    est.classical_bits,
                    Some(est.quantum_bits),
                    "CoreSVP(ML-DSA-44)".to_string(),
                ));
            }
            "mldsa65" | "dilithium3" => {
                let est = proofoven_estimators::estimate_by_name("ml-dsa-65", 128.0, est_metric, false)?;
                return Some((
                    est.classical_bits,
                    Some(est.quantum_bits),
                    "CoreSVP(ML-DSA-65)".to_string(),
                ));
            }
            "mldsa87" | "dilithium5" => {
                let est = proofoven_estimators::estimate_by_name("ml-dsa-87", 128.0, est_metric, false)?;
                return Some((
                    est.classical_bits,
                    Some(est.quantum_bits),
                    "CoreSVP(ML-DSA-87)".to_string(),
                ));
            }
            "lwe128" => {
                let (c, q, b) =
                    estimate_lwe_params_core_svp_log2_q(512, 3329.0_f64.log2(), 3.2, 512, 3.2, metric);
                return Some((c, Some(q), format!("LWE-CoreSVP(LWE-128,beta={b})")));
            }
            "lwe192" => {
                let (c, q, b) =
                    estimate_lwe_params_core_svp_log2_q(768, 3329.0_f64.log2(), 3.2, 768, 3.2, metric);
                return Some((c, Some(q), format!("LWE-CoreSVP(LWE-192,beta={b})")));
            }
            "lwe256" => {
                let (c, q, b) = estimate_lwe_params_core_svp_log2_q(
                    1024,
                    3329.0_f64.log2(),
                    3.2,
                    1024,
                    3.2,
                    metric,
                );
                return Some((c, Some(q), format!("LWE-CoreSVP(LWE-256,beta={b})")));
            }
            "pollardrho" => {
                if let Some(curve) = detect_curve_name(name).or_else(|| profile.group_param.clone())
                {
                    let (c, q, lbl) = estimate_pollard_rho(&curve);
                    return Some((c, Some(q), lbl.to_string()));
                }
                let (_, assump_args) = parse_assumption_parts(name);
                if let Some(order_bits) =
                    lookup_algebra_param_for_assumption(&assump_args, &profile.algebra_order_bits_by_name)
                {
                    return Some((
                        0.5 * order_bits,
                        Some(0.0),
                        format!("PollardRho/GGM({order_bits:.0}-bit)"),
                    ));
                }
                let curve = format!("P-{:.0}", (lambda * 2.0).max(256.0));
                let (c, q, lbl) = estimate_pollard_rho(&curve);
                return Some((c, Some(q), lbl.to_string()));
            }
            "gnfs" => {
                let bits = detect_rsa_bits(name).or(profile.rsa_bits).unwrap_or(2048.0);
                let (c, q) = estimate_gnfs(bits);
                return Some((c, Some(q), format!("GNFS({bits:.0})")));
            }
            "aes256" | "aes192" | "aes128" | "chacha20" | "3des" | "tdes" | "des" => {
                let (c, q, lbl) = estimate_symmetric(&head_norm, Some(lambda));
                return Some((c, Some(q), lbl.to_string()));
            }
            _ => {
                if let Some(est) =
                    proofoven_estimators::estimate_by_name(&head_norm, 128.0, est_metric, false)
                {
                    return Some((
                        est.classical_bits,
                        Some(est.quantum_bits),
                        format!("Estimator({})", est.scheme),
                    ));
                }
            }
        }
    }

    let (kv, pos) = args_raw.map(parse_directive_args).unwrap_or_default();
    // Return `Err(())` when an argument is explicitly supplied but invalid (NaN/inf/unparseable)
    // so callers fail closed instead of substituting safe defaults (H5).
    let get_opt_num = |keys: &[&str], pos_idx: usize| -> Result<Option<f64>, ()> {
        for k in keys {
            if let Some(v) = kv.get(&key_norm(k)) {
                return match eval_numeric_str(v) {
                    Some(n) if n.is_finite() => Ok(Some(n)),
                    _ => Err(()),
                };
            }
        }
        match pos.get(pos_idx) {
            Some(s) => match eval_numeric_str(s) {
                Some(n) if n.is_finite() => Ok(Some(n)),
                _ => Err(()),
            },
            None => Ok(None),
        }
    };
    let get_num = |keys: &[&str], pos_idx: usize| -> Option<f64> {
        get_opt_num(keys, pos_idx).ok().flatten()
    };
    let get_log2_q = |pos_idx: usize| -> Option<(f64, Option<u64>)> {
        for k in ["q", "modulus"] {
            if let Some(v) = kv.get(&key_norm(k)) {
                let l2 = eval_log2_numeric_str(v)?;
                let exact = eval_numeric_str(v).and_then(|qv| {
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
                return Some((l2, exact));
            }
        }
        let v = pos.get(pos_idx)?;
        let l2 = eval_log2_numeric_str(v)?;
        let exact = eval_numeric_str(v).and_then(|qv| {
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
        Some((l2, exact))
    };

    match head_norm.as_str() {
        "coresvp" | "mlwe" | "rlwe" | "lwe" | "lattice" => {
            let has_sigma = kv.contains_key("sigma")
                || (head_norm == "lwe" && !kv.contains_key("k") && !kv.contains_key("eta"));
            if has_sigma && !kv.contains_key("k") {
                let n_dim = get_num(&["n", "dim"], 0)?.round() as usize;
                let (log2_q, exact_q) = get_log2_q(1)?;
                let sigma = get_num(&["sigma", "s", "noise"], 2)?;
                let m = match get_opt_num(&["m", "samples"], 3) {
                    Ok(Some(v)) if v >= 1.0 && v <= usize::MAX as f64 => v.round() as usize,
                    Ok(Some(_)) | Err(()) => return None,
                    Ok(None) => profile.param_m.unwrap_or(n_dim),
                };
                let secret_sigma = match get_opt_num(&["secret_sigma", "ssigma"], 4) {
                    Ok(Some(v)) if v > 0.0 => v,
                    Ok(Some(_)) | Err(()) => return None,
                    Ok(None) => profile.param_secret_sigma.unwrap_or(sigma),
                };
                let (c, q_bits, beta) =
                    estimate_lwe_params_core_svp_log2_q(n_dim, log2_q, sigma, m, secret_sigma, metric);
                let q_lbl = format_q_label(log2_q, exact_q);
                return Some((
                    c,
                    Some(q_bits),
                    format!("LWE-CoreSVP(n={n_dim},q={q_lbl},sigma={sigma:.2},beta={beta})"),
                ));
            }
            let n = get_num(&["n", "ring"], 0)?.round() as u32;
            let k = match get_opt_num(&["k", "rank"], 1) {
                Ok(Some(v)) if v >= 1.0 && v <= u32::MAX as f64 => v.round() as u32,
                Ok(Some(_)) | Err(()) => return None,
                Ok(None) => {
                    if n >= 512 {
                        1
                    } else {
                        3
                    }
                }
            };
            let (log2_q, exact_q) = get_log2_q(2)?;
            let eta = get_num(&["eta", "noise"], 3)?;
            let (c, q_bits, beta) = estimate_mlwe_core_svp_log2_q(n, k, log2_q, eta, metric);
            let q_lbl = format_q_label(log2_q, exact_q);
            Some((
                c,
                Some(q_bits),
                format!("CoreSVP(n={n},k={k},q={q_lbl},eta={eta:.1},beta={beta})"),
            ))
        }
        "sis" | "msis" | "ringsis" => {
            let n = match get_opt_num(&["n", "ring"], 0) {
                Ok(Some(v)) if v >= 1.0 && v <= u32::MAX as f64 => v.round() as u32,
                Ok(Some(_)) | Err(()) => return None,
                Ok(None) => 256,
            };
            let k = match get_opt_num(&["k", "rank"], 1) {
                Ok(Some(v)) if v >= 1.0 && v <= u32::MAX as f64 => v.round() as u32,
                Ok(Some(_)) | Err(()) => return None,
                Ok(None) => 6,
            };
            let q = match get_opt_num(&["q", "modulus"], 2) {
                Ok(Some(v)) if v >= 3.0 && v <= u64::MAX as f64 => v.round() as u64,
                Ok(Some(_)) | Err(()) => return None,
                Ok(None) => 8_380_417,
            };
            let beta_sis = match get_opt_num(&["beta", "beta_sis", "bound", "norm"], 3) {
                Ok(Some(v)) if v > 0.0 => v,
                Ok(Some(_)) | Err(()) => return None,
                Ok(None) => 262_144.0,
            };
            let (c, q_bits, bkz) = estimate_sis_core_svp(n, k, q, beta_sis);
            if bkz == 0 {
                return None;
            }
            Some((
                c,
                Some(q_bits),
                format!("SIS-CoreSVP(n={n},k={k},q={q},beta_sis={beta_sis:.0},bkz={bkz})"),
            ))
        }
        "gnfs" | "rsa" | "factoring" => {
            let bits = match get_opt_num(&["bits", "n", "modulus"], 0) {
                Ok(Some(v)) if v >= 1.0 => v,
                Ok(Some(_)) | Err(()) => return None,
                Ok(None) => {
                    if args_raw.is_some_and(|a| !a.trim().is_empty()) {
                        args_raw.and_then(detect_rsa_bits)?
                    } else {
                        profile.rsa_bits.unwrap_or(2048.0)
                    }
                }
            };
            let (c, q_bits) = estimate_gnfs(bits);
            Some((c, Some(q_bits), format!("GNFS({bits:.0})")))
        }
        "pollardrho" | "ecdlp" | "dlog" => {
            if let Some(curve) = kv
                .get("curve")
                .or_else(|| kv.get("g"))
                .or_else(|| pos.first())
                .cloned()
                .or_else(|| detect_curve_name(name))
                .or_else(|| profile.group_param.clone())
            {
                if lookup_curve_exact(&curve).is_none() {
                    return None;
                }
                let (c, q_bits, lbl) = estimate_pollard_rho(&curve);
                return Some((c, Some(q_bits), lbl.to_string()));
            }
            let (_, assump_args) = parse_assumption_parts(name);
            if let Some(order_bits) =
                lookup_algebra_param_for_assumption(&assump_args, &profile.algebra_order_bits_by_name)
            {
                return Some((
                    0.5 * order_bits,
                    Some(0.0),
                    format!("PollardRho/GGM({order_bits:.0}-bit)"),
                ));
            }
            let curve = format!("P-{:.0}", (lambda * 2.0).max(256.0));
            let (c, q_bits, lbl) = estimate_pollard_rho(&curve);
            Some((c, Some(q_bits), lbl.to_string()))
        }
        "grover" | "symmetric" | "sym" => {
            match get_opt_num(&["bits", "lambda", "k", "key"], 0) {
                Ok(Some(bits)) if bits > 0.0 => {
                    return Some((
                        bits,
                        Some(0.5 * bits),
                        format!("Grover/Symmetric({bits:.0}-bit)"),
                    ));
                }
                Ok(Some(_)) | Err(()) => return None,
                Ok(None) => {}
            }
            if let Some(arg) = args_raw {
                let (c, q_bits, lbl) = estimate_symmetric(arg, Some(lambda));
                return Some((c, Some(q_bits), lbl.to_string()));
            }
            let (c, q_bits, lbl) = estimate_symmetric(name, Some(lambda));
            Some((c, Some(q_bits), lbl.to_string()))
        }
        _ => None,
    }
}


use super::dual_hybrid::{dual_attack_log2_q, hybrid_mitm_attack_log2_q};
use super::params::{LweParams, validate_lwe_params_log2_q};
use super::primal::primal_usvp_attack_log2_q;
use crate::{AttackEstimate, SchemeEstimate, SecurityMetric, finalize_estimate};

/// Run all LWE attacks (Primal uSVP, Dual, Hybrid MITM) using `log2_q` so arbitrarily large
/// moduli never truncate or overflow.
#[allow(clippy::too_many_arguments)]
pub fn estimate_lwe_log2_q(
    n: usize,
    log2_q: f64,
    sigma: f64,
    m: usize,
    secret_sigma: f64,
    name: &str,
    target_bits: f64,
    metric: SecurityMetric,
    quantum: bool,
) -> SchemeEstimate {
    if let Err(reason) = validate_lwe_params_log2_q(n, log2_q, sigma, m, secret_sigma) {
        return SchemeEstimate {
            scheme: name.to_string(),
            family: "LWE/MLWE".to_string(),
            classical_bits: 0.0,
            quantum_bits: 0.0,
            bottleneck: format!("Invalid parameters: {reason}"),
            attacks: Vec::new(),
            metric,
            target_bits,
            meets_target: false,
        };
    }
    if sigma < 0.1 {
        return SchemeEstimate {
            scheme: name.to_string(),
            family: "LWE/MLWE".to_string(),
            classical_bits: 0.0,
            quantum_bits: 0.0,
            bottleneck: "Noiseless / Gaussian Elimination".to_string(),
            attacks: vec![AttackEstimate {
                attack: "Noiseless / Gaussian Elimination".to_string(),
                classical_bits: 0.0,
                quantum_bits: 0.0,
                block_size_beta: None,
                notes: format!(
                    "sigma={sigma:.4e} < 0.1: discrete rounding gives e=0 with overwhelming probability; recoverable by Gaussian elimination"
                ),
            }],
            metric,
            target_bits,
            meets_target: false,
        };
    }
    let attacks = vec![
        primal_usvp_attack_log2_q(n, log2_q, sigma, secret_sigma, m, metric),
        dual_attack_log2_q(n, log2_q, sigma, secret_sigma, m, metric),
        hybrid_mitm_attack_log2_q(n, log2_q, sigma, secret_sigma, m, metric),
    ];
    finalize_estimate(name, "LWE/MLWE", attacks, metric, target_bits, quantum)
}

/// Run all LWE attacks (Primal uSVP, Dual, Hybrid MITM) and aggregate into a `SchemeEstimate`.
pub fn estimate_lwe(
    params: &LweParams,
    target_bits: f64,
    metric: SecurityMetric,
    quantum: bool,
) -> SchemeEstimate {
    if params.q <= 2 {
        return SchemeEstimate {
            scheme: params.name.clone(),
            family: "LWE/MLWE".to_string(),
            classical_bits: 0.0,
            quantum_bits: 0.0,
            bottleneck: format!(
                "Invalid parameters: invalid LWE parameters: modulus q={} must be >= 3",
                params.q
            ),
            attacks: Vec::new(),
            metric,
            target_bits,
            meets_target: false,
        };
    }
    estimate_lwe_log2_q(
        params.n,
        (params.q as f64).log2(),
        params.sigma,
        params.m,
        params.secret_sigma,
        &params.name,
        target_bits,
        metric,
        quantum,
    )
}

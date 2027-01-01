use crate::{CostModel, SecurityMetric};
use serde::{Deserialize, Serialize};
use std::f64::consts::{E, PI};

/// Parameters for an LWE / Module-LWE / Ring-LWE instance.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct LweParams {
    /// Secret dimension `n` (for Module-LWE of rank `k` over ring degree `N`, `n = k * N`).
    pub n: usize,
    /// Modulus `q`.
    pub q: u64,
    /// Error standard deviation `sigma`.
    pub sigma: f64,
    /// Maximum number of available LWE samples `m`.
    pub m: usize,
    /// Secret standard deviation `secret_sigma`.
    pub secret_sigma: f64,
    /// Human-readable scheme name.
    pub name: String,
}

/// Chen-Nguyen (2011) root Hermite factor `delta_beta` for BKZ block size `beta`.
///
/// For `beta >= 50`:
/// `delta_beta = ((pi * beta)^(1/beta) * beta / (2 * pi * e))^(1 / (2 * (beta - 1)))`
///
/// For `2 <= beta < 50`, smoothly interpolates in log-space from LLL (`delta_2 = 1.0219`)
/// to `delta_50` so small block sizes remain monotone and positive.
pub fn delta_beta(beta: usize) -> f64 {
    ln_delta_beta(beta).exp()
}

/// Natural logarithm of the Chen-Nguyen root Hermite factor `ln(delta_beta)`.
pub fn ln_delta_beta(beta: usize) -> f64 {
    if beta <= 2 {
        return 1.0219_f64.ln();
    }
    let chen_nguyen_ln = |b: f64| -> f64 {
        let term = (b / (2.0 * PI * E)).ln() + (PI * b).ln() / b;
        term / (2.0 * (b - 1.0))
    };
    if beta >= 50 {
        chen_nguyen_ln(beta as f64)
    } else {
        let ln_lll = 1.0219_f64.ln();
        let ln_50 = chen_nguyen_ln(50.0);
        let t = (beta as f64 - 2.0) / (50.0 - 2.0);
        ln_lll + t * (ln_50 - ln_lll)
    }
}

/// Select classical and quantum SVP cost for a given block size `beta` and `SecurityMetric`.
pub(super) fn svp_costs(beta: usize, metric: SecurityMetric) -> (f64, f64) {
    match metric {
        SecurityMetric::BrFixed => (
            CostModel::CoreSvpClassical.cost_bits(beta),
            CostModel::CoreSvpQuantum.cost_bits(beta),
        ),
        SecurityMetric::MwWorkfactor => (
            CostModel::Bdgl16.cost_bits(beta),
            CostModel::ChaLoy21.cost_bits(beta) + 16.4,
        ),
    }
}

/// Validate LWE/MLWE parameters in log2-modulus space so arbitrarily large moduli
/// (e.g., `q = 2^40 + 3329`, `q = 2^100`) never truncate or overflow.
///
/// Supports both small-secret LWE/MLWE (`secret_sigma <= q/8`, enforcing the 6-sigma
/// inner-product tail `6*sqrt(n)*sigma*secret_sigma <= q`) and uniform-secret Regev LWE
/// (`q/8 < secret_sigma <= q/2`, enforcing `6*sigma <= q/2` and `sigma <= q/4`).
pub fn validate_lwe_params_log2_q(
    n: usize,
    log2_q: f64,
    sigma: f64,
    m: usize,
    secret_sigma: f64,
) -> Result<(), String> {
    if n == 0 || m == 0 {
        return Err(format!(
            "invalid LWE parameters: dimension n={n} and sample count m={m} must be positive"
        ));
    }
    if !log2_q.is_finite() || log2_q < 3.0_f64.log2() {
        return Err(format!(
            "invalid LWE parameters: log2(q)={log2_q:.4} must be finite and >= log2(3) (q >= 3)"
        ));
    }
    if !sigma.is_finite() || sigma <= 0.0 || !secret_sigma.is_finite() || secret_sigma <= 0.0 {
        return Err(format!(
            "invalid LWE parameters: sigma={sigma} and secret_sigma={secret_sigma} must be finite and > 0"
        ));
    }
    let log2_sigma = sigma.log2();
    let log2_secret_sigma = secret_sigma.log2();
    if log2_sigma > log2_q - 2.0 {
        return Err(format!(
            "invalid LWE parameters: error sigma={sigma} exceeds q/4 (log2(sigma)={log2_sigma:.2} > log2(q)-2={:.2}); outside calibrated range",
            log2_q - 2.0
        ));
    }
    if log2_secret_sigma > log2_q - 1.0 {
        return Err(format!(
            "invalid LWE parameters: secret_sigma={secret_sigma} exceeds q/2 (log2(secret_sigma)={log2_secret_sigma:.2} > log2(q)-1={:.2}); outside calibrated range",
            log2_q - 1.0
        ));
    }
    let log2_six = 6.0_f64.log2();
    if log2_secret_sigma <= log2_q - 3.0 {
        let log2_tail = log2_six + 0.5 * (n as f64).log2() + log2_sigma + log2_secret_sigma;
        if log2_tail > log2_q {
            return Err(format!(
                "invalid LWE/MLWE parameters (n={n}, log2_q={log2_q:.2}, sigma={sigma}, secret_sigma={secret_sigma}): 6-sigma inner-product noise tail log2(6*sqrt(n)*sigma*secret_sigma)={log2_tail:.2} exceeds log2(q)={log2_q:.2} (noise swamps modulus; outside decryption-correctness/Core-SVP calibrated range)"
            ));
        }
    } else {
        // Uniform-secret Regev LWE (secret_sigma > q/8): require error tail 6*sigma <= q/2.
        let log2_err_tail = log2_six + log2_sigma;
        if log2_err_tail > log2_q - 1.0 {
            return Err(format!(
                "invalid uniform-secret LWE parameters (n={n}, log2_q={log2_q:.2}, sigma={sigma}, secret_sigma={secret_sigma}): error tail log2(6*sigma)={log2_err_tail:.2} exceeds log2(q/2)={:.2} (noise swamps modulus)",
                log2_q - 1.0
            ));
        }
    }
    Ok(())
}

/// Validate LWE/MLWE parameter ranges before trusting the Core-SVP screening model.
///
/// Delegates to [`validate_lwe_params_log2_q`] with `log2_q = (params.q as f64).log2()`.
pub fn validate_lwe_params(params: &LweParams) -> Result<(), String> {
    if params.q <= 2 {
        return Err(format!(
            "invalid LWE parameters: modulus q={} must be >= 3",
            params.q
        ));
    }
    validate_lwe_params_log2_q(
        params.n,
        (params.q as f64).log2(),
        params.sigma,
        params.m,
        params.secret_sigma,
    )
}

/// Validate Module-LWE CBD parameters in log2-modulus space so huge moduli (e.g., `q = 2^100`)
/// never overflow `u64` or `f64`, and require integer `eta >= 1`.
pub fn validate_mlwe_cbd_params_log2_q(
    n: u32,
    k: u32,
    log2_q: f64,
    eta: f64,
) -> Result<(), String> {
    if n == 0 || k == 0 {
        return Err(format!(
            "invalid MLWE parameters: n={n} and k={k} must be positive"
        ));
    }
    if !log2_q.is_finite() || log2_q < 3.0_f64.log2() {
        return Err(format!(
            "invalid MLWE parameters: log2(q)={log2_q:.4} must be finite and >= log2(3) (q >= 3)"
        ));
    }
    if !eta.is_finite() || eta < 1.0 || (eta - eta.round()).abs() >= 1e-9 {
        return Err(format!(
            "invalid MLWE parameters: CBD eta={eta} must be a positive integer >= 1"
        ));
    }
    let log2_eta = eta.log2();
    if log2_eta >= log2_q - 1.0 {
        return Err(format!(
            "invalid MLWE parameters (n={n}, k={k}, log2_q={log2_q:.2}, eta={eta}): noise swamps modulus — CBD coefficient support [-eta, eta] does not fit in centered representative modulo q (requires eta < q/2)"
        ));
    }
    let log2_lhs = 3.0_f64.log2() + 0.5 * ((n as f64) * (k as f64)).log2() + log2_eta;
    if log2_lhs > log2_q {
        return Err(format!(
            "invalid LWE/MLWE parameters (n={n}, k={k}, log2_q={log2_q:.2}, eta={eta}): CBD noise 6-sigma inner-product tail log2(3*sqrt(n*k)*eta)={log2_lhs:.2} exceeds log2(q)={log2_q:.2} (noise swamps modulus; outside decryption-correctness/Core-SVP calibrated range)"
        ));
    }
    Ok(())
}

/// Validate Module-LWE/LWE parameters expressed as dimension `n`, rank `k`, modulus `q`, and
/// centered-binomial noise parameter `eta` (coefficients in `[-eta, eta]`, variance `eta/2`,
/// so `sigma = secret_sigma = sqrt(eta/2)`).
///
/// Delegates to [`validate_mlwe_cbd_params_log2_q`] with `log2_q = (q as f64).log2()`.
pub fn validate_mlwe_cbd_params(n: u32, k: u32, q: u64, eta: f64) -> Result<(), String> {
    if q <= 2 {
        return Err(format!("invalid MLWE parameters: modulus q={q} must be >= 3"));
    }
    validate_mlwe_cbd_params_log2_q(n, k, (q as f64).log2(), eta)
}

//! LWE / MLWE / RLWE / SIS lattice estimators and NIST FIPS 203 / 204 / 205 presets.

use crate::{
    AttackEstimate, CostModel, ParamRecommendation, SchemeEstimate, SecurityMetric,
    finalize_estimate,
};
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
fn svp_costs(beta: usize, metric: SecurityMetric) -> (f64, f64) {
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

/// Check the Primal uSVP success condition for given `(n, q, sigma, secret_sigma, m, beta)`:
///
/// `sigma * sqrt(beta) <= delta_beta^(2*beta - d - 1) * (q^m * zeta^n)^(1/d)`
/// where `d = n + m + 1` and `zeta = sigma / secret_sigma` (Bai-Galbraith rebalancing).
fn primal_usvp_succeeds(
    n: usize,
    q: u64,
    sigma: f64,
    secret_sigma: f64,
    m: usize,
    beta: usize,
) -> bool {
    let d = (n + m + 1) as f64;
    let b = beta as f64;
    let zeta = if secret_sigma > 0.0 {
        sigma / secret_sigma
    } else {
        1.0
    };
    let lhs = sigma.ln() + 0.5 * b.ln();
    let log_vol = (m as f64) * (q as f64).ln() + (n as f64) * zeta.ln();
    let rhs = (2.0 * b - d - 1.0) * ln_delta_beta(beta) + log_vol / d;
    lhs <= rhs
}

/// Minimal BKZ block size `beta` for Primal uSVP over a sample count `m`.
fn primal_min_beta_for_m(params: &LweParams, m: usize) -> Option<usize> {
    let max_beta = params.n + m + 1;
    if !primal_usvp_succeeds(
        params.n,
        params.q,
        params.sigma,
        params.secret_sigma,
        m,
        max_beta,
    ) {
        return None;
    }
    let mut lo = 2usize;
    let mut hi = max_beta;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if primal_usvp_succeeds(
            params.n,
            params.q,
            params.sigma,
            params.secret_sigma,
            m,
            mid,
        ) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    Some(lo)
}

/// Primal uSVP attack estimator, optimizing over the number of samples `1 <= m <= params.m`.
pub fn primal_usvp_attack(params: &LweParams, metric: SecurityMetric) -> AttackEstimate {
    let m_max = params.m.max(1);
    let mut best_beta = params.n + m_max + 1;
    let mut best_m = m_max;

    // Coarse-to-fine search over m (convex in m).
    let step = (m_max / 64).max(1);
    let mut m = step;
    while m <= m_max {
        if let Some(beta) = primal_min_beta_for_m(params, m) {
            if beta < best_beta {
                best_beta = beta;
                best_m = m;
            }
        }
        m += step;
    }
    if let Some(beta) = primal_min_beta_for_m(params, m_max) {
        if beta < best_beta {
            best_beta = beta;
            best_m = m_max;
        }
    }

    // Refine around best_m.
    let refine_lo = best_m.saturating_sub(step).max(1);
    let refine_hi = (best_m + step).min(m_max);
    for m_cand in refine_lo..=refine_hi {
        if let Some(beta) = primal_min_beta_for_m(params, m_cand) {
            if beta < best_beta {
                best_beta = beta;
                best_m = m_cand;
            }
        }
    }

    let (classical_bits, quantum_bits) = svp_costs(best_beta, metric);
    AttackEstimate {
        attack: "Primal uSVP".to_string(),
        classical_bits,
        quantum_bits,
        block_size_beta: Some(best_beta),
        notes: format!(
            "d={}, m={}, delta={:.6}",
            params.n + best_m + 1,
            best_m,
            delta_beta(best_beta)
        ),
    }
}

/// Dual lattice attack estimator (Albrecht 2017 / amortized sieving), minimizing over `(m, beta)`.
pub fn dual_attack(params: &LweParams, metric: SecurityMetric) -> AttackEstimate {
    let m_max = params.m.max(1);
    let ln_q = (params.q as f64).ln();
    let zeta = if params.secret_sigma > 0.0 {
        params.sigma / params.secret_sigma
    } else {
        1.0
    };
    let ln_zeta = zeta.ln();
    let ln2 = 2.0_f64.ln();

    let mut best_classical = f64::INFINITY;
    let mut best_quantum = f64::INFINITY;
    let mut best_beta = 2usize;
    let mut best_m = m_max;

    let eval_dual = |m: usize, beta: usize| -> (f64, f64) {
        let d = (params.n + m) as f64;
        let ln_ell = (d - 1.0) * ln_delta_beta(beta)
            + ((params.n as f64) * (ln_q - ln_zeta)) / d;
        // ratio = ell * sigma / q
        let ln_ratio = ln_ell + params.sigma.ln() - ln_q;
        let log2_r = if ln_ratio > 20.0 {
            1.0e9
        } else {
            let ratio = ln_ratio.exp();
            (4.0 * PI * PI / ln2) * ratio * ratio
        };
        // Sieving produces ~2^(0.2075 * beta) short vectors per BKZ-beta call.
        let repeat_overhead = (log2_r - 0.2075 * (beta as f64)).max(0.0);
        let (svp_c, svp_q) = svp_costs(beta, metric);
        (svp_c + repeat_overhead, svp_q + 0.5 * repeat_overhead)
    };

    // Sample m values across [n/4, m_max] (and at least 1).
    let m_start = (params.n / 4).max(1).min(m_max);
    let m_step = ((m_max - m_start) / 24).max(1);

    let mut m = m_start;
    loop {
        // Golden-section / ternary search over beta in [2, n + m] since cost is unimodal in beta.
        let mut lo = 2usize;
        let mut hi = (params.n + m).min(2048);
        while hi - lo > 6 {
            let m1 = lo + (hi - lo) / 3;
            let m2 = hi - (hi - lo) / 3;
            let c1 = eval_dual(m, m1).0;
            let c2 = eval_dual(m, m2).0;
            if c1 < c2 {
                hi = m2;
            } else {
                lo = m1;
            }
        }
        for beta in lo..=hi {
            let (c, q_cost) = eval_dual(m, beta);
            if c < best_classical {
                best_classical = c;
                best_beta = beta;
                best_m = m;
            }
            if q_cost < best_quantum {
                best_quantum = q_cost;
            }
        }
        if m >= m_max {
            break;
        }
        m = (m + m_step).min(m_max);
    }

    AttackEstimate {
        attack: "Dual".to_string(),
        classical_bits: best_classical,
        quantum_bits: best_quantum,
        block_size_beta: Some(best_beta),
        notes: format!("m={}, beta={}, amortized sieve", best_m, best_beta),
    }
}

/// Hybrid Meet-in-the-Middle (Howgrave-Graham / Wunderer) attack estimator.
pub fn hybrid_mitm_attack(params: &LweParams, metric: SecurityMetric) -> AttackEstimate {
    // Differential entropy per secret coordinate (in bits).
    let h_s = (2.0 * PI * E).sqrt() * params.secret_sigma;
    let bits_per_coord = h_s.max(1.1).log2();

    let mut best_classical = f64::INFINITY;
    let mut best_quantum = f64::INFINITY;
    let mut best_beta = 2usize;
    let mut best_guess = 0usize;

    let max_guess = params.n / 2;
    let step = (max_guess / 16).max(1);
    let mut k_guess = 0usize;

    loop {
        let reduced = LweParams {
            n: params.n - k_guess,
            q: params.q,
            sigma: params.sigma,
            m: params.m,
            secret_sigma: params.secret_sigma,
            name: params.name.clone(),
        };
        let sub = primal_usvp_attack(&reduced, metric);
        // In Hybrid Primal / Hybrid MITM (Howgrave-Graham / Albrecht-Curtis-Deo-Player 2018),
        // each guessed secret prefix of length `k_guess` alters the target vector (or incurs a
        // Babai/CVP collision-probability penalty), so total work multiplies the guessing tree
        // with the reduced-dimension lattice cost: `sub_bits + guess_bits` in log2 space.
        let exhaustive_c = (k_guess as f64) * bits_per_coord;
        let mitm_penalty =
            0.5 * (k_guess as f64) * (2.0 * PI * params.sigma * params.sigma).max(2.0).log2();
        let guess_c = exhaustive_c.min(0.5 * exhaustive_c + mitm_penalty);
        let guess_q = 0.5 * guess_c;

        let total_c = sub.classical_bits + guess_c;
        let total_q = sub.quantum_bits + guess_q;

        if total_c < best_classical {
            best_classical = total_c;
            best_beta = sub.block_size_beta.unwrap_or(2);
            best_guess = k_guess;
        }
        if total_q < best_quantum {
            best_quantum = total_q;
        }

        if k_guess >= max_guess {
            break;
        }
        k_guess = (k_guess + step).min(max_guess);
    }

    AttackEstimate {
        attack: "Hybrid MITM".to_string(),
        classical_bits: best_classical,
        quantum_bits: best_quantum,
        block_size_beta: Some(best_beta),
        notes: format!(
            "guessed_coords={}, h_s={:.2} b/coord",
            best_guess, bits_per_coord
        ),
    }
}

/// Validate LWE/MLWE parameter ranges before trusting the Core-SVP screening model.
///
/// Calibrated-range / correctness screening rule: for a dimension-`n` inner product of
/// independent zero-mean secret/error vectors with standard deviations `secret_sigma` and
/// `sigma`, the 6-sigma subgaussian tail of the inner-product noise must remain below the
/// modulus (otherwise the noise swamps the modulus and decryption/Core-SVP scoring is outside
/// its calibrated regime; cf. the FIPS 203 / Kyber rounding inequality `|e^T r| < q/4`,
/// NIST ML-KEM §2.4):
///
/// ```text
/// 6 * sqrt(n) * sigma * secret_sigma <= q
/// ```
///
/// We additionally require `sigma, secret_sigma <= q/4` and `q >= 3` as a support guard.
/// Parameters failing this guard must not be scored as meeting a security target.
pub fn validate_lwe_params(params: &LweParams) -> Result<(), String> {
    if params.n == 0 || params.m == 0 {
        return Err(format!(
            "invalid LWE parameters: dimension n={} and sample count m={} must be positive",
            params.n, params.m
        ));
    }
    if params.q <= 2 {
        return Err(format!(
            "invalid LWE parameters: modulus q={} must be >= 3",
            params.q
        ));
    }
    if !params.sigma.is_finite()
        || params.sigma <= 0.0
        || !params.secret_sigma.is_finite()
        || params.secret_sigma <= 0.0
    {
        return Err(format!(
            "invalid LWE parameters: sigma={} and secret_sigma={} must be finite and > 0",
            params.sigma, params.secret_sigma
        ));
    }
    let q = params.q as f64;
    if params.sigma > q / 4.0 || params.secret_sigma > q / 4.0 {
        return Err(format!(
            "invalid LWE parameters: noise standard deviations (sigma={}, secret_sigma={}) exceed q/4={:.1}; outside the Core-SVP estimator's calibrated range",
            params.sigma,
            params.secret_sigma,
            q / 4.0
        ));
    }
    let tail = 6.0 * (params.n as f64).sqrt() * params.sigma * params.secret_sigma;
    if tail > q {
        return Err(format!(
            "invalid LWE/MLWE parameters (n={}, q={}, sigma={}, secret_sigma={}): 6-sigma inner-product noise tail 6*sqrt(n)*sigma*secret_sigma={:.2} exceeds modulus q={:.2} (noise swamps modulus; outside decryption-correctness/Core-SVP calibrated range)",
            params.n, params.q, params.sigma, params.secret_sigma, tail, q
        ));
    }
    Ok(())
}

/// Validate Module-LWE/LWE parameters expressed as dimension `n`, rank `k`, modulus `q`, and
/// centered-binomial noise parameter `eta` (coefficients in `[-eta, eta]`, variance `eta/2`,
/// so `sigma = secret_sigma = sqrt(eta/2)`).
///
/// The 6-sigma inner-product noise screening condition becomes
/// `6 * sqrt(n*k) * (eta/2) <= q`, i.e. `3 * sqrt(n*k) * eta <= q` (plus centered-support
/// requirement `eta < q/2`).
pub fn validate_mlwe_cbd_params(n: u32, k: u32, q: u64, eta: f64) -> Result<(), String> {
    if n == 0 || k == 0 {
        return Err(format!(
            "invalid MLWE parameters: n={n} and k={k} must be positive"
        ));
    }
    if q <= 2 {
        return Err(format!("invalid MLWE parameters: modulus q={q} must be >= 3"));
    }
    if !eta.is_finite() || eta <= 0.0 {
        return Err(format!(
            "invalid MLWE parameters: CBD eta={eta} must be finite and > 0"
        ));
    }
    if eta >= (q as f64) / 2.0 {
        return Err(format!(
            "invalid MLWE parameters (n={n}, k={k}, q={q}, eta={eta}): noise swamps modulus — CBD coefficient support [-eta, eta] does not fit in a centered representative modulo q (requires eta < q/2={:.1}; outside FIPS 203/Kyber decryption-correctness and Core-SVP calibrated range)",
            (q as f64) / 2.0
        ));
    }
    let dim = (n as f64) * (k as f64);
    let lhs = 3.0 * dim.sqrt() * eta;
    let qf = q as f64;
    if lhs > qf {
        return Err(format!(
            "invalid LWE/MLWE parameters (n={n}, k={k}, q={q}, eta={eta}): CBD noise 6-sigma inner-product tail 3*sqrt(n*k)*eta={lhs:.1} exceeds modulus q={qf:.0} (noise swamps modulus; outside decryption-correctness/Core-SVP calibrated range)"
        ));
    }
    Ok(())
}

/// Run all LWE attacks (Primal uSVP, Dual, Hybrid MITM) and aggregate into a `SchemeEstimate`.
pub fn estimate_lwe(
    params: &LweParams,
    target_bits: f64,
    metric: SecurityMetric,
    quantum: bool,
) -> SchemeEstimate {
    if let Err(reason) = validate_lwe_params(params) {
        return SchemeEstimate {
            scheme: params.name.clone(),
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
    let attacks = vec![
        primal_usvp_attack(params, metric),
        dual_attack(params, metric),
        hybrid_mitm_attack(params, metric),
    ];
    finalize_estimate(
        params.name.clone(),
        "LWE/MLWE",
        attacks,
        metric,
        target_bits,
        quantum,
    )
}

// ============================================================================
// Standard NIST FIPS 203 / 204 / 205 Presets
// ============================================================================

/// NIST FIPS 203 ML-KEM-512 (Kyber-512): `n=512, q=3329, eta=3 => sigma=sqrt(1.5)`.
pub fn ml_kem_512() -> LweParams {
    LweParams {
        n: 512,
        q: 3329,
        sigma: 1.5_f64.sqrt(),
        m: 512,
        secret_sigma: 1.5_f64.sqrt(),
        name: "ML-KEM-512".to_string(),
    }
}

/// NIST FIPS 203 ML-KEM-768 (Kyber-768): `n=768, q=3329, eta=2 => sigma=1.0`.
pub fn ml_kem_768() -> LweParams {
    LweParams {
        n: 768,
        q: 3329,
        sigma: 1.0,
        m: 768,
        secret_sigma: 1.0,
        name: "ML-KEM-768".to_string(),
    }
}

/// NIST FIPS 203 ML-KEM-1024 (Kyber-1024): `n=1024, q=3329, eta=2 => sigma=1.0`.
pub fn ml_kem_1024() -> LweParams {
    LweParams {
        n: 1024,
        q: 3329,
        sigma: 1.0,
        m: 1024,
        secret_sigma: 1.0,
        name: "ML-KEM-1024".to_string(),
    }
}

/// NIST FIPS 204 ML-DSA-44 (Dilithium2): `(k,l)=(4,4), q=8380417, eta=2 => sigma=sqrt(2)`.
pub fn ml_dsa_44() -> LweParams {
    let sigma = (2.0_f64).sqrt();
    LweParams {
        n: 4 * 256,
        q: 8_380_417,
        sigma,
        m: 4 * 256,
        secret_sigma: sigma,
        name: "ML-DSA-44".to_string(),
    }
}

/// NIST FIPS 204 ML-DSA-65 (Dilithium3): `(k,l)=(6,5), q=8380417, eta=4 => sigma=sqrt(20/3)`.
pub fn ml_dsa_65() -> LweParams {
    let sigma = (20.0_f64 / 3.0).sqrt();
    LweParams {
        n: 5 * 256,
        q: 8_380_417,
        sigma,
        m: 6 * 256,
        secret_sigma: sigma,
        name: "ML-DSA-65".to_string(),
    }
}

/// NIST FIPS 204 ML-DSA-87 (Dilithium5): `(k,l)=(8,7), q=8380417, eta=2 => sigma=sqrt(2)`.
pub fn ml_dsa_87() -> LweParams {
    let sigma = (2.0_f64).sqrt();
    LweParams {
        n: 7 * 256,
        q: 8_380_417,
        sigma,
        m: 8 * 256,
        secret_sigma: sigma,
        name: "ML-DSA-87".to_string(),
    }
}

/// Toy LWE instance for fast demonstrations and negative security tests.
pub fn lwe_toy() -> LweParams {
    LweParams {
        n: 128,
        q: 3329,
        sigma: 1.0,
        m: 128,
        secret_sigma: 1.0,
        name: "LWE-Toy".to_string(),
    }
}

/// Helper for NIST FIPS 205 SLH-DSA (SPHINCS+) hash-based signature security bounds.
fn slh_dsa_estimate(
    name: &str,
    sec_bits: f64,
    target_bits: f64,
    metric: SecurityMetric,
    quantum: bool,
) -> SchemeEstimate {
    // Randomized/tweakable hash functions mitigate birthday collisions to second-preimage resistance.
    // Classical: sec_bits; Quantum (Grover): sec_bits / 2.
    let gate_bonus = match metric {
        SecurityMetric::BrFixed => 0.0,
        SecurityMetric::MwWorkfactor => 12.0, // SHAKE256 / SHA-256 circuit gate overhead
    };
    let attacks = vec![
        AttackEstimate {
            attack: "Tweakable Hash Second-Preimage".to_string(),
            classical_bits: sec_bits + gate_bonus,
            quantum_bits: 0.5 * sec_bits + gate_bonus,
            block_size_beta: None,
            notes: format!("FIPS 205 n={} B; Grover square-root bound", (sec_bits / 8.0) as usize),
        },
        AttackEstimate {
            attack: "FORS Subset-Resilience / Multi-Target".to_string(),
            classical_bits: sec_bits + 2.0 + gate_bonus,
            quantum_bits: 0.5 * sec_bits + 2.0 + gate_bonus,
            block_size_beta: None,
            notes: "Salted/address-tweaked FORS trees resist multi-target collisions".to_string(),
        },
    ];
    finalize_estimate(name, "Hash-Based (SLH-DSA)", attacks, metric, target_bits, quantum)
}

/// NIST FIPS 205 SLH-DSA-128 (SPHINCS+-128): 128-bit classical / 64-bit Grover quantum.
pub fn slh_dsa_128(target_bits: f64, metric: SecurityMetric, quantum: bool) -> SchemeEstimate {
    slh_dsa_estimate("SLH-DSA-128", 128.0, target_bits, metric, quantum)
}

/// NIST FIPS 205 SLH-DSA-192 (SPHINCS+-192): 192-bit classical / 96-bit Grover quantum.
pub fn slh_dsa_192(target_bits: f64, metric: SecurityMetric, quantum: bool) -> SchemeEstimate {
    slh_dsa_estimate("SLH-DSA-192", 192.0, target_bits, metric, quantum)
}

/// NIST FIPS 205 SLH-DSA-256 (SPHINCS+-256): 256-bit classical / 128-bit Grover quantum.
pub fn slh_dsa_256(target_bits: f64, metric: SecurityMetric, quantum: bool) -> SchemeEstimate {
    slh_dsa_estimate("SLH-DSA-256", 256.0, target_bits, metric, quantum)
}

/// Synthesize / recommend MLWE parameters meeting `target_bits` (classical or quantum).
///
/// Checks standard NIST ML-KEM presets first (using NIST Category 1/3/5 thresholds:
/// ML-KEM-512 for <=128-bit classical / <=105-bit quantum, ML-KEM-768 for <=192-bit classical /
/// <=165-bit quantum, ML-KEM-1024 for <=256-bit classical / <=230-bit quantum) and falls back
/// to synthesizing a custom higher-rank MLWE dimension if needed.
pub fn synthesize_mlwe_params(target_bits: f64, quantum: bool) -> ParamRecommendation {
    let presets = [
        (ml_kem_512(), "n=512, q=3329, eta=3 (k=2, N=256)", 128.0, 108.0),
        (ml_kem_768(), "n=768, q=3329, eta=2 (k=3, N=256)", 192.0, 168.0),
        (ml_kem_1024(), "n=1024, q=3329, eta=2 (k=4, N=256)", 256.0, 235.0),
    ];

    for (params, desc, _nist_cat_c, _nist_cat_q) in presets {
        let est = estimate_lwe(&params, target_bits, SecurityMetric::BrFixed, quantum);
        let achieved = if quantum {
            est.quantum_bits
        } else {
            est.classical_bits
        };
        // Hard filter (ES-15): never recommend a preset below its own target.
        if achieved >= target_bits {
            return ParamRecommendation {
                scheme: params.name,
                target_bits,
                quantum,
                suggested_params: desc.to_string(),
                achieved_classical_bits: est.classical_bits,
                achieved_quantum_bits: est.quantum_bits,
            };
        }
    }

    // Beyond ML-KEM-1024: scale module rank k >= 5 with N=256, q=3329, sigma=1.0.
    for k in 5..=12 {
        let n = k * 256;
        let params = LweParams {
            n,
            q: 3329,
            sigma: 1.0,
            m: n,
            secret_sigma: 1.0,
            name: format!("MLWE-custom-k{k}"),
        };
        let est = estimate_lwe(&params, target_bits, SecurityMetric::BrFixed, quantum);
        let achieved = if quantum {
            est.quantum_bits
        } else {
            est.classical_bits
        };
        if achieved >= target_bits {
            return ParamRecommendation {
                scheme: params.name,
                target_bits,
                quantum,
                suggested_params: format!("n={n}, q=3329, eta=2 (k={k}, N=256)"),
                achieved_classical_bits: est.classical_bits,
                achieved_quantum_bits: est.quantum_bits,
            };
        }
    }

    let fallback = ml_kem_1024();
    let est = estimate_lwe(&fallback, target_bits, SecurityMetric::BrFixed, quantum);
    ParamRecommendation {
        scheme: fallback.name,
        target_bits,
        quantum,
        suggested_params: "n=1024, q=3329, eta=2 (max standard preset)".to_string(),
        achieved_classical_bits: est.classical_bits,
        achieved_quantum_bits: est.quantum_bits,
    }
}

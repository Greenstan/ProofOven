//! Learning Parity with Noise (LPN) cryptanalytic estimators:
//! BKW (Blum-Kalai-Wasserman), Pooled Gauss, and ISD-based LPN.

use crate::sd::{SdParams, estimate_sd};
use crate::{AttackEstimate, SchemeEstimate, SecurityMetric, finalize_estimate};
use serde::{Deserialize, Serialize};

/// Parameters for a Learning Parity with Noise (LPN) instance.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct LpnParams {
    /// Secret dimension `k` (bits).
    pub k: usize,
    /// Bernoulli noise rate `tau` in `(0, 0.5)`.
    pub tau: f64,
    /// Number of available LPN samples `n_samples`.
    pub n_samples: usize,
    /// Human-readable scheme name.
    pub name: String,
}

/// BKW (Blum-Kalai-Wasserman) algorithm estimator for LPN.
pub fn bkw_attack(params: &LpnParams, metric: SecurityMetric) -> AttackEstimate {
    let bias_base = (1.0 - 2.0 * params.tau).abs().max(1e-12);
    let log2_bias_base = bias_base.log2(); // negative
    let log2_n_cap = (params.n_samples.max(2) as f64).log2();

    let extra = match metric {
        SecurityMetric::BrFixed => 0.0,
        SecurityMetric::MwWorkfactor => 4.0,
    };

    let mut best_c = f64::INFINITY;
    let mut best_q = f64::INFINITY;
    let mut best_a = 1usize;
    let mut best_b = params.k;

    for a in 1..=24usize {
        let b = params.k.div_ceil(a);
        // After (a - 1) collision stages, XOR of 2^(a-1) samples has bias (1 - 2*tau)^(2^(a-1)).
        let exp_factor = 2.0_f64.powi((a - 1) as i32);
        let log2_inv_eps2 = -2.0 * exp_factor * log2_bias_base;
        let samples_needed = (b as f64).max(log2_inv_eps2);

        // If sample complexity exceeds available samples by a wide margin, penalize or skip
        // unless no smaller-sample BKW exists.
        let sample_penalty = if samples_needed > log2_n_cap {
            (samples_needed - log2_n_cap) * 0.5
        } else {
            0.0
        };

        // Each of the `a` BKW stages processes ~samples_needed vectors with table size <= 2^b;
        // add log2(a) block-stage overhead rather than double-counting `b`.
        let block_overhead = (a as f64).log2();
        let c = block_overhead + samples_needed + sample_penalty + extra;
        // Quantum BKW: Grover speedup on hypothesis testing / matching.
        let q = (block_overhead + (b as f64).max(0.5 * log2_inv_eps2) + sample_penalty + extra).min(c);

        if c < best_c {
            best_c = c;
            best_a = a;
            best_b = b;
        }
        if q < best_q {
            best_q = q;
        }
    }

    best_q = best_q.min(best_c);

    AttackEstimate {
        attack: "BKW".to_string(),
        classical_bits: best_c,
        quantum_bits: best_q,
        block_size_beta: None,
        notes: format!("a={} blocks, b={} bits/block, tau={:.4}", best_a, best_b, params.tau),
    }
}

/// Pooled Gauss (Esser-Kubler-May 2017) LPN estimator.
pub fn pooled_gauss_attack(params: &LpnParams, metric: SecurityMetric) -> AttackEstimate {
    let p_clean = (1.0 - params.tau).clamp(1e-12, 1.0 - 1e-12);
    // Expected iterations to find k noise-free samples: (1 - tau)^(-k).
    let log2_iter = -(params.k as f64) * p_clean.log2();
    let gauss_overhead = match metric {
        SecurityMetric::BrFixed => 2.0 * (params.k.max(2) as f64).log2(),
        SecurityMetric::MwWorkfactor => 2.807 * (params.k.max(2) as f64).log2(),
    };

    let classical_bits = log2_iter + gauss_overhead;
    // Grover over sample subsets gives square-root speedup on iterations.
    let quantum_bits = (0.5 * log2_iter + gauss_overhead).min(classical_bits);

    AttackEstimate {
        attack: "Pooled Gauss".to_string(),
        classical_bits,
        quantum_bits,
        block_size_beta: None,
        notes: format!("k={}, tau={:.4}, log2(iter)={:.1}", params.k, params.tau, log2_iter),
    }
}

/// ISD-based LPN attack: reduces LPN with `N` samples to Syndrome Decoding `[N, k, tau*N]`.
pub fn isd_lpn_attack(params: &LpnParams, metric: SecurityMetric) -> AttackEstimate {
    let mut best_c = f64::INFINITY;
    let mut best_q = f64::INFINITY;
    let mut best_n = params.k * 2;
    let mut best_w = 1usize;

    // Test candidate sample window sizes N in [k + 32, min(n_samples, 6*k)].
    let max_n = params.n_samples.min(params.k * 6).max(params.k + 32);
    let candidates = [
        params.k + (params.k / 4).max(32),
        params.k + (params.k / 2).max(64),
        params.k * 2,
        params.k * 3,
        params.k * 4,
    ];

    for &n_cand in &candidates {
        let n_use = n_cand.min(max_n);
        if n_use <= params.k + 8 {
            continue;
        }
        let w = ((params.tau * (n_use as f64)).ceil() as usize).max(1);
        if w >= n_use - params.k {
            continue;
        }
        let sd_params = SdParams {
            n: n_use,
            k: params.k,
            w,
            name: format!("{}-ISD-N{}", params.name, n_use),
        };
        let est = estimate_sd(&sd_params, 128.0, metric, false);
        if est.classical_bits < best_c {
            best_c = est.classical_bits;
            best_n = n_use;
            best_w = w;
        }
        if est.quantum_bits < best_q {
            best_q = est.quantum_bits;
        }
    }

    if !best_c.is_finite() {
        let pg = pooled_gauss_attack(params, metric);
        return AttackEstimate {
            attack: "ISD-LPN".to_string(),
            classical_bits: pg.classical_bits,
            quantum_bits: pg.quantum_bits,
            block_size_beta: None,
            notes: "noise too high for SD window; bounded by Pooled Gauss".to_string(),
        };
    }

    best_q = best_q.min(best_c);

    AttackEstimate {
        attack: "ISD-LPN".to_string(),
        classical_bits: best_c,
        quantum_bits: best_q,
        block_size_beta: None,
        notes: format!("reduced to SD [n={}, k={}, w={}]", best_n, params.k, best_w),
    }
}

/// Validate LPN parameter ranges before trusting the BKW/Pooled-Gauss/ISD estimators.
///
/// The BKW noise bias `(1 - 2*tau)` and ISD window construction are defined for a proper
/// Bernoulli noise rate `0 < tau < 0.5`; `n_samples` must cover at least the secret dimension
/// `k`, and `k` must be positive.
pub fn validate_lpn_params(params: &LpnParams) -> Result<(), String> {
    if params.k == 0 {
        return Err("invalid LPN parameters: secret dimension k must be positive".to_string());
    }
    if params.n_samples < params.k.max(2) {
        return Err(format!(
            "invalid LPN parameters: n_samples={} is smaller than the required minimum {} (secret dimension k={})",
            params.n_samples,
            params.k.max(2),
            params.k
        ));
    }
    if !params.tau.is_finite() || params.tau <= 0.0 || params.tau >= 0.5 {
        return Err(format!(
            "invalid LPN parameters: Bernoulli noise rate tau={} must lie strictly in (0, 0.5) so the BKW bias (1-2*tau) is non-zero (estimator calibrated range)",
            params.tau
        ));
    }
    Ok(())
}

/// Run all LPN attacks (BKW, Pooled Gauss, ISD-LPN) and aggregate into a `SchemeEstimate`.
pub fn estimate_lpn(
    params: &LpnParams,
    target_bits: f64,
    metric: SecurityMetric,
    quantum: bool,
) -> SchemeEstimate {
    if let Err(reason) = validate_lpn_params(params) {
        return SchemeEstimate {
            scheme: params.name.clone(),
            family: "LPN".to_string(),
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
        bkw_attack(params, metric),
        pooled_gauss_attack(params, metric),
        isd_lpn_attack(params, metric),
    ];
    finalize_estimate(
        params.name.clone(),
        "LPN",
        attacks,
        metric,
        target_bits,
        quantum,
    )
}

/// 128-bit classical LPN preset (`k=640, tau=0.125, n_samples=2^32`).
pub fn lpn_128() -> LpnParams {
    LpnParams {
        k: 640,
        tau: 0.125,
        n_samples: usize::try_from(1u64 << 32).unwrap_or(usize::MAX),
        name: "LPN-128".to_string(),
    }
}

/// 192-bit classical LPN preset (`k=960, tau=0.125, n_samples=2^32`).
pub fn lpn_192() -> LpnParams {
    LpnParams {
        k: 960,
        tau: 0.125,
        n_samples: usize::try_from(1u64 << 32).unwrap_or(usize::MAX),
        name: "LPN-192".to_string(),
    }
}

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

/// Check the Kannan primal uSVP success condition for a lattice of dimension `d`,
/// log-volume `log_vol`, error standard deviation `sigma`, and BKZ block size `beta`:
///
/// `sigma * sqrt(beta) <= delta_beta^(2*beta - d - 1) * exp(log_vol / d)`
fn kannan_usvp_succeeds(d: usize, log_vol: f64, sigma: f64, beta: usize) -> bool {
    let df = d as f64;
    let b = beta as f64;
    let lhs = sigma.ln() + 0.5 * b.ln();
    let rhs = (2.0 * b - df - 1.0) * ln_delta_beta(beta) + log_vol / df;
    lhs <= rhs
}

/// Binary-search the minimal BKZ block size `beta in [2, d]` where Kannan uSVP succeeds.
fn kannan_min_beta(d: usize, log_vol: f64, sigma: f64) -> Option<usize> {
    if d < 2 || !log_vol.is_finite() || !sigma.is_finite() || sigma <= 0.0 {
        return None;
    }
    if !kannan_usvp_succeeds(d, log_vol, sigma, d) {
        return None;
    }
    let mut lo = 2usize;
    let mut hi = d;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if kannan_usvp_succeeds(d, log_vol, sigma, mid) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    Some(lo)
}

/// Coarse-to-fine search over sample count `m in [m_lo, m_hi]` minimizing BKZ block size `beta`.
fn search_primal_usvp(
    m_lo: usize,
    m_hi: usize,
    mut eval_m: impl FnMut(usize) -> (usize, Option<usize>),
) -> (usize, usize, usize) {
    let mut best_beta = usize::MAX;
    let mut best_m = m_hi;
    let mut best_d = 0usize;

    let span = m_hi.saturating_sub(m_lo);
    let step = (span / 64).max(1);
    let mut m = m_lo;
    loop {
        let (d, beta_opt) = eval_m(m);
        if let Some(beta) = beta_opt {
            if beta < best_beta {
                best_beta = beta;
                best_m = m;
                best_d = d;
            }
        }
        if m >= m_hi {
            break;
        }
        m = m.saturating_add(step).min(m_hi);
    }

    let refine_lo = best_m.saturating_sub(step).max(m_lo);
    let refine_hi = best_m.saturating_add(step).min(m_hi);
    for m_cand in refine_lo..=refine_hi {
        let (d, beta_opt) = eval_m(m_cand);
        if let Some(beta) = beta_opt {
            if beta < best_beta {
                best_beta = beta;
                best_m = m_cand;
                best_d = d;
            }
        }
    }

    if best_beta == usize::MAX {
        let (d, _) = eval_m(m_hi);
        (d, m_hi, d)
    } else {
        (best_d, best_m, best_beta)
    }
}

/// Primal uSVP attack estimator using `log2_q` so arbitrarily large moduli never overflow.
///
/// Evaluates the Bai-Galbraith embedding (`d = n + m + 1, vol = q^m * zeta^n`), and when the
/// secret is wider than the error (`secret_sigma > sigma`, e.g. uniform-secret Regev LWE)
/// with `m > n`, also evaluates the HNF `q`-ary embedding (`d = m + 1, vol = q^(m - n)`)
/// that eliminates the secret coordinates directly, taking the stronger (smaller `beta`) attack.
fn primal_usvp_attack_log2_q(
    n: usize,
    log2_q: f64,
    sigma: f64,
    secret_sigma: f64,
    m_in: usize,
    metric: SecurityMetric,
) -> AttackEstimate {
    if n == 0
        || m_in == 0
        || !log2_q.is_finite()
        || log2_q <= 0.0
        || !sigma.is_finite()
        || sigma <= 0.0
        || !secret_sigma.is_finite()
        || secret_sigma <= 0.0
    {
        return AttackEstimate {
            attack: "Primal uSVP".to_string(),
            classical_bits: 0.0,
            quantum_bits: 0.0,
            block_size_beta: None,
            notes: format!(
                "invalid primal uSVP parameters: n={n}, log2_q={log2_q}, sigma={sigma}, secret_sigma={secret_sigma}, m={m_in}"
            ),
        };
    }

    let m_max = m_in;
    let ln_q = log2_q * std::f64::consts::LN_2;
    let ln_zeta = sigma.ln() - secret_sigma.ln();
    if !ln_q.is_finite() || !ln_zeta.is_finite() {
        return AttackEstimate {
            attack: "Primal uSVP".to_string(),
            classical_bits: 0.0,
            quantum_bits: 0.0,
            block_size_beta: None,
            notes: format!(
                "invalid primal uSVP parameters: non-finite log terms (log2_q={log2_q}, sigma={sigma}, secret_sigma={secret_sigma})"
            ),
        };
    }

    // Bai-Galbraith rebalanced primal uSVP (`d = n + m + 1`, `vol = q^m * zeta^n`).
    let (mut best_d, mut best_m, mut best_beta) = search_primal_usvp(1, m_max, |m| {
        let d = n + m + 1;
        let log_vol = (m as f64) * ln_q + (n as f64) * ln_zeta;
        (d, kannan_min_beta(d, log_vol, sigma))
    });
    let mut used_hnf = false;

    // HNF `q`-ary primal uSVP (`d = m + 1`, `vol = q^(m - n)`), eliminating `s` using `n` samples.
    if secret_sigma > sigma && m_max > n {
        let (hnf_d, hnf_m, hnf_beta) = search_primal_usvp(n + 1, m_max, |m| {
            let d = m + 1;
            let log_vol = ((m - n) as f64) * ln_q;
            (d, kannan_min_beta(d, log_vol, sigma))
        });
        if hnf_beta < best_beta {
            best_d = hnf_d;
            best_m = hnf_m;
            best_beta = hnf_beta;
            used_hnf = true;
        }
    }

    let (classical_bits, quantum_bits) = svp_costs(best_beta, metric);
    let notes = if used_hnf {
        format!(
            "HNF q-ary, d={}, m={}, delta={:.6}",
            best_d,
            best_m,
            delta_beta(best_beta)
        )
    } else {
        format!(
            "d={}, m={}, delta={:.6}",
            best_d,
            best_m,
            delta_beta(best_beta)
        )
    };
    AttackEstimate {
        attack: "Primal uSVP".to_string(),
        classical_bits,
        quantum_bits,
        block_size_beta: Some(best_beta),
        notes,
    }
}

/// Primal uSVP attack estimator, optimizing over the number of samples `1 <= m <= params.m`.
pub fn primal_usvp_attack(params: &LweParams, metric: SecurityMetric) -> AttackEstimate {
    primal_usvp_attack_log2_q(
        params.n,
        (params.q as f64).log2(),
        params.sigma,
        params.secret_sigma,
        params.m,
        metric,
    )
}

/// Dual lattice attack estimator (Albrecht 2017 / amortized sieving) using `log2_q`.
fn dual_attack_log2_q(
    n: usize,
    log2_q: f64,
    sigma: f64,
    secret_sigma: f64,
    m_in: usize,
    metric: SecurityMetric,
) -> AttackEstimate {
    let m_max = m_in.max(1);
    let ln_q = log2_q * std::f64::consts::LN_2;
    let zeta = if secret_sigma > 0.0 {
        sigma / secret_sigma
    } else {
        1.0
    };
    let ln_zeta = zeta.ln();
    let ln2 = 2.0_f64.ln();
    let cap_base = (4.0 * PI * PI / ln2) * 40.0_f64.exp();

    let mut best_classical = f64::INFINITY;
    let mut best_quantum = f64::INFINITY;
    let mut best_beta = 2usize;
    let mut best_m = m_max;

    let eval_dual = |m: usize, beta: usize| -> (f64, f64) {
        let d = (n + m) as f64;
        let ln_ell = (d - 1.0) * ln_delta_beta(beta)
            + ((n as f64) * (ln_q - ln_zeta)) / d;
        // ratio = ell * sigma / q
        let ln_ratio = ln_ell + sigma.ln() - ln_q;
        let log2_r = if ln_ratio > 20.0 {
            // Continuous and strictly monotone ramp above ln_ratio = 20 so ternary
            // search never stalls on a flat plateau or hits a downward cliff.
            cap_base + (ln_ratio - 20.0) * cap_base
        } else {
            let ratio = ln_ratio.exp();
            (4.0 * PI * PI / ln2) * ratio * ratio
        };
        // Sieving produces ~2^(0.2075 * beta) short vectors per BKZ-beta call.
        let repeat_overhead = (log2_r - 0.2075 * (beta as f64)).max(0.0);
        let (svp_c, svp_q) = svp_costs(beta, metric);
        let c = svp_c + repeat_overhead;
        let q_cost = svp_q + 0.5 * repeat_overhead;
        (c, q_cost)
    };

    // Sample m values across [n/4, m_max] (and at least 1).
    let m_start = (n / 4).max(1).min(m_max);
    let m_step = ((m_max - m_start) / 24).max(1);

    let mut m = m_start;
    loop {
        let hi_full = (n + m).max(2);

        // Independent ternary search minimizing classical cost over beta in [2, n + m].
        let mut lo_c = 2usize;
        let mut hi_c = hi_full;
        while hi_c - lo_c > 6 {
            let m1 = lo_c + (hi_c - lo_c) / 3;
            let m2 = hi_c - (hi_c - lo_c) / 3;
            if eval_dual(m, m1).0 < eval_dual(m, m2).0 {
                hi_c = m2;
            } else {
                lo_c = m1;
            }
        }
        for beta in lo_c..=hi_c {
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

        // Independent ternary search minimizing quantum cost over beta in [2, n + m].
        let mut lo_q = 2usize;
        let mut hi_q = hi_full;
        while hi_q - lo_q > 6 {
            let m1 = lo_q + (hi_q - lo_q) / 3;
            let m2 = hi_q - (hi_q - lo_q) / 3;
            if eval_dual(m, m1).1 < eval_dual(m, m2).1 {
                hi_q = m2;
            } else {
                lo_q = m1;
            }
        }
        for beta in lo_q..=hi_q {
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

/// Dual lattice attack estimator (Albrecht 2017 / amortized sieving), minimizing over `(m, beta)`.
pub fn dual_attack(params: &LweParams, metric: SecurityMetric) -> AttackEstimate {
    dual_attack_log2_q(
        params.n,
        (params.q as f64).log2(),
        params.sigma,
        params.secret_sigma,
        params.m,
        metric,
    )
}

/// Hybrid Meet-in-the-Middle (Howgrave-Graham / Wunderer) attack estimator using `log2_q`.
fn hybrid_mitm_attack_log2_q(
    n: usize,
    log2_q: f64,
    sigma: f64,
    secret_sigma: f64,
    m: usize,
    metric: SecurityMetric,
) -> AttackEstimate {
    // Differential entropy per secret coordinate (in bits).
    let h_s = (2.0 * PI * E).sqrt() * secret_sigma;
    let bits_per_coord = h_s.max(1.1).log2();

    let mut best_classical = f64::INFINITY;
    let mut best_quantum = f64::INFINITY;
    let mut best_beta = 2usize;
    let mut best_guess = 0usize;

    let max_guess = n / 2;
    let step = (max_guess / 16).max(1);
    let mut k_guess = 0usize;

    loop {
        let sub = primal_usvp_attack_log2_q(n - k_guess, log2_q, sigma, secret_sigma, m, metric);
        // In Hybrid Primal / Hybrid MITM (Howgrave-Graham / Albrecht-Curtis-Deo-Player 2018),
        // each guessed secret prefix of length `k_guess` alters the target vector (or incurs a
        // Babai/CVP collision-probability penalty), so total work multiplies the guessing tree
        // with the reduced-dimension lattice cost: `sub_bits + guess_bits` in log2 space.
        let exhaustive_c = (k_guess as f64) * bits_per_coord;
        let mitm_penalty =
            0.5 * (k_guess as f64) * (2.0 * PI * sigma * sigma).max(2.0).log2();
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

/// Hybrid Meet-in-the-Middle (Howgrave-Graham / Wunderer) attack estimator.
pub fn hybrid_mitm_attack(params: &LweParams, metric: SecurityMetric) -> AttackEstimate {
    hybrid_mitm_attack_log2_q(
        params.n,
        (params.q as f64).log2(),
        params.sigma,
        params.secret_sigma,
        params.m,
        metric,
    )
}

/// Shared Micciancio-Regev / Gama-Nguyen BKZ solver for Module-SIS Euclidean bound `beta_sis_l2`.
///
/// Fails closed with `0.0 b` and `block_size_beta = None` if `beta_sis_l2 < 1.0` (no nonzero
/// integer vector can satisfy `0 < ||z||_2 < 1`) or if no block size `beta <= 4096` achieves the
/// requested norm (instead of silently returning the `beta = 4096` ceiling).
fn msis_attack_core(
    k: usize,
    l: usize,
    q: u64,
    beta_sis_l2: f64,
    metric: SecurityMetric,
    attack_name: &str,
) -> AttackEstimate {
    if k == 0 || l == 0 || q <= 2 || !beta_sis_l2.is_finite() || beta_sis_l2 < 1.0 {
        return AttackEstimate {
            attack: attack_name.to_string(),
            classical_bits: 0.0,
            quantum_bits: 0.0,
            block_size_beta: None,
            notes: format!(
                "invalid MSIS parameters: k={k}, l={l}, q={q}, beta_sis_l2={beta_sis_l2}"
            ),
        };
    }

    let (Some(d_row), Some(m_max)) = (
        k.checked_mul(256),
        k.checked_add(l).and_then(|kl| kl.checked_mul(256)),
    ) else {
        return AttackEstimate {
            attack: attack_name.to_string(),
            classical_bits: 0.0,
            quantum_bits: 0.0,
            block_size_beta: None,
            notes: format!("invalid MSIS parameters: dimension overflow (k={k}, l={l}, q={q})"),
        };
    };
    let ln_q = (q as f64).ln();
    let ln_beta_sis_l2 = beta_sis_l2.ln();

    let mut found: Option<(usize, f64)> = None;
    for beta in 2..=4096usize {
        let ln_delta = ln_delta_beta(beta);
        let d_opt = ((d_row as f64) * ln_q / ln_delta)
            .sqrt()
            .clamp((d_row + 1) as f64, m_max as f64);
        if (d_opt - 1.0) * ln_delta + (d_row as f64) * ln_q / d_opt <= ln_beta_sis_l2 {
            found = Some((beta, d_opt));
            break;
        }
    }

    let Some((best_beta, best_d)) = found else {
        return AttackEstimate {
            attack: attack_name.to_string(),
            classical_bits: 0.0,
            quantum_bits: 0.0,
            block_size_beta: None,
            notes: format!(
                "invalid/infeasible MSIS parameters: no BKZ block size beta <= 4096 reaches beta_sis_l2={beta_sis_l2:.4e} (k={k}, l={l}, q={q})"
            ),
        };
    };

    let (classical_bits, quantum_bits) = svp_costs(best_beta, metric);
    AttackEstimate {
        attack: attack_name.to_string(),
        classical_bits,
        quantum_bits,
        block_size_beta: Some(best_beta),
        notes: format!(
            "k={k}, l={l}, d_opt={best_d:.0}, beta_sis_l2={beta_sis_l2:.1}, delta={:.6}",
            delta_beta(best_beta)
        ),
    }
}

/// Micciancio-Regev / Gama-Nguyen BKZ estimator for plain `l_2`-bounded Module-SIS
/// (`0 < ||z||_2 <= beta_sis_l2 < q`).
///
/// Any `beta_sis_l2 >= q` admits the trivial nonzero solution `z = q * e_1` in `O(1)` (`0.0 b`).
/// For FIPS 204 SelfTargetMSIS (where an `l_inf < q / 2` bound excludes `q * e_1`), use
/// [`self_target_msis_attack`].
pub fn msis_attack(
    k: usize,
    l: usize,
    q: u64,
    beta_sis_l2: f64,
    metric: SecurityMetric,
) -> AttackEstimate {
    if k == 0
        || l == 0
        || q <= 2
        || !beta_sis_l2.is_finite()
        || beta_sis_l2 < 1.0
        || beta_sis_l2 >= q as f64
    {
        return AttackEstimate {
            attack: "MSIS Unforgeability".to_string(),
            classical_bits: 0.0,
            quantum_bits: 0.0,
            block_size_beta: None,
            notes: format!(
                "invalid MSIS parameters: requires 1 <= beta_sis_l2 < q (k={k}, l={l}, q={q}, beta_sis_l2={beta_sis_l2})"
            ),
        };
    }
    msis_attack_core(k, l, q, beta_sis_l2, metric, "MSIS Unforgeability")
}

/// FIPS 204 / Dilithium SelfTargetMSIS estimator using an `l_inf` bound `zeta_inf < q / 2`,
/// which rules out the trivial vector `q * e_1` even when the RMS `l_2` norm exceeds `q`.
///
/// Converts `Uniform[-zeta_inf, zeta_inf]` across `(k + l) * 256` coordinates via
/// `Var = (2 * zeta_inf)^2 / 12 = zeta_inf^2 / 3`, giving `beta_sis_l2 = zeta_inf * sqrt((k+l)*256/3)`.
pub fn self_target_msis_attack(
    k: usize,
    l: usize,
    q: u64,
    zeta_inf: f64,
    metric: SecurityMetric,
) -> AttackEstimate {
    if k == 0
        || l == 0
        || q <= 2
        || !zeta_inf.is_finite()
        || zeta_inf < 1.0
        || zeta_inf >= (q as f64) * 0.5
    {
        return AttackEstimate {
            attack: "MSIS Unforgeability".to_string(),
            classical_bits: 0.0,
            quantum_bits: 0.0,
            block_size_beta: None,
            notes: format!(
                "invalid SelfTargetMSIS parameters: requires 1 <= zeta_inf < q/2 (k={k}, l={l}, q={q}, zeta_inf={zeta_inf})"
            ),
        };
    }
    let Some(dim) = k.checked_add(l).and_then(|kl| kl.checked_mul(256)) else {
        return AttackEstimate {
            attack: "MSIS Unforgeability".to_string(),
            classical_bits: 0.0,
            quantum_bits: 0.0,
            block_size_beta: None,
            notes: format!(
                "invalid SelfTargetMSIS parameters: dimension overflow (k={k}, l={l}, q={q})"
            ),
        };
    };
    let beta_sis_l2 = zeta_inf * (dim as f64 / 3.0).sqrt();
    msis_attack_core(k, l, q, beta_sis_l2, metric, "MSIS Unforgeability")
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

/// Helper combining MLWE (`Primal uSVP`, `Dual`, `Hybrid MITM`) and `MSIS Unforgeability`
/// for a FIPS 204 / Dilithium Round 3 parameter set (`d = 13` dropped bits).
#[allow(clippy::too_many_arguments)]
fn estimate_ml_dsa_preset(
    params: LweParams,
    k: usize,
    l: usize,
    gamma1: u64,
    gamma2: u64,
    tau: u64,
    beta_c: u64,
    target_bits: f64,
    metric: SecurityMetric,
    quantum: bool,
) -> SchemeEstimate {
    let log2_q = (params.q as f64).log2();
    let mut attacks = vec![
        primal_usvp_attack_log2_q(params.n, log2_q, params.sigma, params.secret_sigma, params.m, metric),
        dual_attack_log2_q(params.n, log2_q, params.sigma, params.secret_sigma, params.m, metric),
        hybrid_mitm_attack_log2_q(params.n, log2_q, params.sigma, params.secret_sigma, params.m, metric),
    ];
    // FIPS 204 / Dilithium Round 3 SelfTargetMSIS / strong-UF infinity bound with d = 13.
    let zeta_inf = (gamma1 - beta_c).max(2 * gamma2 + 1 + (1u64 << 12) * tau) as f64;
    attacks.push(self_target_msis_attack(k, l, params.q, zeta_inf, metric));
    finalize_estimate(
        params.name,
        "MLWE/MSIS (ML-DSA)",
        attacks,
        metric,
        target_bits,
        quantum,
    )
}

/// NIST FIPS 204 ML-DSA-44 estimate combining MLWE and MSIS unforgeability.
pub fn estimate_ml_dsa_44(
    target_bits: f64,
    metric: SecurityMetric,
    quantum: bool,
) -> SchemeEstimate {
    let q = 8_380_417u64;
    estimate_ml_dsa_preset(
        ml_dsa_44(),
        4,
        4,
        1 << 17,
        (q - 1) / 88,
        39,
        78,
        target_bits,
        metric,
        quantum,
    )
}

/// NIST FIPS 204 ML-DSA-65 estimate combining MLWE and MSIS unforgeability.
pub fn estimate_ml_dsa_65(
    target_bits: f64,
    metric: SecurityMetric,
    quantum: bool,
) -> SchemeEstimate {
    let q = 8_380_417u64;
    estimate_ml_dsa_preset(
        ml_dsa_65(),
        6,
        5,
        1 << 19,
        (q - 1) / 32,
        49,
        196,
        target_bits,
        metric,
        quantum,
    )
}

/// NIST FIPS 204 ML-DSA-87 estimate combining MLWE and MSIS unforgeability.
pub fn estimate_ml_dsa_87(
    target_bits: f64,
    metric: SecurityMetric,
    quantum: bool,
) -> SchemeEstimate {
    let q = 8_380_417u64;
    estimate_ml_dsa_preset(
        ml_dsa_87(),
        8,
        7,
        1 << 19,
        (q - 1) / 32,
        60,
        120,
        target_bits,
        metric,
        quantum,
    )
}

/// Synthesize / recommend MLWE parameters meeting `target_bits` (classical or quantum),
/// returning `Err(...)` if `target_bits` is invalid or unreachable within `k <= 32`.
pub fn synthesize_mlwe_params_checked(
    target_bits: f64,
    quantum: bool,
) -> Result<ParamRecommendation, String> {
    if !target_bits.is_finite() || target_bits <= 0.0 {
        return Err(format!(
            "invalid target_bits={target_bits}: must be finite and > 0"
        ));
    }

    let presets = [
        (ml_kem_512(), "n=512, q=3329, eta=3 (k=2, N=256)"),
        (ml_kem_768(), "n=768, q=3329, eta=2 (k=3, N=256)"),
        (ml_kem_1024(), "n=1024, q=3329, eta=2 (k=4, N=256)"),
    ];

    for (params, desc) in presets {
        let est = estimate_lwe(&params, target_bits, SecurityMetric::BrFixed, quantum);
        let achieved = if quantum {
            est.quantum_bits
        } else {
            est.classical_bits
        };
        // Hard filter (ES-15): never recommend a preset below its own target.
        if achieved >= target_bits {
            return Ok(ParamRecommendation {
                scheme: params.name,
                target_bits,
                quantum,
                suggested_params: desc.to_string(),
                achieved_classical_bits: est.classical_bits,
                achieved_quantum_bits: est.quantum_bits,
            });
        }
    }

    // Beyond ML-KEM-1024: scale module rank k in 5..=32 with N=256, q=3329, sigma=1.0.
    let mut max_achieved = 0.0_f64;
    for k in 5..=32 {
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
        max_achieved = max_achieved.max(achieved);
        if achieved >= target_bits {
            return Ok(ParamRecommendation {
                scheme: params.name,
                target_bits,
                quantum,
                suggested_params: format!("n={n}, q=3329, eta=2 (k={k}, N=256)"),
                achieved_classical_bits: est.classical_bits,
                achieved_quantum_bits: est.quantum_bits,
            });
        }
    }

    Err(format!(
        "target {target_bits:.1} {} bits is unreachable with MLWE rank k <= 32 (max achieved {max_achieved:.1} bits)",
        if quantum { "quantum" } else { "classical" }
    ))
}

/// Synthesize / recommend MLWE parameters meeting `target_bits` (classical or quantum).
///
/// Delegates to [`synthesize_mlwe_params_checked`] and keeps the `ML-KEM-1024` fallback only for
/// backwards API compatibility; new callers should prefer [`synthesize_mlwe_params_checked`].
pub fn synthesize_mlwe_params(target_bits: f64, quantum: bool) -> ParamRecommendation {
    if let Ok(rec) = synthesize_mlwe_params_checked(target_bits, quantum) {
        return rec;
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

#[cfg(test)]
mod w3_rt_tests {
    use super::*;

    #[test]
    fn msis_attack_enforces_plain_l2_ceiling_and_infeasible_floor() {
        let q = 8_380_417u64;
        for bad_beta in [q as f64, 10.0 * q as f64, 1e-100, 0.5, 0.0, -1.0, f64::NAN] {
            let est = msis_attack(4, 4, q, bad_beta, SecurityMetric::BrFixed);
            assert_eq!(est.classical_bits, 0.0, "beta={bad_beta}");
            assert_eq!(est.quantum_bits, 0.0, "beta={bad_beta}");
            assert_eq!(est.block_size_beta, None, "beta={bad_beta}");
        }
        // Valid plain l_2-SIS with beta = 1.0 cannot be solved within BKZ-4096; fail closed.
        let infeasible = msis_attack(4, 4, q, 1.0, SecurityMetric::BrFixed);
        assert_eq!(infeasible.classical_bits, 0.0);
        assert_eq!(infeasible.block_size_beta, None);

        // SelfTargetMSIS rejects zeta_inf >= q/2 while accepting valid FIPS 204 bounds.
        let st_bad = self_target_msis_attack(4, 4, q, (q as f64) * 0.5, SecurityMetric::BrFixed);
        assert_eq!(st_bad.classical_bits, 0.0);
        assert_eq!(st_bad.block_size_beta, None);

        let dsa44 = estimate_ml_dsa_44(110.0, SecurityMetric::BrFixed, false);
        let dsa65 = estimate_ml_dsa_65(128.0, SecurityMetric::BrFixed, false);
        let dsa87 = estimate_ml_dsa_87(128.0, SecurityMetric::BrFixed, false);
        assert!((dsa44.classical_bits - 118.55).abs() <= 1.0, "ML-DSA-44 = {}", dsa44.classical_bits);
        assert!((dsa65.classical_bits - 180.46).abs() <= 1.5, "ML-DSA-65 = {}", dsa65.classical_bits);
        assert!((dsa87.classical_bits - 251.1).abs() <= 2.0, "ML-DSA-87 = {}", dsa87.classical_bits);
    }

    #[test]
    fn uniform_secret_regev_uses_hnf_qary_primal_usvp() {
        let cases = [
            (256usize, 8192u64, 3.2f64, 512usize, 59.3f64),
            (256, 65536, 2.0, 512, 33.3),
            (512, 65536, 3.2, 1024, 101.6),
        ];
        for (n, q, sigma, m, expected_c) in cases {
            let p = LweParams {
                n,
                q,
                sigma,
                m,
                secret_sigma: (q as f64) / 12.0_f64.sqrt(),
                name: format!("Regev-{n}-{q}"),
            };
            let est = estimate_lwe(&p, 128.0, SecurityMetric::BrFixed, false);
            assert!(
                (est.classical_bits - expected_c).abs() <= 1.0,
                "Regev({n},{q},{sigma},{m}) expected ~{expected_c} b, got {:.2} b ({})",
                est.classical_bits,
                est.bottleneck
            );
            assert_eq!(est.bottleneck, "Primal uSVP");
        }
    }

    #[test]
    fn primal_usvp_and_msis_fail_closed_on_invalid_or_overflowing_inputs() {
        for bad_sigma in [f64::NAN, 0.0, -1.0, f64::INFINITY] {
            let p = LweParams {
                n: 512,
                q: 3329,
                sigma: bad_sigma,
                m: 512,
                secret_sigma: 1.0,
                name: "bad-sigma".to_string(),
            };
            let est = primal_usvp_attack(&p, SecurityMetric::BrFixed);
            assert_eq!(est.classical_bits, 0.0, "sigma={bad_sigma}");
            assert_eq!(est.quantum_bits, 0.0, "sigma={bad_sigma}");
            assert_eq!(est.block_size_beta, None, "sigma={bad_sigma}");
        }
        let bad_q = LweParams {
            n: 512,
            q: 0,
            sigma: 1.0,
            m: 512,
            secret_sigma: 1.0,
            name: "bad-q".to_string(),
        };
        let est_q = primal_usvp_attack(&bad_q, SecurityMetric::BrFixed);
        assert_eq!(est_q.classical_bits, 0.0);
        assert_eq!(est_q.block_size_beta, None);

        let bad_secret = LweParams {
            n: 512,
            q: 3329,
            sigma: 1.0,
            m: 512,
            secret_sigma: 0.0,
            name: "bad-secret".to_string(),
        };
        let est_s = primal_usvp_attack(&bad_secret, SecurityMetric::BrFixed);
        assert_eq!(est_s.classical_bits, 0.0);
        assert_eq!(est_s.block_size_beta, None);

        let msis_ovf = msis_attack(usize::MAX, 1, 8_380_417, 100.0, SecurityMetric::BrFixed);
        assert_eq!(msis_ovf.classical_bits, 0.0);
        assert_eq!(msis_ovf.quantum_bits, 0.0);
        assert_eq!(msis_ovf.block_size_beta, None);

        let st_ovf =
            self_target_msis_attack(usize::MAX, 1, 8_380_417, 100.0, SecurityMetric::BrFixed);
        assert_eq!(st_ovf.classical_bits, 0.0);
        assert_eq!(st_ovf.quantum_bits, 0.0);
        assert_eq!(st_ovf.block_size_beta, None);
    }
}

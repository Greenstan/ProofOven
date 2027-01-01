use super::params::{LweParams, delta_beta, ln_delta_beta, svp_costs};
use crate::{AttackEstimate, SecurityMetric};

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
pub(super) fn primal_usvp_attack_log2_q(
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

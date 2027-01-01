use super::params::{LweParams, ln_delta_beta, svp_costs};
use super::primal::primal_usvp_attack_log2_q;
use crate::{AttackEstimate, SecurityMetric};
use std::f64::consts::{E, PI};

/// Dual lattice attack estimator (Albrecht 2017 / amortized sieving) using `log2_q`.
pub(super) fn dual_attack_log2_q(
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
pub(super) fn hybrid_mitm_attack_log2_q(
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

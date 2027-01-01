use super::params::{delta_beta, ln_delta_beta, svp_costs};
use crate::{AttackEstimate, SecurityMetric};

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

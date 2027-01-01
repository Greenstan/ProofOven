//! Multivariate Quadratic (MQ) cryptanalytic estimators:
//! Degree of regularity `d_reg`, XL / Wiedemann-XL, Hybrid F5, and Dinur's polynomial method.

use crate::{AttackEstimate, SchemeEstimate, SecurityMetric, finalize_estimate};
use serde::{Deserialize, Serialize};

/// Parameters for a Multivariate Quadratic (MQ) system of `m` equations in `n` variables over `GF(q)`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct MqParams {
    /// Number of variables `n`.
    pub n: usize,
    /// Number of quadratic equations `m`.
    pub m: usize,
    /// Finite field size `q` (e.g. `2`, `16`, `256`).
    pub q: u64,
    /// Human-readable scheme name.
    pub name: String,
}

/// Compute `log2(binom(n, k))` accurately without overflow.
fn log2_binom(n: usize, k: usize) -> f64 {
    if k == 0 || k >= n {
        return 0.0;
    }
    let k = k.min(n - k);
    let mut sum = 0.0_f64;
    for i in 1..=k {
        sum += ((n - k + i) as f64 / (i as f64)).log2();
    }
    sum
}

/// Compute the semi-regular degree of regularity `d_reg` of `m` quadratic equations
/// in `n` variables over `GF(q)` via exact Hilbert series expansion (with asymptotic fallback).
pub fn degree_of_regularity(n: usize, m: usize, q: u64) -> usize {
    if n == 0 || m == 0 {
        return 1;
    }
    let max_d = (n + 2).min(128);

    // Exact Hilbert series using checked i128 arithmetic:
    // For q == 2: H(t) = (1 + t)^n / (1 + t^2)^m
    // For q > 2:  H(t) = (1 - t^2)^m / (1 - t)^n  (truncated by field equations if q <= max_d)
    if let Some(d_reg) = exact_hilbert_d_reg(n, m, q, max_d) {
        return d_reg;
    }

    // Bardet-Faugere-Salvy asymptotic fallback for large n/m.
    let alpha = (m as f64) / (n as f64).max(1.0);
    if q == 2 {
        let inner = (2.0 * alpha * alpha - 10.0 * alpha - 1.0
            + 2.0 * (alpha + 2.0) * (alpha * (alpha + 2.0)).sqrt())
        .max(0.0);
        let coeff = (-alpha + 0.5 + 0.5 * inner.sqrt()).max(0.05);
        ((coeff * (n as f64)).ceil() as usize).max(2)
    } else {
        // For large q: d_reg ~ (m - n + 1) when m >> n, or ~ n/2 * (2*alpha - 1 - 2*sqrt(alpha*(alpha-1)))
        if m <= n {
            n + 1
        } else {
            let disc = (alpha * (alpha - 1.0)).max(0.0).sqrt();
            let coeff = (alpha - 0.5 - disc).max(0.05);
            ((coeff * (n as f64)).ceil() as usize).max(2)
        }
    }
}

fn exact_hilbert_d_reg(n: usize, m: usize, q: u64, max_d: usize) -> Option<usize> {
    let mut c = vec![0i128; max_d + 1];
    c[0] = 1;

    if q == 2 {
        // Multiply by (1 + t)^n
        for _ in 0..n {
            for d in (1..=max_d).rev() {
                c[d] = c[d].checked_add(c[d - 1])?;
            }
        }
        // Divide by (1 + t^2)^m  <=>  for each factor, c[d] -= c[d - 2]
        for _ in 0..m {
            for d in 2..=max_d {
                c[d] = c[d].checked_sub(c[d - 2])?;
            }
        }
    } else {
        // Multiply by (1 - t^2)^m
        for _ in 0..m {
            for d in (2..=max_d).rev() {
                c[d] = c[d].checked_sub(c[d - 2])?;
            }
        }
        // Multiply by (1 - t^q)^n if q <= max_d
        if q <= max_d as u64 {
            let qs = q as usize;
            for _ in 0..n {
                for d in (qs..=max_d).rev() {
                    c[d] = c[d].checked_sub(c[d - qs])?;
                }
            }
        }
        // Divide by (1 - t)^n  <=>  cumulative sum n times
        for _ in 0..n {
            for d in 1..=max_d {
                c[d] = c[d].checked_add(c[d - 1])?;
            }
        }
    }

    for (d, &val) in c.iter().enumerate().skip(1) {
        if val <= 0 {
            return Some(d);
        }
    }
    None
}

/// Log2 number of Macaulay monomials of degree `<= d` in `n` variables over `GF(q)`.
fn log2_macaulay_monomials(n: usize, d: usize, q: u64) -> f64 {
    if q == 2 {
        // Sum_{i=0..=d} binom(n, i), well-approximated by its dominant term + small correction.
        let mut max_term = 0.0_f64;
        let mut terms = Vec::with_capacity(d + 1);
        for i in 0..=d.min(n) {
            let t = log2_binom(n, i);
            if t > max_term {
                max_term = t;
            }
            terms.push(t);
        }
        let sum: f64 = terms.into_iter().map(|t| 2.0_f64.powf(t - max_term)).sum();
        max_term + sum.log2()
    } else {
        log2_binom(n + d, d)
    }
}

/// Wiedemann-XL classical bit-complexity for `(n, m, q)`.
fn wiedemann_xl_bits(n: usize, m: usize, q: u64) -> (f64, usize) {
    let d_reg = degree_of_regularity(n, m, q);
    let log2_t = log2_macaulay_monomials(n, d_reg, q);
    // Sparsity of Macaulay matrix is ~binom(n+2, 2); Wiedemann takes ~3 * sparsity * T^2 field ops.
    let sparsity = ((n + 2) * (n + 1) / 2).max(1) as f64;
    let field_mul_cost = (q as f64).log2().max(1.0).log2().max(0.0);
    let bits = (3.0 * sparsity).log2() + 2.0 * log2_t + field_mul_cost;
    (bits, d_reg)
}

/// Validate Multivariate Quadratic `(n, m, q)` parameters before running MQ estimators.
pub fn validate_mq_params(params: &MqParams) -> Result<(), String> {
    if params.n == 0 {
        return Err("invalid MQ parameters: variable count n must be >= 1".to_string());
    }
    if params.m == 0 {
        return Err("invalid MQ parameters: equation count m must be >= 1".to_string());
    }
    if params.q < 2 {
        return Err(format!(
            "invalid MQ parameters: field size q={} must be >= 2",
            params.q
        ));
    }
    Ok(())
}

/// Estimate MQ system security using Wiedemann-XL, Hybrid F5, Dinur's method, and Exhaustive/Grover.
pub fn estimate_mq(
    params: &MqParams,
    target_bits: f64,
    metric: SecurityMetric,
    quantum: bool,
) -> SchemeEstimate {
    if let Err(reason) = validate_mq_params(params) {
        return SchemeEstimate {
            scheme: params.name.clone(),
            family: "MQ".to_string(),
            classical_bits: 0.0,
            quantum_bits: 0.0,
            bottleneck: format!("Invalid parameters: {reason}"),
            attacks: Vec::new(),
            metric,
            target_bits,
            meets_target: false,
        };
    }

    let free_vars = params.n.saturating_sub(params.m);
    let eff_n = params.n.min(params.m);
    let underdet_note = if free_vars > 0 {
        format!("; underdetermined: fixed {free_vars} free vars")
    } else {
        String::new()
    };

    let log2_q = (params.q as f64).log2().max(1.0);
    let mw_overhead = match metric {
        SecurityMetric::BrFixed => 0.0,
        SecurityMetric::MwWorkfactor => 6.0,
    };

    // 1. Wiedemann-XL (no guessing)
    let (wxl_c, d_reg) = wiedemann_xl_bits(eff_n, params.m, params.q);
    let wxl_bits = wxl_c + mw_overhead;
    let wxl_attack = AttackEstimate {
        attack: "Wiedemann-XL".to_string(),
        classical_bits: wxl_bits,
        quantum_bits: wxl_bits, // No generic Grover speedup on deterministic sparse linear algebra
        block_size_beta: None,
        notes: format!(
            "d_reg={}, n={}, m={}, q={}{}",
            d_reg, params.n, params.m, params.q, underdet_note
        ),
    };

    // 2. Hybrid F5 / Hybrid Wiedemann-XL (guess k variables, solve remaining system)
    let mut best_hf5_c = f64::INFINITY;
    let mut best_hf5_q = f64::INFINITY;
    let mut best_k = 0usize;
    let mut best_d = d_reg;

    let step = (eff_n / 32).max(1);
    let mut k = 0usize;
    while k < eff_n {
        let rem_n = eff_n - k;
        let (sub_c, sub_d) = wiedemann_xl_bits(rem_n, params.m, params.q);
        let c = (k as f64) * log2_q + sub_c + mw_overhead;
        let q_cost = 0.5 * (k as f64) * log2_q + sub_c + mw_overhead;
        if c < best_hf5_c {
            best_hf5_c = c;
            best_k = k;
            best_d = sub_d;
        }
        if q_cost < best_hf5_q {
            best_hf5_q = q_cost;
        }
        k += step;
    }

    let hybrid_f5_attack = AttackEstimate {
        attack: "Hybrid F5".to_string(),
        classical_bits: best_hf5_c,
        quantum_bits: best_hf5_q,
        block_size_beta: None,
        notes: format!("guessed_vars={}, sub_d_reg={}{}", best_k, best_d, underdet_note),
    };

    // 3. Dinur's Polynomial Method (EUROCRYPT 2021, for GF(2)) / Exhaustive + Grover
    let exhaustive_c = (eff_n as f64) * log2_q + mw_overhead;
    let grover_q = 0.5 * (eff_n as f64) * log2_q + mw_overhead;
    let mut attacks = vec![wxl_attack, hybrid_f5_attack];

    if params.q == 2 {
        // Dinur (2021): ~ eff_n * 2^(0.6943 * eff_n) bit ops classically.
        let dinur_c = (0.6943 * (eff_n as f64) + (eff_n as f64).log2() + mw_overhead).min(exhaustive_c);
        attacks.push(AttackEstimate {
            attack: "Dinur Polynomial Method".to_string(),
            classical_bits: dinur_c,
            // Cross-strategy quantum portfolio minimum: Grover exhaustive search vs running
            // Dinur's classical polynomial method on a quantum computer.
            quantum_bits: grover_q.min(dinur_c),
            block_size_beta: None,
            notes: format!("EUROCRYPT 2021 GF(2) polynomial method / Grover{underdet_note}"),
        });
    } else {
        attacks.push(AttackEstimate {
            attack: "Exhaustive / Grover".to_string(),
            classical_bits: exhaustive_c,
            quantum_bits: grover_q,
            block_size_beta: None,
            notes: format!("q^n search space (q={}){}", params.q, underdet_note),
        });
    }

    finalize_estimate(
        params.name.clone(),
        "MQ",
        attacks,
        metric,
        target_bits,
        quantum,
    )
}

/// 128-bit classical MQ preset over `GF(2)` (`n=190, m=190, q=2`).
pub fn mq_128() -> MqParams {
    MqParams {
        n: 190,
        m: 190,
        q: 2,
        name: "MQ-128".to_string(),
    }
}

/// 192-bit classical MQ preset over `GF(2)` (`n=280, m=280, q=2`).
pub fn mq_192() -> MqParams {
    MqParams {
        n: 280,
        m: 280,
        q: 2,
        name: "MQ-192".to_string(),
    }
}

/// 256-bit classical MQ preset over `GF(2)` (`n=372, m=372, q=2`).
pub fn mq_256() -> MqParams {
    MqParams {
        n: 372,
        m: 372,
        q: 2,
        name: "MQ-256".to_string(),
    }
}

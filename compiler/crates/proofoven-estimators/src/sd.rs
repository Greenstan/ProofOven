//! Syndrome Decoding (SD) Information-Set Decoding (ISD) estimators:
//! Prange, Lee-Brickell, Stern, and BJMM (classical & Grover-quantum).

use crate::{AttackEstimate, SchemeEstimate, SecurityMetric, finalize_estimate};
use serde::{Deserialize, Serialize};

/// Parameters for a binary Syndrome Decoding instance `[n, k]` with error weight `w`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct SdParams {
    /// Code length `n`.
    pub n: usize,
    /// Code dimension `k`.
    pub k: usize,
    /// Error weight `w`.
    pub w: usize,
    /// Human-readable scheme name.
    pub name: String,
}

/// Compute `log2(binom(n, k))` accurately without overflow.
pub(crate) fn log2_binom(n: usize, k: usize) -> f64 {
    if k > n {
        return f64::NEG_INFINITY;
    }
    if k == 0 || k == n {
        return 0.0;
    }
    let k = k.min(n - k);
    let mut sum = 0.0_f64;
    for i in 1..=k {
        sum += ((n - k + i) as f64 / (i as f64)).log2();
    }
    sum
}

/// Prange (1962) ISD estimator.
pub fn prange_attack(params: &SdParams, metric: SecurityMetric) -> AttackEstimate {
    let r = params.n.saturating_sub(params.k);
    if params.w > r {
        // Prange requires all w errors to fall in the r parity-check positions;
        // when w > r no information set can satisfy this, so the attack is
        // impossible (infinite work, not one iteration).
        return AttackEstimate {
            attack: "Prange ISD".to_string(),
            classical_bits: f64::INFINITY,
            quantum_bits: f64::INFINITY,
            block_size_beta: None,
            notes: format!("n={}, k={}, w={}, Prange impossible (w > r)", params.n, params.k, params.w),
        };
    }
    let log2_iter = (log2_binom(params.n, params.w) - log2_binom(r, params.w)).max(0.0);
    let gauss_cost = match metric {
        SecurityMetric::BrFixed => ((r as f64).max(2.0)).log2() * 2.0,
        SecurityMetric::MwWorkfactor => ((r as f64).max(2.0)).log2() * 2.5,
    };
    let classical_bits = log2_iter + gauss_cost;
    // Bernstein (2010): Grover search over information sets gives square-root speedup on iterations.
    let quantum_bits = 0.5 * log2_iter + ((r as f64).max(2.0)).log2();

    AttackEstimate {
        attack: "Prange ISD".to_string(),
        classical_bits,
        quantum_bits,
        block_size_beta: None,
        notes: format!("n={}, k={}, w={}, log2(iter)={:.1}", params.n, params.k, params.w, log2_iter),
    }
}

/// Lee-Brickell (1988) ISD estimator.
pub fn lee_brickell_attack(params: &SdParams, metric: SecurityMetric) -> AttackEstimate {
    let r = params.n.saturating_sub(params.k);
    let mut best_c = f64::INFINITY;
    let mut best_q = f64::INFINITY;
    let mut best_p = 1usize;

    let poly_factor = match metric {
        SecurityMetric::BrFixed => ((r as f64).max(2.0)).log2(),
        SecurityMetric::MwWorkfactor => ((r as f64).max(2.0)).log2() * 1.5,
    };

    let max_p = params.w.min(4).min(params.k);
    for p in 1..=max_p {
        let w_rem = params.w - p;
        if w_rem > r {
            continue;
        }
        let log2_iter = (log2_binom(params.n, params.w)
            - log2_binom(params.k, p)
            - log2_binom(r, w_rem))
        .max(0.0);
        let work_per_iter = log2_binom(params.k, p).max(poly_factor);
        let c = log2_iter + work_per_iter;
        let q = 0.5 * log2_iter + 0.5 * work_per_iter + poly_factor;
        if c < best_c {
            best_c = c;
            best_p = p;
        }
        if q < best_q {
            best_q = q;
        }
    }

    AttackEstimate {
        attack: "Lee-Brickell ISD".to_string(),
        classical_bits: best_c,
        quantum_bits: best_q,
        block_size_beta: None,
        notes: format!("optimal p={}", best_p),
    }
}

/// Stern (1989) / Dumer meet-in-the-middle ISD estimator.
pub fn stern_attack(params: &SdParams, metric: SecurityMetric) -> AttackEstimate {
    let r = params.n.saturating_sub(params.k);
    let mut best_c = f64::INFINITY;
    let mut best_q = f64::INFINITY;
    let mut best_p = 2usize;
    let mut best_l = 0usize;

    let extra = match metric {
        SecurityMetric::BrFixed => 0.0,
        SecurityMetric::MwWorkfactor => ((params.n as f64).max(2.0)).log2(),
    };

    let max_p = params.w.min(10);
    for half_p in 1..=(max_p / 2).max(1) {
        let p = 2 * half_p;
        if p > params.w {
            break;
        }
        let w_rem = params.w - p;
        let max_l = r.saturating_sub(w_rem).min(64);
        for l in (0..=max_l).step_by(2) {
            let half_kl = (params.k + l) / 2;
            if half_p > half_kl {
                continue;
            }
            let r_rem = r - l;
            if w_rem > r_rem {
                continue;
            }
            let log2_l = log2_binom(half_kl, half_p);
            let log2_iter = (log2_binom(params.n, params.w)
                - 2.0 * log2_l
                - log2_binom(r_rem, w_rem))
            .max(0.0);
            let merge_cost = (2.0 * log2_l - (l as f64)).max(0.0);
            let iter_work = log2_l.max(merge_cost) + 2.0;
            let c = log2_iter + iter_work + extra;
            // Quantum Stern (Grover on outer iterations):
            let q = 0.5 * log2_iter + iter_work + extra;
            if c < best_c {
                best_c = c;
                best_p = p;
                best_l = l;
            }
            if q < best_q {
                best_q = q;
            }
        }
    }

    AttackEstimate {
        attack: "Stern/Dumer ISD".to_string(),
        classical_bits: best_c,
        quantum_bits: best_q,
        block_size_beta: None,
        notes: format!("optimal p={}, l={}", best_p, best_l),
    }
}

/// BJMM (Becker-Joux-May-Meurer 2012) representation-technique ISD estimator.
pub fn bjmm_attack(params: &SdParams, metric: SecurityMetric) -> AttackEstimate {
    let r = params.n.saturating_sub(params.k);
    let mut best_c = f64::INFINITY;
    let mut best_q = f64::INFINITY;
    let mut best_p = 4usize;
    let mut best_l = 0usize;

    let bit_ops = ((params.n as f64).max(2.0)).log2();
    let extra = match metric {
        SecurityMetric::BrFixed => bit_ops,
        SecurityMetric::MwWorkfactor => 1.5 * bit_ops,
    };

    // Search over even target weight p in (k+l) and overlap eps.
    let max_p = params.w.min(16);
    for half_p in 2..=(max_p / 2).max(2) {
        let p = 2 * half_p;
        if p > params.w {
            break;
        }
        let w_rem = params.w - p;
        let max_l = r.saturating_sub(w_rem).min(96);
        for l in (8..=max_l).step_by(4) {
            let kl = params.k + l;
            let r_rem = r - l;
            if w_rem > r_rem || p > kl {
                continue;
            }
            for eps in 0..=3usize {
                let p1 = half_p + eps;
                if p1 > kl / 2 {
                    continue;
                }
                // Number of representations of a weight-p vector as sum of two weight-p1 vectors
                let log2_rep = log2_binom(p, half_p) + log2_binom(kl - p, eps);
                let r1 = (log2_rep.floor() as usize).min(l);

                // Full representation lists: L2 ~ sqrt(binom(kl, p1)), L1 ~ binom(kl, p1) / 2^r1
                let log2_s1 = log2_binom(kl, p1);
                let log2_l2 = 0.5 * log2_s1;
                let log2_l1 = (log2_s1 - (r1 as f64)).max(0.0);
                let log2_l0 = (2.0 * log2_l1 - ((l - r1) as f64)).max(0.0);

                let log2_iter = (log2_binom(params.n, params.w)
                    - log2_binom(kl, p)
                    - log2_binom(r_rem, w_rem))
                .max(0.0);
                let iter_work = log2_l2.max(log2_l1).max(log2_l0);
                let c = log2_iter + iter_work + extra;
                let q = 0.5 * log2_iter + iter_work + extra;
                if c < best_c {
                    best_c = c;
                    best_p = p;
                    best_l = l;
                }
                if q < best_q {
                    best_q = q;
                }
            }
        }
    }

    // Fallback to Stern if code is too small for BJMM depth-2.
    if !best_c.is_finite() {
        let s = stern_attack(params, metric);
        return AttackEstimate {
            attack: "BJMM ISD".to_string(),
            classical_bits: s.classical_bits,
            quantum_bits: s.quantum_bits,
            block_size_beta: None,
            notes: "fell back to Stern (small code)".to_string(),
        };
    }

    AttackEstimate {
        attack: "BJMM ISD".to_string(),
        classical_bits: best_c,
        quantum_bits: best_q,
        block_size_beta: None,
        notes: format!("depth-2 representation ISD, p={}, l={}", best_p, best_l),
    }
}

/// Run all ISD attacks (Prange, Lee-Brickell, Stern, BJMM) on a Syndrome Decoding instance.
pub fn estimate_sd(
    params: &SdParams,
    target_bits: f64,
    metric: SecurityMetric,
    quantum: bool,
) -> SchemeEstimate {
    let attacks = vec![
        prange_attack(params, metric),
        lee_brickell_attack(params, metric),
        stern_attack(params, metric),
        bjmm_attack(params, metric),
    ];
    finalize_estimate(
        params.name.clone(),
        "Syndrome Decoding (ISD)",
        attacks,
        metric,
        target_bits,
        quantum,
    )
}

// ============================================================================
// Standard Code-Based PQC Presets
// ============================================================================

/// Classic McEliece 348864 (NIST Level 1): `n=3488, k=2720, w=64`.
pub fn mceliece_348864() -> SdParams {
    SdParams {
        n: 3488,
        k: 2720,
        w: 64,
        name: "Classic-McEliece-348864".to_string(),
    }
}

/// Classic McEliece 460896 (NIST Level 3): `n=4608, k=3360, w=96`.
pub fn mceliece_460896() -> SdParams {
    SdParams {
        n: 4608,
        k: 3360,
        w: 96,
        name: "Classic-McEliece-460896".to_string(),
    }
}

/// Classic McEliece 6688128 (NIST Level 5): `n=6688, k=5024, w=128`.
pub fn mceliece_6688128() -> SdParams {
    SdParams {
        n: 6688,
        k: 5024,
        w: 128,
        name: "Classic-McEliece-6688128".to_string(),
    }
}

/// BIKE Level 1 message-recovery SD parameters: `n=24646, k=12323, w=134`.
pub fn bike_l1() -> SdParams {
    SdParams {
        n: 24646,
        k: 12323,
        w: 134,
        name: "BIKE-L1".to_string(),
    }
}

/// HQC-128 message-recovery SD parameters: `n=35338, k=17669, w=132`.
pub fn hqc_128() -> SdParams {
    SdParams {
        n: 35338,
        k: 17669,
        w: 132,
        name: "HQC-128".to_string(),
    }
}

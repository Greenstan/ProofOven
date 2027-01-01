#![forbid(unsafe_code)]

//! Clean-room pure-Rust cryptanalytic security estimators for Post-Quantum
//! Cryptography (LWE/MLWE/RLWE/SIS, hash-based SLH-DSA, Multivariate Quadratic,
//! Syndrome Decoding, and Learning Parity with Noise).

pub mod braille;
pub mod lpn;
pub mod lwe;
pub mod mq;
pub mod sd;

use serde::{Deserialize, Serialize};
use std::fmt;

/// Security metric convention used to aggregate attack costs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
pub enum SecurityMetric {
    /// Bellare-Rogaway fixed-time / Core-SVP style lower-bound bit security.
    #[default]
    BrFixed,
    /// Micciancio-Walter concrete workfactor (includes polynomial/gate-count overheads).
    MwWorkfactor,
}

impl fmt::Display for SecurityMetric {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SecurityMetric::BrFixed => write!(f, "BR-fixed (Core-SVP)"),
            SecurityMetric::MwWorkfactor => write!(f, "MW-workfactor"),
        }
    }
}

/// Lattice sieving / SVP cost model.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
pub enum CostModel {
    /// Classical Core-SVP: `0.292 * beta` (BDGL16 asymptotic exponent).
    #[default]
    CoreSvpClassical,
    /// Quantum Core-SVP: `0.265 * beta` (Laarhoven15).
    CoreSvpQuantum,
    /// Concrete BDGL16 classical sieve: `0.292 * beta + 16.4`.
    Bdgl16,
    /// MATZOV22 refined gate-count model.
    Matzov,
    /// Chailloux-Loyer 2021 quantum sieve: `0.257 * beta`.
    ChaLoy21,
}

impl CostModel {
    /// Compute the log2 cost for a BKZ block size `beta`.
    pub fn cost_bits(self, beta: usize) -> f64 {
        let b = beta as f64;
        match self {
            CostModel::CoreSvpClassical => 0.292 * b,
            CostModel::CoreSvpQuantum => 0.265 * b,
            CostModel::Bdgl16 => 0.292 * b + 16.4,
            CostModel::Matzov => {
                // MATZOV22 refined gate-count estimate: 0.292 * beta + 16.4 + log2(8 * d) overhead
                // approximated cleanly around Core-SVP + 16.4 + log2(beta)
                if beta <= 2 {
                    1.0
                } else {
                    0.292 * b + 16.4 + b.log2()
                }
            }
            CostModel::ChaLoy21 => 0.257 * b,
        }
    }
}

/// Security estimate for an individual cryptanalytic attack.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct AttackEstimate {
    pub attack: String,
    pub classical_bits: f64,
    pub quantum_bits: f64,
    pub block_size_beta: Option<usize>,
    pub notes: String,
}

/// Aggregated security estimate across all modeled attacks for a scheme.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct SchemeEstimate {
    pub scheme: String,
    pub family: String,
    pub classical_bits: f64,
    pub quantum_bits: f64,
    pub bottleneck: String,
    pub attacks: Vec<AttackEstimate>,
    pub metric: SecurityMetric,
    pub target_bits: f64,
    pub meets_target: bool,
}

impl SchemeEstimate {
    /// Serialize this estimate to compact JSON.
    pub fn to_json(&self) -> Result<String, serde_json::Error> {
        serde_json::to_string(self)
    }

    /// Serialize this estimate to pretty-printed JSON.
    pub fn to_json_pretty(&self) -> Result<String, serde_json::Error> {
        serde_json::to_string_pretty(self)
    }
}

/// Parameter synthesis recommendation for a target security level.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ParamRecommendation {
    pub scheme: String,
    pub target_bits: f64,
    pub quantum: bool,
    pub suggested_params: String,
    pub achieved_classical_bits: f64,
    pub achieved_quantum_bits: f64,
}

/// Helper to assemble a `SchemeEstimate` from a non-empty list of attacks.
pub(crate) fn finalize_estimate(
    scheme: impl Into<String>,
    family: impl Into<String>,
    attacks: Vec<AttackEstimate>,
    metric: SecurityMetric,
    target_bits: f64,
    quantum: bool,
) -> SchemeEstimate {
    let mut best_classical = f64::INFINITY;
    let mut best_quantum = f64::INFINITY;
    let mut bottleneck_classical = String::from("none");
    let mut bottleneck_quantum = String::from("none");

    let mut classical_non_finite = false;
    let mut quantum_non_finite = false;

    for atk in &attacks {
        if !atk.classical_bits.is_finite() {
            classical_non_finite = true;
            bottleneck_classical = atk.attack.clone();
        } else if !classical_non_finite && atk.classical_bits < best_classical {
            best_classical = atk.classical_bits;
            bottleneck_classical = atk.attack.clone();
        }
        if !atk.quantum_bits.is_finite() {
            quantum_non_finite = true;
            bottleneck_quantum = atk.attack.clone();
        } else if !quantum_non_finite && atk.quantum_bits < best_quantum {
            best_quantum = atk.quantum_bits;
            bottleneck_quantum = atk.attack.clone();
        }
    }

    if classical_non_finite || !best_classical.is_finite() {
        best_classical = 0.0;
    }
    if quantum_non_finite || !best_quantum.is_finite() {
        best_quantum = 0.0;
    }

    let (bottleneck, meets_target) = if quantum {
        (bottleneck_quantum, best_quantum >= target_bits)
    } else {
        (bottleneck_classical, best_classical >= target_bits)
    };

    SchemeEstimate {
        scheme: scheme.into(),
        family: family.into(),
        classical_bits: best_classical,
        quantum_bits: best_quantum,
        bottleneck,
        attacks,
        metric,
        target_bits,
        meets_target,
    }
}

/// Normalize a scheme identifier for flexible lookup.
fn normalize_name(name: &str) -> String {
    name.trim()
        .to_ascii_lowercase()
        .replace(['_', ' '], "-")
}

/// Estimate security of a named standard PQC / MQ / SD / LPN scheme.
pub fn estimate_by_name(
    scheme: &str,
    target_bits: f64,
    metric: SecurityMetric,
    quantum: bool,
) -> Option<SchemeEstimate> {
    let norm = normalize_name(scheme);
    match norm.as_str() {
        // FIPS 203 — ML-KEM (Kyber)
        "ml-kem-512" | "kyber-512" | "kyber512" => {
            Some(lwe::estimate_lwe(&lwe::ml_kem_512(), target_bits, metric, quantum))
        }
        "ml-kem-768" | "kyber-768" | "kyber768" => {
            Some(lwe::estimate_lwe(&lwe::ml_kem_768(), target_bits, metric, quantum))
        }
        "ml-kem-1024" | "kyber-1024" | "kyber1024" => {
            Some(lwe::estimate_lwe(&lwe::ml_kem_1024(), target_bits, metric, quantum))
        }

        // FIPS 204 — ML-DSA (Dilithium): min(MLWE, MSIS)
        "ml-dsa-44" | "dilithium-2" | "dilithium2" => {
            Some(lwe::estimate_ml_dsa_44(target_bits, metric, quantum))
        }
        "ml-dsa-65" | "dilithium-3" | "dilithium3" => {
            Some(lwe::estimate_ml_dsa_65(target_bits, metric, quantum))
        }
        "ml-dsa-87" | "dilithium-5" | "dilithium5" => {
            Some(lwe::estimate_ml_dsa_87(target_bits, metric, quantum))
        }

        // FIPS 205 — SLH-DSA (SPHINCS+)
        "slh-dsa-128" | "slh-dsa-128s" | "slh-dsa-128f" | "sphincs-128" => {
            Some(lwe::slh_dsa_128(target_bits, metric, quantum))
        }
        "slh-dsa-192" | "slh-dsa-192s" | "slh-dsa-192f" | "sphincs-192" => {
            Some(lwe::slh_dsa_192(target_bits, metric, quantum))
        }
        "slh-dsa-256" | "slh-dsa-256s" | "slh-dsa-256f" | "sphincs-256" => {
            Some(lwe::slh_dsa_256(target_bits, metric, quantum))
        }

        // Toy LWE
        "lwe-toy" => Some(lwe::estimate_lwe(&lwe::lwe_toy(), target_bits, metric, quantum)),

        // Syndrome Decoding (Classic McEliece / BIKE / HQC)
        "mceliece-348864" | "classic-mceliece-348864" => {
            Some(sd::estimate_sd(&sd::mceliece_348864(), target_bits, metric, quantum))
        }
        "mceliece-460896" | "classic-mceliece-460896" => {
            Some(sd::estimate_sd(&sd::mceliece_460896(), target_bits, metric, quantum))
        }
        "mceliece-6688128" | "classic-mceliece-6688128" => {
            Some(sd::estimate_sd(&sd::mceliece_6688128(), target_bits, metric, quantum))
        }
        "bike-l1" | "bike-1" => Some(sd::estimate_sd(&sd::bike_l1(), target_bits, metric, quantum)),
        "hqc-128" => Some(sd::estimate_sd(&sd::hqc_128(), target_bits, metric, quantum)),

        // Multivariate Quadratic
        "mq-128" => Some(mq::estimate_mq(&mq::mq_128(), target_bits, metric, quantum)),
        "mq-192" => Some(mq::estimate_mq(&mq::mq_192(), target_bits, metric, quantum)),
        "mq-256" => Some(mq::estimate_mq(&mq::mq_256(), target_bits, metric, quantum)),

        // Learning Parity with Noise
        "lpn-128" => Some(lpn::estimate_lpn(&lpn::lpn_128(), target_bits, metric, quantum)),
        "lpn-192" => Some(lpn::estimate_lpn(&lpn::lpn_192(), target_bits, metric, quantum)),

        _ => None,
    }
}

/// Estimate security for custom LWE / MLWE parameters (defaults to classical target check).
pub fn estimate_custom_lwe(
    params: &lwe::LweParams,
    target_bits: f64,
    metric: SecurityMetric,
) -> SchemeEstimate {
    lwe::estimate_lwe(params, target_bits, metric, false)
}

/// Generate a `(parameter, bit_security)` curve for a cryptographic family under `metric`,
/// suitable for plotting with [`braille::render_braille_curve`].
pub fn security_curve_for_family_with_metric(
    family: &str,
    metric: SecurityMetric,
    quantum: bool,
) -> Vec<(f64, f64)> {
    let norm = normalize_name(family);
    match norm.as_str() {
        "lwe" | "mlwe" | "rlwe" | "ml-kem" | "kyber" | "lattice" => {
            (256..=1280)
                .step_by(64)
                .map(|n| {
                    let params = lwe::LweParams {
                        n,
                        q: 3329,
                        sigma: 1.0,
                        m: n,
                        secret_sigma: 1.0,
                        name: format!("MLWE-{n}"),
                    };
                    let est = lwe::estimate_lwe(&params, 128.0, metric, quantum);
                    let bits = if quantum {
                        est.quantum_bits
                    } else {
                        est.classical_bits
                    };
                    (n as f64, bits)
                })
                .collect()
        }
        "ml-dsa" | "dilithium" | "sis" => {
            [512usize, 768, 1024, 1280, 1536, 1792, 2048]
                .into_iter()
                .map(|n| {
                    let params = lwe::LweParams {
                        n,
                        q: 8_380_417,
                        sigma: 2.0_f64.sqrt(),
                        m: n,
                        secret_sigma: 2.0_f64.sqrt(),
                        name: format!("ML-DSA-dim-{n}"),
                    };
                    let est = lwe::estimate_lwe(&params, 128.0, metric, quantum);
                    let bits = if quantum {
                        est.quantum_bits
                    } else {
                        est.classical_bits
                    };
                    (n as f64, bits)
                })
                .collect()
        }
        "slh-dsa" | "sphincs" | "hash" => {
            let presets = [
                (128.0, lwe::slh_dsa_128(128.0, metric, quantum)),
                (192.0, lwe::slh_dsa_192(192.0, metric, quantum)),
                (256.0, lwe::slh_dsa_256(256.0, metric, quantum)),
            ];
            presets
                .into_iter()
                .map(|(x, est)| {
                    let y = if quantum {
                        est.quantum_bits
                    } else {
                        est.classical_bits
                    };
                    (x, y)
                })
                .collect()
        }
        "sd" | "mceliece" | "code" | "isd" => {
            [1024usize, 1536, 2048, 2560, 3072, 3488, 4096, 4608]
                .into_iter()
                .map(|n| {
                    let k = (n * 78) / 100;
                    let w = (n / 54).max(16);
                    let params = sd::SdParams {
                        n,
                        k,
                        w,
                        name: format!("SD-{n}-{k}-{w}"),
                    };
                    let est = sd::estimate_sd(&params, 128.0, metric, quantum);
                    let bits = if quantum {
                        est.quantum_bits
                    } else {
                        est.classical_bits
                    };
                    (n as f64, bits)
                })
                .collect()
        }
        "mq" | "multivariate" => {
            (64..=256)
                .step_by(32)
                .map(|n| {
                    let params = mq::MqParams {
                        n,
                        m: n,
                        q: 2,
                        name: format!("MQ-{n}"),
                    };
                    let est = mq::estimate_mq(&params, 128.0, metric, quantum);
                    let bits = if quantum {
                        est.quantum_bits
                    } else {
                        est.classical_bits
                    };
                    (n as f64, bits)
                })
                .collect()
        }
        "lpn" => {
            (256..=1024)
                .step_by(128)
                .map(|k| {
                    let params = lpn::LpnParams {
                        k,
                        tau: 0.125,
                        n_samples: 1usize << 30,
                        name: format!("LPN-{k}"),
                    };
                    let est = lpn::estimate_lpn(&params, 128.0, metric, quantum);
                    let bits = if quantum {
                        est.quantum_bits
                    } else {
                        est.classical_bits
                    };
                    (k as f64, bits)
                })
                .collect()
        }
        _ => Vec::new(),
    }
}

/// Generate a `(parameter, bit_security)` curve for a cryptographic family using `BrFixed`,
/// suitable for plotting with [`braille::render_braille_curve`].
pub fn security_curve_for_family(family: &str, quantum: bool) -> Vec<(f64, f64)> {
    security_curve_for_family_with_metric(family, SecurityMetric::BrFixed, quantum)
}

#[cfg(test)]
mod finalize_tests {
    use super::*;

    #[test]
    fn finalize_estimate_fails_closed_on_non_finite_attack_bits() {
        for bad in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
            let attacks = vec![
                AttackEstimate {
                    attack: "Healthy".to_string(),
                    classical_bits: 128.0,
                    quantum_bits: 96.0,
                    block_size_beta: Some(400),
                    notes: String::new(),
                },
                AttackEstimate {
                    attack: "Corrupt".to_string(),
                    classical_bits: bad,
                    quantum_bits: 80.0,
                    block_size_beta: None,
                    notes: String::new(),
                },
            ];
            let est_c =
                finalize_estimate("test", "test", attacks, SecurityMetric::BrFixed, 100.0, false);
            assert_eq!(est_c.classical_bits, 0.0, "bad={bad}");
            assert_eq!(est_c.quantum_bits, 80.0, "bad={bad}");
            assert!(!est_c.meets_target, "bad={bad}");

            let q_attacks = vec![
                AttackEstimate {
                    attack: "Healthy".to_string(),
                    classical_bits: 128.0,
                    quantum_bits: 96.0,
                    block_size_beta: Some(400),
                    notes: String::new(),
                },
                AttackEstimate {
                    attack: "CorruptQ".to_string(),
                    classical_bits: 110.0,
                    quantum_bits: bad,
                    block_size_beta: None,
                    notes: String::new(),
                },
            ];
            let est_q =
                finalize_estimate("test", "test", q_attacks, SecurityMetric::BrFixed, 80.0, true);
            assert_eq!(est_q.classical_bits, 110.0, "bad={bad}");
            assert_eq!(est_q.quantum_bits, 0.0, "bad={bad}");
            assert!(!est_q.meets_target, "bad={bad}");
        }
    }
}

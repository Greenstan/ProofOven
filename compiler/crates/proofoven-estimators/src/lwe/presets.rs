use super::dual_hybrid::{dual_attack_log2_q, hybrid_mitm_attack_log2_q};
use super::estimate::estimate_lwe;
use super::msis::self_target_msis_attack;
use super::params::LweParams;
use super::primal::primal_usvp_attack_log2_q;
use crate::{
    AttackEstimate, ParamRecommendation, SchemeEstimate, SecurityMetric, finalize_estimate,
};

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

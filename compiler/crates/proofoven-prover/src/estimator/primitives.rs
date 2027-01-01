use std::f64::consts::LN_2;

use proofoven_ir::assumptions::AssumptionMeta;
use proofoven_ir::primitives::{all_primitives, PrimitiveInfo, PrimitiveKind, PrimitiveStatus};

use crate::types::SecurityMetric;
use crate::verdict_status::EstimateStatus;

use super::lookup::{lookup_curve_exact, lookup_symmetric_catalog_id};

/// Return the prime subgroup order bit-length for a named elliptic curve / group.
pub fn curve_order_bits(curve: &str) -> Option<f64> {
    lookup_curve_exact(curve).map(|c| c.order_bits)
}

/// Pollard-rho bit-security for an elliptic-curve / prime-order group of subgroup order `~2^bits`.
/// Returns `(classical_bits, quantum_shor_bits, label)` making the generic-group model explicit.
pub fn estimate_pollard_rho(curve_or_name: &str) -> (f64, f64, &'static str) {
    let Some(info) = lookup_curve_exact(curve_or_name) else {
        return (128.0, 0.0, "PollardRho/GGM(256-bit)");
    };
    match info.canonical {
        "Curve.P192" => (96.0, 0.0, "PollardRho/GGM(P-192)"),
        "Ristretto255" | "Curve25519" | "Ed25519" | "X25519" => {
            // Prime subgroup order l = 2^252 + ...; sqrt(pi * l / 2) ≈ 2^126.4 ops.
            (126.4, 0.0, "PollardRho/GGM(Ristretto255)")
        }
        "Curve.P256" => (128.0, 0.0, "PollardRho/GGM(P-256)"),
        "Curve.P384" => (192.0, 0.0, "PollardRho/GGM(P-384)"),
        "Curve.P521" => (0.5 * 521.0, 0.0, "PollardRho/GGM(P-521)"),
        "Curve448" => (0.5 * 446.0, 0.0, "PollardRho/GGM(Curve448)"),
        "BLS12-381" => (0.5 * 255.0, 0.0, "PollardRho/TNFS(BLS12-381)"),
        "BN254" => (100.0, 0.0, "TNFS(BN254)"),
        _ => (128.0, 0.0, "PollardRho/GGM(256-bit)"),
    }
}

fn gnfs_x(bits: f64) -> f64 {
    let ln_n = bits * LN_2;
    (64.0 / 9.0_f64).cbrt() * ln_n.cbrt() * ln_n.ln().powf(2.0 / 3.0) / LN_2
}

/// GNFS bit-security estimate for RSA / integer factoring using
/// `L_N[1/3, (64/9)^(1/3)]`, piecewise-linearly calibrated in `x = gnfs_x(bits)`
/// through the exact NIST SP 800-57 Part 1 Rev. 5 Table 2 anchors.
/// Returns `(classical_bits, quantum_shor_bits)`.
pub fn estimate_gnfs(modulus_bits: f64) -> (f64, f64) {
    if !modulus_bits.is_finite() || modulus_bits <= 16.0 {
        return (0.0, 0.0);
    }
    const ANCHORS: [(f64, f64); 5] = [
        (1024.0, 80.0),
        (2048.0, 112.0),
        (3072.0, 128.0),
        (7680.0, 192.0),
        (15360.0, 256.0),
    ];
    let x = gnfs_x(modulus_bits);
    let classical = if modulus_bits <= ANCHORS[0].0 {
        x - (gnfs_x(ANCHORS[0].0) - ANCHORS[0].1)
    } else if modulus_bits >= ANCHORS[ANCHORS.len() - 1].0 {
        let last = ANCHORS[ANCHORS.len() - 1];
        x - (gnfs_x(last.0) - last.1)
    } else {
        let mut val = x;
        for w in ANCHORS.windows(2) {
            let (b0, s0) = w[0];
            let (b1, s1) = w[1];
            if modulus_bits <= b1 {
                let x0 = gnfs_x(b0);
                let x1 = gnfs_x(b1);
                let t = (x - x0) / (x1 - x0);
                val = s0 + t * (s1 - s0);
                break;
            }
        }
        val
    };
    (classical.max(0.0), 0.0)
}

fn symmetric_label_for_primitive(p: &PrimitiveInfo) -> &'static str {
    match p.name {
        "TripleDES" => "Sweet32-Birthday(3DES; 112b MitM)",
        "DES" => "ExhaustiveSearch(DES)",
        "DoubleDES" => "MeetInTheMiddle(DoubleDES)",
        "AES128" | "AES_GCM" | "AES_CTR" | "AES_CFB" | "AES_OFB" | "AES_CMAC" | "Ascon"
        | "SPECK" | "PuncturedPRF" | "CBC_MAC" => "Grover/KeySearch(AES-128)",
        "AES256" | "ChaCha20" | "ChaCha20_Poly1305" => "Grover/KeySearch(256-bit)",
        "MLKEM" | "MLDSA" => "Catalogued/Grover",
        "SHA256" | "SHA3_256" | "BLAKE3" | "Poseidon2" => "CollisionSearch(128-bit)",
        "SHA512" | "SHA3_512" => "CollisionSearch(256-bit)",
        "MD5" => "CollisionSearch(MD5-BROKEN)",
        "SHA1" => "CollisionSearch(SHA1-BROKEN)",
        "RC4" => "Broken(StreamCipher)",
        "AES_ECB" => "Broken(DeterministicMode)",
        _ => "CataloguedSymmetric/Grover",
    }
}

pub(super) fn symmetric_status_for_primitive(p: &PrimitiveInfo) -> EstimateStatus {
    match p.name {
        "RC4" => EstimateStatus::broken("StreamCipher"),
        "AES_ECB" => EstimateStatus::broken("DeterministicMode"),
        _ => EstimateStatus::Ok,
    }
}

pub(super) fn symmetric_status_for_name(name: &str) -> EstimateStatus {
    let Some(canonical) = lookup_symmetric_catalog_id(name) else {
        return EstimateStatus::Ok;
    };
    let Some(p) = all_primitives().iter().find(|p| p.name == canonical) else {
        return EstimateStatus::Ok;
    };
    symmetric_status_for_primitive(p)
}

pub(super) fn estimate_catalogued_symmetric(
    p: &PrimitiveInfo,
    meta: Option<AssumptionMeta>,
) -> (f64, f64, &'static str) {
    if p.status != PrimitiveStatus::Broken {
        let out_bits = p.signature.tag_or_out_bits as f64;
        if let Some(m) = meta {
            if m.id == "crhf" && out_bits > 0.0 {
                if p.kind == PrimitiveKind::Mac || p.kind == PrimitiveKind::Hash {
                    let lbl = match p.name {
                        "SHA512" | "SHA3_512" => "CollisionSearch(256-bit)",
                        _ => "CollisionSearch(128-bit)",
                    };
                    return (out_bits * 0.5, out_bits / 3.0, lbl);
                }
            } else if m.id == "preimage" && p.kind == PrimitiveKind::Hash && out_bits > 0.0 {
                let lbl = match p.name {
                    "SHA512" | "SHA3_512" => "Grover/Preimage(512-bit)",
                    _ => "Grover/Preimage(256-bit)",
                };
                return (out_bits, out_bits * 0.5, lbl);
            } else if matches!(m.id, "owf" | "prg")
                && p.kind == PrimitiveKind::Hash
                && out_bits > 0.0
            {
                let lbl = match p.name {
                    "SHA512" | "SHA3_512" => "Grover/Preimage(512-bit)",
                    _ => "Grover/Preimage(256-bit)",
                };
                return (out_bits, out_bits * 0.5, lbl);
            }
        }
    }
    (
        p.classical_bits_num as f64,
        p.quantum_bits_num as f64,
        symmetric_label_for_primitive(p),
    )
}

/// Symmetric cipher / hash / PRF estimator covering DES, 3DES (Sweet32), AES, ChaCha20, and RO.
/// Lookup is exact on the resolved primitive id/alias, never substring-based.
/// Returns `(classical_bits, quantum_bits, label)`.
pub fn estimate_symmetric(name: &str, lambda_hint: Option<f64>) -> (f64, f64, &'static str) {
    let generic = |lambda_hint: Option<f64>| {
        let lam = lambda_hint.unwrap_or(128.0);
        (lam, 0.5 * lam, "GenericSymmetric/Grover")
    };
    let Some(canonical) = lookup_symmetric_catalog_id(name) else {
        return generic(lambda_hint);
    };
    if canonical == "AES192" {
        return (192.0, 96.0, "Grover/KeySearch(AES-192)");
    }
    let Some(p) = all_primitives().iter().find(|p| p.name == canonical) else {
        return generic(lambda_hint);
    };
    estimate_catalogued_symmetric(p, None)
}

pub(super) fn to_est_metric(metric: SecurityMetric) -> proofoven_estimators::SecurityMetric {
    match metric {
        SecurityMetric::BrFixed => proofoven_estimators::SecurityMetric::BrFixed,
        SecurityMetric::MwWorkfactor => proofoven_estimators::SecurityMetric::MwWorkfactor,
    }
}

pub(super) fn format_q_label(log2_q: f64, exact_q: Option<u64>) -> String {
    if let Some(q) = exact_q {
        if log2_q < 53.0 {
            return q.to_string();
        }
    }
    format!("2^{log2_q:.1}")
}

/// Core-SVP screening estimator for Module-LWE `(n, k, log2_q, eta)` in log2-modulus space
/// under the selected `SecurityMetric` (`R5-EST-02`, `DEEP-LAT-01`).
pub fn estimate_mlwe_core_svp_log2_q(
    n: u32,
    k: u32,
    log2_q: f64,
    eta: f64,
    metric: SecurityMetric,
) -> (f64, f64, u32) {
    if proofoven_estimators::lwe::validate_mlwe_cbd_params_log2_q(n, k, log2_q, eta).is_err() {
        return (0.0, 0.0, 0);
    }
    let d_lat = (n as usize).saturating_mul(k as usize);
    let sigma = (eta / 2.0).sqrt();
    let est = proofoven_estimators::lwe::estimate_lwe_log2_q(
        d_lat,
        log2_q,
        sigma,
        d_lat,
        sigma,
        &format!("MLWE(n={n},k={k},log2_q={log2_q:.2},eta={eta:.1})"),
        128.0,
        to_est_metric(metric),
        false,
    );
    let bkz = est
        .attacks
        .iter()
        .filter_map(|a| a.block_size_beta)
        .min()
        .unwrap_or_else(|| {
            if est.classical_bits > 0.0 {
                (est.classical_bits / 0.292).round().max(2.0) as usize
            } else {
                0
            }
        }) as u32;
    (est.classical_bits, est.quantum_bits, bkz)
}

/// Core-SVP screening estimator for Module-LWE `(n, k, q, eta)`.
///
/// Always runs the `proofoven-estimators` LWE attack suite on the full
/// parameter tuple (including noise `eta`), using CBD standard deviation
/// `sigma = sqrt(eta / 2)`. Returns `(classical_bits, quantum_bits, bkz_beta)`.
pub fn estimate_mlwe_core_svp(n: u32, k: u32, q: u32, eta: f64) -> (f64, f64, u32) {
    if q <= 2 {
        return (0.0, 0.0, 0);
    }
    estimate_mlwe_core_svp_log2_q(n, k, (q as f64).log2(), eta, SecurityMetric::BrFixed)
}

/// Core-SVP screening estimator for SIS / Module-SIS `(n, k, q, beta_sis)`.
///
/// Uses the Micciancio-Regev / Gama-Nguyen GSA BKZ attack model with Chen-Nguyen root
/// Hermite factor `ln_delta_beta(beta)`:
/// - Plain SIS (`k >= n`): `n_eq = n`, lattice dimension cap `d_max = k.min(4096)`.
/// - Module-SIS (`k < n`, e.g. Dilithium/ML-DSA): `n_eq = n * k`, `d_max = (2 * n_eq).min(4096)`.
///
/// At optimal clamped subdimension `d* = sqrt(n_eq * ln(q) / ln_delta_beta(beta)).clamp(2, d_max)`,
/// the attack succeeds when `(d* - 1) * ln_delta_beta(beta) + (n_eq / d*) * ln(q) <= ln(beta_sis)`.
///
/// Candidate block size `beta` is strictly clamped to `2..=d_max`. Returns `(0.0, 0.0, 0)` when
/// parameters are invalid or no BKZ block size within `d_max` succeeds.
/// Costs are scored with BDGL16 classical (`0.292 * beta`) and Laarhoven quantum
/// (`0.265 * beta`) Core-SVP models. Returns `(classical_bits, quantum_bits, bkz_beta)`.
pub fn estimate_sis_core_svp(n: u32, k: u32, q: u64, beta_sis: f64) -> (f64, f64, u32) {
    if q <= 2 || n == 0 || k == 0 || !beta_sis.is_finite() || beta_sis < 1.0 || beta_sis >= q as f64
    {
        return (0.0, 0.0, 0);
    }
    let (n_eq, d_max): (f64, usize) = if k >= n {
        (n as f64, (k as usize).min(4096))
    } else {
        let neq = (n as usize).saturating_mul(k as usize);
        (neq as f64, neq.saturating_mul(2).min(4096))
    };
    if d_max < 2 {
        return (0.0, 0.0, 0);
    }
    let d_max_f = d_max as f64;
    let ln_q = (q as f64).ln();
    let ln_target = beta_sis.max(2.0).ln();

    // Find the smallest BKZ block size `beta` in `[2, d_max]` where the GSA attack succeeds.
    let succeeds = |beta: usize| -> bool {
        let ln_delta = proofoven_estimators::lwe::ln_delta_beta(beta);
        if !ln_delta.is_finite() || ln_delta <= 0.0 {
            return false;
        }
        let d_star = (n_eq * ln_q / ln_delta).sqrt().clamp(2.0, d_max_f);
        let lhs = (d_star - 1.0) * ln_delta + (n_eq / d_star) * ln_q;
        lhs <= ln_target
    };

    let mut lo = 2usize;
    let mut hi = d_max;
    if !succeeds(hi) {
        return (0.0, 0.0, 0);
    }
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if succeeds(mid) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    let best_beta = lo as u32;
    let classical = 0.292 * (best_beta as f64);
    let quantum = 0.265 * (best_beta as f64);
    (classical, quantum, best_beta)
}

/// Estimate custom LWE parameters `(n_total, log2_q, sigma, m, secret_sigma)` via `proofoven-estimators` Core-SVP.
pub(super) fn estimate_lwe_params_core_svp_log2_q(
    n_total: usize,
    log2_q: f64,
    sigma: f64,
    m: usize,
    secret_sigma: f64,
    metric: SecurityMetric,
) -> (f64, f64, u32) {
    let est = proofoven_estimators::lwe::estimate_lwe_log2_q(
        n_total,
        log2_q,
        sigma,
        m,
        secret_sigma,
        &format!("LWE(n={n_total},log2_q={log2_q:.2},m={m})"),
        128.0,
        to_est_metric(metric),
        false,
    );
    let bkz = est
        .attacks
        .iter()
        .filter_map(|a| a.block_size_beta)
        .min()
        .unwrap_or_else(|| {
            if est.classical_bits > 0.0 {
                (est.classical_bits / 0.292).round() as usize
            } else {
                0
            }
        }) as u32;
    (est.classical_bits, est.quantum_bits, bkz)
}


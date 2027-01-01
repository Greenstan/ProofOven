#![cfg(test)]

use super::*;
use crate::SecurityMetric;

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

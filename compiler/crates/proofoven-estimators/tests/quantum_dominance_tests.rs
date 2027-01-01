//! Structural quantum-vs-classical dominance tests without blanket `.min(classical_bits)` clamps.

use proofoven_estimators::lpn::{
    LpnParams, bkw_attack, estimate_lpn, isd_lpn_attack, lpn_128, lpn_192, pooled_gauss_attack,
};
use proofoven_estimators::mq::{MqParams, estimate_mq, mq_128, mq_192, mq_256};
use proofoven_estimators::lwe::{
    LweParams, dual_attack, estimate_lwe, estimate_lwe_log2_q, estimate_ml_dsa_44,
    estimate_ml_dsa_65, estimate_ml_dsa_87, hybrid_mitm_attack, lwe_toy, ml_kem_512, ml_kem_768,
    ml_kem_1024, msis_attack, primal_usvp_attack, self_target_msis_attack,
};
use proofoven_estimators::sd::{
    SdParams, bike_l1, bjmm_attack, estimate_sd, hqc_128, lee_brickell_attack, mceliece_348864,
    mceliece_460896, mceliece_6688128, prange_attack, random_ei_gauss_attack, stern_attack,
};
use proofoven_estimators::{CostModel, SecurityMetric};

const METRICS: [SecurityMetric; 2] = [SecurityMetric::BrFixed, SecurityMetric::MwWorkfactor];

#[test]
fn svp_cost_models_quantum_strictly_below_classical_for_positive_beta() {
    assert_eq!(CostModel::CoreSvpQuantum.cost_bits(0), 0.0);
    assert_eq!(CostModel::CoreSvpClassical.cost_bits(0), 0.0);
    assert!(
        (CostModel::ChaLoy21.cost_bits(0) + 16.4 - CostModel::Bdgl16.cost_bits(0)).abs() < 1e-12
    );

    for beta in 1..=4096usize {
        let br_c = CostModel::CoreSvpClassical.cost_bits(beta);
        let br_q = CostModel::CoreSvpQuantum.cost_bits(beta);
        assert!(
            br_q < br_c,
            "BrFixed beta={beta}: quantum={br_q} must be < classical={br_c}"
        );

        let mw_c = CostModel::Bdgl16.cost_bits(beta);
        let mw_q = CostModel::ChaLoy21.cost_bits(beta) + 16.4;
        assert!(
            mw_q < mw_c,
            "MwWorkfactor beta={beta}: quantum={mw_q} must be < classical={mw_c}"
        );
    }
}

#[test]
fn lwe_attacks_unclamped_quantum_le_classical_across_ranges() {
    let cases = vec![
        // Tiny / boundary LWE instances
        LweParams {
            n: 1,
            q: 3,
            sigma: 0.25,
            m: 1,
            secret_sigma: 0.25,
            name: "tiny-n1-q3".to_string(),
        },
        LweParams {
            n: 2,
            q: 5,
            sigma: 0.5,
            m: 2,
            secret_sigma: 0.5,
            name: "tiny-n2-q5".to_string(),
        },
        LweParams {
            n: 4,
            q: 17,
            sigma: 0.5,
            m: 12,
            secret_sigma: 0.5,
            name: "tiny-n4-q17".to_string(),
        },
        LweParams {
            n: 16,
            q: 257,
            sigma: 1.0,
            m: 32,
            secret_sigma: 1.0,
            name: "small-n16-q257".to_string(),
        },
        // Toy, uniform-secret Regev, and standard FIPS 203 presets
        lwe_toy(),
        LweParams {
            n: 256,
            q: 8192,
            sigma: 3.2,
            m: 512,
            secret_sigma: 8192.0 / 12.0_f64.sqrt(),
            name: "regev-256-8192".to_string(),
        },
        LweParams {
            n: 512,
            q: 65536,
            sigma: 3.2,
            m: 1024,
            secret_sigma: 65536.0 / 12.0_f64.sqrt(),
            name: "regev-512-65536".to_string(),
        },
        ml_kem_512(),
        ml_kem_768(),
        ml_kem_1024(),
        // Large dimension (dual search > 2048)
        LweParams {
            n: 2560,
            q: 3329,
            sigma: 1.0,
            m: 2560,
            secret_sigma: 1.0,
            name: "large-n2560".to_string(),
        },
    ];

    for metric in METRICS {
        for params in &cases {
            let p = primal_usvp_attack(params, metric);
            let d = dual_attack(params, metric);
            let h = hybrid_mitm_attack(params, metric);
            for atk in [p, d, h] {
                assert!(
                    atk.quantum_bits.is_finite() && atk.classical_bits.is_finite(),
                    "{} ({metric}) {}: non-finite C={}, Q={}",
                    params.name,
                    atk.attack,
                    atk.classical_bits,
                    atk.quantum_bits
                );
                assert!(
                    atk.quantum_bits < atk.classical_bits,
                    "{} ({metric}) {}: expected raw Q={} < C={}",
                    params.name,
                    atk.attack,
                    atk.quantum_bits,
                    atk.classical_bits
                );
            }

            let est = estimate_lwe(params, 128.0, metric, false);
            assert!(est.quantum_bits <= est.classical_bits);
        }

        // Large-modulus log2_q path (no overflow / no wrap)
        for log2_q in [40.0, 100.0] {
            let est = estimate_lwe_log2_q(
                768,
                log2_q,
                1.0,
                768,
                1.0,
                &format!("mlwe-log2q-{log2_q}"),
                128.0,
                metric,
                false,
            );
            for atk in &est.attacks {
                assert!(
                    atk.quantum_bits < atk.classical_bits,
                    "log2_q={log2_q} ({metric}) {}: expected raw Q={} < C={}",
                    atk.attack,
                    atk.quantum_bits,
                    atk.classical_bits
                );
            }
        }
    }
}

#[test]
fn msis_and_ml_dsa_unclamped_quantum_le_classical() {
    for metric in METRICS {
        // Plain l2 MSIS across small to large norms
        for (k, l, q, beta_l2) in [
            (1usize, 1usize, 3329u64, 500.0),
            (2, 2, 8_380_417, 10_000.0),
            (4, 4, 8_380_417, 500_000.0),
            (6, 5, 8_380_417, 2_000_000.0),
            (8, 7, 8_380_417, 4_000_000.0),
        ] {
            let msis = msis_attack(k, l, q, beta_l2, metric);
            if msis.block_size_beta.is_some() {
                assert!(
                    msis.quantum_bits < msis.classical_bits,
                    "MSIS({k},{l},{q},{beta_l2}) ({metric}): Q={} must be < C={}",
                    msis.quantum_bits,
                    msis.classical_bits
                );
            } else {
                assert_eq!(msis.classical_bits, 0.0);
                assert_eq!(msis.quantum_bits, 0.0);
            }
        }

        // SelfTargetMSIS small boundary
        let st = self_target_msis_attack(2, 2, 8_380_417, 200_000.0, metric);
        assert!(st.block_size_beta.is_some());
        assert!(st.quantum_bits < st.classical_bits);

        for est in [
            estimate_ml_dsa_44(110.0, metric, false),
            estimate_ml_dsa_65(128.0, metric, false),
            estimate_ml_dsa_87(128.0, metric, false),
        ] {
            for atk in &est.attacks {
                assert!(
                    atk.quantum_bits < atk.classical_bits,
                    "{} ({metric}) {}: expected raw Q={} < C={}",
                    est.scheme,
                    atk.attack,
                    atk.quantum_bits,
                    atk.classical_bits
                );
            }
        }
    }
}

#[test]
fn sd_attacks_unclamped_quantum_le_classical_and_exact_overhead_gap() {
    let cases = vec![
        // Tiny / boundary parameters where log2_iter can be 0 or near 0
        SdParams {
            n: 2,
            k: 1,
            w: 1,
            name: "sd-2-1-1".to_string(),
        },
        SdParams {
            n: 3,
            k: 1,
            w: 1,
            name: "sd-3-1-1".to_string(),
        },
        SdParams {
            n: 4,
            k: 2,
            w: 1,
            name: "sd-4-2-1".to_string(),
        },
        SdParams {
            n: 8,
            k: 4,
            w: 2,
            name: "sd-8-4-2".to_string(),
        },
        SdParams {
            n: 16,
            k: 8,
            w: 4,
            name: "sd-16-8-4".to_string(),
        },
        SdParams {
            n: 32,
            k: 16,
            w: 16,
            name: "sd-32-16-16".to_string(),
        },
        // Medium / high-weight / standard presets
        SdParams {
            n: 200,
            k: 100,
            w: 100,
            name: "sd-200-100-100".to_string(),
        },
        SdParams {
            n: 1024,
            k: 512,
            w: 1,
            name: "sd-1024-512-1".to_string(),
        },
        mceliece_348864(),
        mceliece_460896(),
        mceliece_6688128(),
        bike_l1(),
        hqc_128(),
    ];

    for metric in METRICS {
        let min_gauss_gap = match metric {
            SecurityMetric::BrFixed => 1.0,
            SecurityMetric::MwWorkfactor => 1.5,
        };

        for params in &cases {
            let r_eff = (params.n.saturating_sub(params.k) as f64).max(2.0);
            let expected_min_gap = min_gauss_gap * r_eff.log2();

            // Prange and Random-e_I Gauss have a strict structural gap >= (1.0 or 1.5) * log2(max(r, 2)).
            let pr = prange_attack(params, metric);
            if pr.classical_bits.is_finite() {
                assert!(
                    pr.classical_bits - pr.quantum_bits >= expected_min_gap - 1e-12,
                    "{} ({metric}) Prange gap {} < {}",
                    params.name,
                    pr.classical_bits - pr.quantum_bits,
                    expected_min_gap
                );
            } else {
                assert_eq!(pr.quantum_bits, f64::INFINITY);
            }

            let re = random_ei_gauss_attack(params, metric);
            assert!(
                re.classical_bits - re.quantum_bits >= expected_min_gap - 1e-12,
                "{} ({metric}) Random-e_I gap {} < {}",
                params.name,
                re.classical_bits - re.quantum_bits,
                expected_min_gap
            );

            for atk in [
                lee_brickell_attack(params, metric),
                stern_attack(params, metric),
                bjmm_attack(params, metric),
            ] {
                assert!(
                    atk.quantum_bits <= atk.classical_bits,
                    "{} ({metric}) {}: expected raw Q={} <= C={}",
                    params.name,
                    atk.attack,
                    atk.quantum_bits,
                    atk.classical_bits
                );
            }

            let est = estimate_sd(params, 128.0, metric, false);
            for atk in &est.attacks {
                assert!(
                    atk.quantum_bits <= atk.classical_bits,
                    "{} ({metric}) estimate_sd/{}: expected raw Q={} <= C={}",
                    params.name,
                    atk.attack,
                    atk.quantum_bits,
                    atk.classical_bits
                );
            }
        }
    }
}

#[test]
fn lpn_attacks_unclamped_quantum_le_classical_across_ranges() {
    let cases = vec![
        // Tiny / near-zero noise boundaries
        LpnParams {
            k: 1,
            tau: 1e-6,
            n_samples: 2,
            name: "lpn-tiny-low-noise".to_string(),
        },
        LpnParams {
            k: 2,
            tau: 0.01,
            n_samples: 4,
            name: "lpn-k2".to_string(),
        },
        LpnParams {
            k: 4,
            tau: 0.49,
            n_samples: 64,
            name: "lpn-k4-high-noise".to_string(),
        },
        LpnParams {
            k: 16,
            tau: 0.125,
            n_samples: 1024,
            name: "lpn-k16".to_string(),
        },
        LpnParams {
            k: 64,
            tau: 0.25,
            n_samples: 1 << 16,
            name: "lpn-k64".to_string(),
        },
        LpnParams {
            k: 256,
            tau: 0.125,
            n_samples: 1 << 24,
            name: "lpn-k256".to_string(),
        },
        lpn_128(),
        lpn_192(),
    ];

    for metric in METRICS {
        for params in &cases {
            let bkw = bkw_attack(params, metric);
            let pg = pooled_gauss_attack(params, metric);
            let isd = isd_lpn_attack(params, metric);

            for atk in [&bkw, &pg, &isd] {
                assert!(
                    atk.quantum_bits.is_finite() && atk.classical_bits.is_finite(),
                    "{} ({metric}) {}: non-finite C={}, Q={}",
                    params.name,
                    atk.attack,
                    atk.classical_bits,
                    atk.quantum_bits
                );
                assert!(
                    atk.quantum_bits <= atk.classical_bits,
                    "{} ({metric}) {}: expected raw Q={} <= C={}",
                    params.name,
                    atk.attack,
                    atk.quantum_bits,
                    atk.classical_bits
                );
            }

            // Pooled Gauss halves strictly positive log2_iter while keeping identical gauss_overhead.
            assert!(
                pg.quantum_bits <= pg.classical_bits,
                "{} ({metric}) Pooled Gauss: Q={} > C={}",
                params.name,
                pg.quantum_bits,
                pg.classical_bits
            );
            if params.k >= 16 {
                assert!(
                    pg.quantum_bits < pg.classical_bits,
                    "{} ({metric}) Pooled Gauss expected strict speedup: Q={}, C={}",
                    params.name,
                    pg.quantum_bits,
                    pg.classical_bits
                );
            }

            let est = estimate_lpn(params, 128.0, metric, false);
            assert!(est.quantum_bits <= est.classical_bits);
        }
    }
}

#[test]
fn mq_attacks_unclamped_quantum_le_classical() {
    let cases = vec![
        mq_128(),
        mq_192(),
        mq_256(),
        MqParams {
            n: 16,
            m: 20,
            q: 2,
            name: "mq-gf2-small".to_string(),
        },
        MqParams {
            n: 12,
            m: 14,
            q: 16,
            name: "mq-gf16-small".to_string(),
        },
    ];
    for metric in METRICS {
        for params in &cases {
            let est = estimate_mq(params, 128.0, metric, false);
            assert!(
                est.quantum_bits <= est.classical_bits,
                "{} ({metric}): Q={} > C={}",
                params.name,
                est.quantum_bits,
                est.classical_bits
            );
            for atk in &est.attacks {
                assert!(
                    atk.quantum_bits.is_finite() && atk.classical_bits.is_finite(),
                    "{} ({metric}) {}: non-finite C={}, Q={}",
                    params.name,
                    atk.attack,
                    atk.classical_bits,
                    atk.quantum_bits
                );
                assert!(
                    atk.quantum_bits <= atk.classical_bits,
                    "{} ({metric}) {}: expected Q={} <= C={}",
                    params.name,
                    atk.attack,
                    atk.quantum_bits,
                    atk.classical_bits
                );
            }
        }
    }
}

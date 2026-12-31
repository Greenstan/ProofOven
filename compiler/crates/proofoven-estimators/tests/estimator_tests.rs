use proofoven_estimators::braille::render_braille_curve;
use proofoven_estimators::lpn::{estimate_lpn, lpn_128, lpn_192};
use proofoven_estimators::lwe::{
    LweParams, ml_kem_512, ml_kem_768, ml_kem_1024, synthesize_mlwe_params,
};
use proofoven_estimators::mq::{estimate_mq, mq_128, mq_192, mq_256};
use proofoven_estimators::sd::{estimate_sd, mceliece_348864, mceliece_460896};
use proofoven_estimators::{
    SecurityMetric, estimate_by_name, estimate_custom_lwe, security_curve_for_family,
};

#[test]
fn ml_kem_monotonic_and_fips_203_ranges() {
    let k512 = estimate_by_name("ml-kem-512", 110.0, SecurityMetric::BrFixed, false).unwrap();
    let k768 = estimate_by_name("ml-kem-768", 170.0, SecurityMetric::BrFixed, false).unwrap();
    let k1024 = estimate_by_name("ml-kem-1024", 240.0, SecurityMetric::BrFixed, false).unwrap();

    // Strictly monotonic
    assert!(
        k512.classical_bits < k768.classical_bits && k768.classical_bits < k1024.classical_bits,
        "Expected ML-KEM-512 ({:.1}) < ML-KEM-768 ({:.1}) < ML-KEM-1024 ({:.1})",
        k512.classical_bits,
        k768.classical_bits,
        k1024.classical_bits
    );
    assert!(
        k512.quantum_bits < k768.quantum_bits && k768.quantum_bits < k1024.quantum_bits,
        "Expected quantum monotonicity for ML-KEM"
    );

    // Published NIST FIPS 203 Core-SVP classical ranges:
    // 512: 110-145 b, 768: 170-215 b, 1024: 240-290 b
    assert!(
        (110.0..=145.0).contains(&k512.classical_bits),
        "ML-KEM-512 classical bits out of range: {:.2}",
        k512.classical_bits
    );
    assert!(
        (170.0..=215.0).contains(&k768.classical_bits),
        "ML-KEM-768 classical bits out of range: {:.2}",
        k768.classical_bits
    );
    assert!(
        (240.0..=290.0).contains(&k1024.classical_bits),
        "ML-KEM-1024 classical bits out of range: {:.2}",
        k1024.classical_bits
    );

    // Workfactor metric should be strictly higher than Core-SVP (BDGL16 +16.4 offset).
    let k512_mw = estimate_custom_lwe(&ml_kem_512(), 128.0, SecurityMetric::MwWorkfactor);
    assert!(k512_mw.classical_bits > k512.classical_bits + 10.0);
    assert!(k512_mw.meets_target);
}

#[test]
fn ml_dsa_and_slh_dsa_monotonic() {
    let d44 = estimate_by_name("ml-dsa-44", 120.0, SecurityMetric::BrFixed, false).unwrap();
    let d65 = estimate_by_name("ml-dsa-65", 170.0, SecurityMetric::BrFixed, false).unwrap();
    let d87 = estimate_by_name("ml-dsa-87", 240.0, SecurityMetric::BrFixed, false).unwrap();

    assert!(
        d44.classical_bits < d65.classical_bits && d65.classical_bits < d87.classical_bits,
        "Expected ML-DSA-44 ({:.1}) < ML-DSA-65 ({:.1}) < ML-DSA-87 ({:.1})",
        d44.classical_bits,
        d65.classical_bits,
        d87.classical_bits
    );
    assert!(
        (110.0..=155.0).contains(&d44.classical_bits),
        "ML-DSA-44 classical bits: {:.2}",
        d44.classical_bits
    );
    assert!(
        (170.0..=220.0).contains(&d65.classical_bits),
        "ML-DSA-65 classical bits: {:.2}",
        d65.classical_bits
    );
    assert!(
        (240.0..=300.0).contains(&d87.classical_bits),
        "ML-DSA-87 classical bits: {:.2}",
        d87.classical_bits
    );

    let s128 = estimate_by_name("slh-dsa-128", 128.0, SecurityMetric::BrFixed, false).unwrap();
    let s192 = estimate_by_name("slh-dsa-192", 192.0, SecurityMetric::BrFixed, false).unwrap();
    let s256 = estimate_by_name("slh-dsa-256", 256.0, SecurityMetric::BrFixed, false).unwrap();

    assert!((s128.classical_bits - 128.0).abs() < 1e-6);
    assert!((s192.classical_bits - 192.0).abs() < 1e-6);
    assert!((s256.classical_bits - 256.0).abs() < 1e-6);
    assert!((s128.quantum_bits - 64.0).abs() < 1e-6);
    assert!((s192.quantum_bits - 96.0).abs() < 1e-6);
    assert!((s256.quantum_bits - 128.0).abs() < 1e-6);
    assert!(s128.meets_target && s192.meets_target && s256.meets_target);
}

#[test]
fn mq_sd_and_lpn_reasonable_ranges() {
    // Classic McEliece 348864: n=3488, k=2720, w=64 -> ~135-170 b classical
    let mc1 = estimate_sd(&mceliece_348864(), 128.0, SecurityMetric::BrFixed, false);
    let mc3 = estimate_sd(&mceliece_460896(), 192.0, SecurityMetric::BrFixed, false);
    assert!(
        mc1.classical_bits >= 130.0 && mc1.classical_bits <= 180.0,
        "Classic McEliece 348864 classical bits: {:.2} (bottleneck: {})",
        mc1.classical_bits,
        mc1.bottleneck
    );
    assert!(
        mc3.classical_bits > mc1.classical_bits,
        "Expected McEliece-460896 ({:.1}) > McEliece-348864 ({:.1})",
        mc3.classical_bits,
        mc1.classical_bits
    );

    // MQ-128 / 192 / 256
    let mq1 = estimate_mq(&mq_128(), 128.0, SecurityMetric::BrFixed, false);
    let mq2 = estimate_mq(&mq_192(), 192.0, SecurityMetric::BrFixed, false);
    let mq3 = estimate_mq(&mq_256(), 256.0, SecurityMetric::BrFixed, false);
    assert!(
        mq1.classical_bits >= 120.0 && mq1.classical_bits <= 170.0,
        "MQ-128 classical bits: {:.2}",
        mq1.classical_bits
    );
    assert!(mq1.classical_bits < mq2.classical_bits && mq2.classical_bits < mq3.classical_bits);

    // LPN-128 / 192
    let lpn1 = estimate_lpn(&lpn_128(), 128.0, SecurityMetric::BrFixed, false);
    let lpn2 = estimate_lpn(&lpn_192(), 192.0, SecurityMetric::BrFixed, false);
    assert!(
        lpn1.classical_bits >= 115.0 && lpn1.classical_bits <= 180.0,
        "LPN-128 classical bits: {:.2} (bottleneck: {})",
        lpn1.classical_bits,
        lpn1.bottleneck
    );
    assert!(lpn2.classical_bits > lpn1.classical_bits);
}

#[test]
fn synthesize_mlwe_recommendations() {
    let r128 = synthesize_mlwe_params(128.0, false);
    let r192 = synthesize_mlwe_params(192.0, false);
    let r256 = synthesize_mlwe_params(256.0, false);

    // ES-15: recommendations are hard-filtered to meet their own target.
    assert_eq!(r128.scheme, "ML-KEM-768");
    assert!(r128.achieved_classical_bits >= 128.0);
    assert_eq!(r192.scheme, "ML-KEM-1024");
    assert!(r192.achieved_classical_bits >= 192.0);
    assert!(r256.achieved_classical_bits >= 256.0);

    // Verify quantum synthesis scales up appropriately
    let rq128 = synthesize_mlwe_params(128.0, true);
    assert!(
        rq128.scheme == "ML-KEM-768" || rq128.scheme == "ML-KEM-1024",
        "Expected >= ML-KEM-768 for 128-bit quantum, got {}",
        rq128.scheme
    );
    assert!(rq128.achieved_quantum_bits >= 128.0);
}

#[test]
fn braille_curve_rendering_and_family_curves() {
    let curve = security_curve_for_family("ml-kem", false);
    assert!(curve.len() >= 10);
    // Curve should be monotonically increasing with dimension n
    for win in curve.windows(2) {
        assert!(win[1].1 >= win[0].1, "Curve should increase: {:?} -> {:?}", win[0], win[1]);
    }

    let rendered = render_braille_curve("ML-KEM Classical Security", &curve, 40, 10, Some(128.0));
    assert!(!rendered.is_empty());
    assert!(rendered.contains("ML-KEM Classical Security"));
    assert!(rendered.contains("128 b"));
    // Verify Unicode Braille characters (U+2800..=U+28FF) are present
    assert!(
        rendered.chars().any(|c| ('\u{2800}'..='\u{28FF}').contains(&c)),
        "Rendered output must contain Unicode Braille characters:\n{}",
        rendered
    );
}

#[test]
fn custom_lwe_and_json_serialization() {
    let custom = LweParams {
        n: 640,
        q: 3329,
        sigma: 1.0,
        m: 640,
        secret_sigma: 1.0,
        name: "Custom-LWE-640".to_string(),
    };
    let est = estimate_custom_lwe(&custom, 128.0, SecurityMetric::BrFixed);
    assert!(est.classical_bits > estimate_custom_lwe(&ml_kem_512(), 128.0, SecurityMetric::BrFixed).classical_bits);
    assert!(est.classical_bits < estimate_custom_lwe(&ml_kem_768(), 128.0, SecurityMetric::BrFixed).classical_bits);
    assert!(est.classical_bits < estimate_custom_lwe(&ml_kem_1024(), 128.0, SecurityMetric::BrFixed).classical_bits);

    // Verify serde round-trip
    let json = serde_json::to_string(&est).expect("serialize");
    let decoded: proofoven_estimators::SchemeEstimate =
        serde_json::from_str(&json).expect("deserialize");
    assert_eq!(decoded.scheme, "Custom-LWE-640");
    assert_eq!(decoded.attacks.len(), 3);
}

#[test]
fn invalid_lwe_mlwe_and_lpn_parameters_fail_closed() {
    use proofoven_estimators::lpn::{estimate_lpn, LpnParams};
    use proofoven_estimators::lwe::{
        estimate_lwe, validate_lwe_params, validate_mlwe_cbd_params, LweParams,
    };
    // ES-03 follow-up: eta=10000 q=3329 noise swamps modulus -> zero/unverified, never meets target.
    assert!(validate_mlwe_cbd_params(256, 3, 3329, 2.0).is_ok());
    assert!(validate_mlwe_cbd_params(256, 3, 3329, 10000.0).is_err());
    // Existing LWE estimator override regression shape (n=768/1024, sigma=3.2) stays valid.
    let custom_ok = LweParams {
        n: 768,
        q: 3329,
        sigma: 3.2,
        m: 768,
        secret_sigma: 3.2,
        name: "custom-lwe-768".to_string(),
    };
    assert!(validate_lwe_params(&custom_ok).is_ok());
    let bad = LweParams {
        n: 768,
        q: 3329,
        sigma: (10000.0_f64 / 2.0).sqrt(),
        m: 768,
        secret_sigma: (10000.0_f64 / 2.0).sqrt(),
        name: "bad-eta".to_string(),
    };
    assert!(validate_lwe_params(&bad).is_err());
    let est = estimate_lwe(&bad, 128.0, SecurityMetric::BrFixed, false);
    assert_eq!(est.classical_bits, 0.0);
    assert!(!est.meets_target);
    assert!(est.bottleneck.contains("Invalid parameters"));

    // LPN tau must lie in (0, 0.5).
    let lpn_bad = LpnParams {
        k: 640,
        tau: 0.5,
        n_samples: 1 << 20,
        name: "bad-lpn".to_string(),
    };
    let lest = estimate_lpn(&lpn_bad, 128.0, SecurityMetric::BrFixed, false);
    assert_eq!(lest.classical_bits, 0.0);
    assert!(!lest.meets_target);
    assert!(lest.bottleneck.contains("Invalid parameters"));
}

#[test]
fn lwe_log2_q_noiseless_uniform_and_dual_uncapped() {
    use proofoven_estimators::lwe::{
        dual_attack, estimate_lwe_log2_q, validate_lwe_params_log2_q,
        validate_mlwe_cbd_params_log2_q,
    };

    // q = 2^40 + 3329 with n = 768, sigma = 1.0 (ML-KEM-768 shape): ~32.7 b, never wrapped to 3329.
    let q40_log2 = ((1u64 << 40) as f64 + 3329.0).log2();
    let est40 = estimate_lwe_log2_q(
        768,
        q40_log2,
        1.0,
        768,
        1.0,
        "MLWE-q40",
        128.0,
        SecurityMetric::BrFixed,
        false,
    );
    assert!(
        (25.0..=42.0).contains(&est40.classical_bits),
        "Expected q=2^40+3329 around ~32.7 b, got {:.2} ({})",
        est40.classical_bits,
        est40.bottleneck
    );
    assert!(!est40.meets_target);
    assert!(est40.quantum_bits <= est40.classical_bits);

    // q = 2^100: no overflow, collapses to < 5 b.
    let est100 = estimate_lwe_log2_q(
        768,
        100.0,
        1.0,
        768,
        1.0,
        "MLWE-q100",
        128.0,
        SecurityMetric::BrFixed,
        false,
    );
    assert!(
        est100.classical_bits < 5.0,
        "Expected q=2^100 < 5 b, got {:.2} ({})",
        est100.classical_bits,
        est100.bottleneck
    );
    assert!(est100.quantum_bits <= est100.classical_bits);
    assert!(validate_mlwe_cbd_params_log2_q(256, 3, 100.0, 2.0).is_ok());

    // Noiseless sigma = 0.0001 -> Gaussian elimination 0.0 b.
    let noiseless = estimate_lwe_log2_q(
        768,
        3329.0_f64.log2(),
        0.0001,
        768,
        0.0001,
        "MLWE-noiseless",
        128.0,
        SecurityMetric::BrFixed,
        false,
    );
    assert_eq!(noiseless.classical_bits, 0.0);
    assert_eq!(noiseless.quantum_bits, 0.0);
    assert!(!noiseless.meets_target);
    assert_eq!(noiseless.bottleneck, "Noiseless / Gaussian Elimination");
    assert_eq!(noiseless.attacks.len(), 1);

    // Fractional / tiny CBD eta must be rejected cleanly.
    assert!(validate_mlwe_cbd_params_log2_q(256, 3, 3329.0_f64.log2(), 0.0001).is_err());
    assert!(validate_mlwe_cbd_params_log2_q(256, 3, 3329.0_f64.log2(), 1.5).is_err());
    assert!(validate_mlwe_cbd_params_log2_q(256, 3, 3329.0_f64.log2(), 0.0).is_err());

    // Uniform-secret Regev LWE (q/8 < secret_sigma <= q/2) is accepted when error is small.
    let log2_q_3329 = 3329.0_f64.log2();
    assert!(validate_lwe_params_log2_q(512, log2_q_3329, 3.2, 512, 3329.0 / 12.0_f64.sqrt()).is_ok());
    assert!(validate_lwe_params_log2_q(512, log2_q_3329, 3.2, 512, 3329.0 * 0.6).is_err());

    // dual_attack on n = 2560 must not be capped at beta = 2048.
    let big = LweParams {
        n: 2560,
        q: 3329,
        sigma: 1.0,
        m: 2560,
        secret_sigma: 1.0,
        name: "MLWE-2560".to_string(),
    };
    let dual = dual_attack(&big, SecurityMetric::BrFixed);
    let beta = dual.block_size_beta.expect("beta present");
    assert!(beta > 2048, "Expected dual_attack beta > 2048 for n=2560, got {beta}");
    assert!(dual.quantum_bits <= dual.classical_bits);

    println!(
        "DIAG q40: C={:.2} Q={:.2} bottleneck={} | q100: C={:.2} Q={:.2} | dual_2560: beta={} C={:.2} Q={:.2}",
        est40.classical_bits,
        est40.quantum_bits,
        est40.bottleneck,
        est100.classical_bits,
        est100.quantum_bits,
        beta,
        dual.classical_bits,
        dual.quantum_bits
    );
}

#[test]
fn ml_dsa_includes_msis_and_synth_checked() {
    use proofoven_estimators::lwe::{
        estimate_ml_dsa_44, estimate_ml_dsa_65, estimate_ml_dsa_87,
        synthesize_mlwe_params_checked,
    };

    let d44 = estimate_ml_dsa_44(120.0, SecurityMetric::BrFixed, false);
    let d65 = estimate_ml_dsa_65(170.0, SecurityMetric::BrFixed, false);
    let d87 = estimate_ml_dsa_87(240.0, SecurityMetric::BrFixed, false);

    for est in [&d44, &d65, &d87] {
        assert!(
            est.attacks.iter().any(|a| a.attack == "MSIS Unforgeability"),
            "Expected MSIS Unforgeability attack in {}",
            est.scheme
        );
        for atk in &est.attacks {
            assert!(
                atk.quantum_bits <= atk.classical_bits,
                "{} / {}: Q={} > C={}",
                est.scheme,
                atk.attack,
                atk.quantum_bits,
                atk.classical_bits
            );
        }
        let msis = est.attacks.iter().find(|a| a.attack == "MSIS Unforgeability").unwrap();
        println!(
            "DIAG {}: C={:.2} Q={:.2} bottleneck={} | MSIS C={:.2} Q={:.2} beta={:?}",
            est.scheme,
            est.classical_bits,
            est.quantum_bits,
            est.bottleneck,
            msis.classical_bits,
            msis.quantum_bits,
            msis.block_size_beta
        );
    }
    assert!(d44.classical_bits < d65.classical_bits && d65.classical_bits < d87.classical_bits);
    assert!(d44.quantum_bits < d65.quantum_bits && d65.quantum_bits < d87.quantum_bits);

    // Reference bounds alignment (with Var(Uniform[-zeta, zeta]) = zeta^2 / 3):
    // ML-DSA-44 = 118.55 b (MSIS beta=406), ML-DSA-65 = 180.46 b (MSIS beta=618),
    // ML-DSA-87 = 251.1 b (Dual MLWE bottleneck; MSIS beta=880 -> 256.96 b).
    assert!(
        (d44.classical_bits - 118.55).abs() <= 1.0,
        "ML-DSA-44 classical bits = {:.2}",
        d44.classical_bits
    );
    assert!(
        (d65.classical_bits - 180.46).abs() <= 1.5,
        "ML-DSA-65 classical bits = {:.2}",
        d65.classical_bits
    );
    assert!(
        (d87.classical_bits - 251.1).abs() <= 2.0,
        "ML-DSA-87 classical bits = {:.2}",
        d87.classical_bits
    );

    // Checked synthesis validation & unreachable target
    assert!(synthesize_mlwe_params_checked(0.0, false).is_err());
    assert!(synthesize_mlwe_params_checked(-128.0, false).is_err());
    assert!(synthesize_mlwe_params_checked(f64::NAN, false).is_err());
    let rec_1024 = synthesize_mlwe_params_checked(1024.0, false).expect("k<=32 reaches 1024b");
    assert!(rec_1024.achieved_classical_bits >= 1024.0);
    assert!(synthesize_mlwe_params_checked(4096.0, false).is_err());
}

#[test]
fn lpn_bkw_no_double_count_and_quantum_le_classical() {
    use proofoven_estimators::lpn::bkw_attack;

    let p128 = lpn_128();
    let p192 = lpn_192();
    let b128 = bkw_attack(&p128, SecurityMetric::BrFixed);
    let b192 = bkw_attack(&p192, SecurityMetric::BrFixed);
    assert!(
        b128.classical_bits < 140.0,
        "Expected LPN-128 BKW < 140 b (no double counting), got {:.2}",
        b128.classical_bits
    );
    assert!(b192.classical_bits > b128.classical_bits);

    for p in [&p128, &p192] {
        let est = estimate_lpn(p, 128.0, SecurityMetric::BrFixed, false);
        for atk in &est.attacks {
            assert!(
                atk.quantum_bits <= atk.classical_bits,
                "{} / {}: Q={} > C={}",
                p.name,
                atk.attack,
                atk.quantum_bits,
                atk.classical_bits
            );
        }
        println!(
            "DIAG {}: C={:.2} Q={:.2} bottleneck={} | BKW C={:.2} Q={:.2}",
            p.name,
            est.classical_bits,
            est.quantum_bits,
            est.bottleneck,
            bkw_attack(p, SecurityMetric::BrFixed).classical_bits,
            bkw_attack(p, SecurityMetric::BrFixed).quantum_bits
        );
    }
}

#[test]
fn sd_high_weight_random_ei_gauss_matches_ground_truth_without_affecting_mceliece() {
    use proofoven_estimators::sd::{SdParams, mceliece_348864};

    let high = SdParams {
        n: 200,
        k: 100,
        w: 100,
        name: "SD-200-100-100".to_string(),
    };
    let est = estimate_sd(&high, 128.0, SecurityMetric::BrFixed, false);
    assert!(
        (est.classical_bits - 17.44).abs() <= 1.0,
        "SD[200,100,100] expected ~17.44 b, got {:.2} b ({})",
        est.classical_bits,
        est.bottleneck
    );
    assert_eq!(est.bottleneck, "Random-e_I Gauss");
    assert!(!est.meets_target);

    // Classic McEliece stays governed by low-weight BJMM ISD.
    let mc = estimate_sd(&mceliece_348864(), 128.0, SecurityMetric::BrFixed, false);
    assert_eq!(mc.bottleneck, "BJMM ISD");
    assert!((mc.classical_bits - 131.4).abs() <= 5.0, "McEliece = {:.2}", mc.classical_bits);
}

#[test]
fn sd_validation_complement_q_le_c_and_bjmm_beats_stern() {
    use proofoven_estimators::sd::{
        SdParams, bike_l1, bjmm_attack, hqc_128, lee_brickell_attack, stern_attack,
    };

    // Invalid parameter rejection
    for bad in [
        SdParams { n: 100, k: 50, w: 0, name: "w0".to_string() },
        SdParams { n: 100, k: 100, w: 10, name: "k_eq_n".to_string() },
        SdParams { n: 100, k: 110, w: 10, name: "k_gt_n".to_string() },
        SdParams { n: 100, k: 50, w: 101, name: "w_gt_n".to_string() },
    ] {
        let est = estimate_sd(&bad, 128.0, SecurityMetric::BrFixed, false);
        assert_eq!(est.classical_bits, 0.0);
        assert!(!est.meets_target);
        assert!(est.bottleneck.contains("Invalid parameters"));
    }

    // w == n is trivial complement (0 b)
    let trivial = estimate_sd(
        &SdParams { n: 128, k: 64, w: 128, name: "trivial".to_string() },
        128.0,
        SecurityMetric::BrFixed,
        false,
    );
    assert_eq!(trivial.classical_bits, 0.0);
    assert!(!trivial.meets_target);

    // Complement symmetry: w = n - 1 matches w = 1
    let w_one = estimate_sd(
        &SdParams { n: 256, k: 128, w: 1, name: "w1".to_string() },
        128.0,
        SecurityMetric::BrFixed,
        false,
    );
    let w_comp = estimate_sd(
        &SdParams { n: 256, k: 128, w: 255, name: "w255".to_string() },
        128.0,
        SecurityMetric::BrFixed,
        false,
    );
    assert!((w_comp.classical_bits - w_one.classical_bits).abs() < 1e-9);
    assert!((w_comp.quantum_bits - w_one.quantum_bits).abs() < 1e-9);

    // Lee-Brickell Q <= C regression (R5-EST-04)
    for params in [
        SdParams { n: 1024, k: 512, w: 1, name: "lb-1024".to_string() },
        SdParams { n: 256, k: 128, w: 1, name: "lb-256".to_string() },
    ] {
        for metric in [SecurityMetric::BrFixed, SecurityMetric::MwWorkfactor] {
            let lb = lee_brickell_attack(&params, metric);
            assert!(
                lb.quantum_bits <= lb.classical_bits,
                "{} ({metric}): Q={} > C={}",
                params.name,
                lb.quantum_bits,
                lb.classical_bits
            );
        }
    }

    // BJMM <= Stern on Classic McEliece 348864, BIKE-L1, and HQC-128
    for params in [mceliece_348864(), bike_l1(), hqc_128()] {
        let stern = stern_attack(&params, SecurityMetric::BrFixed);
        let bjmm = bjmm_attack(&params, SecurityMetric::BrFixed);
        assert!(
            bjmm.classical_bits <= stern.classical_bits,
            "{}: expected BJMM ({:.2}) <= Stern ({:.2})",
            params.name,
            bjmm.classical_bits,
            stern.classical_bits
        );
        let est = estimate_sd(&params, 128.0, SecurityMetric::BrFixed, false);
        for atk in &est.attacks {
            assert!(
                atk.quantum_bits <= atk.classical_bits,
                "{} / {}: Q={} > C={}",
                params.name,
                atk.attack,
                atk.quantum_bits,
                atk.classical_bits
            );
        }
        println!(
            "DIAG {}: Stern C={:.2} Q={:.2} | BJMM C={:.2} Q={:.2}",
            params.name,
            stern.classical_bits,
            stern.quantum_bits,
            bjmm.classical_bits,
            bjmm.quantum_bits
        );
    }
}

#[test]
fn mq_validation_and_underdetermined_free_vars() {
    use proofoven_estimators::mq::MqParams;

    for bad in [
        MqParams { n: 0, m: 64, q: 2, name: "n0".to_string() },
        MqParams { n: 64, m: 0, q: 2, name: "m0".to_string() },
        MqParams { n: 64, m: 64, q: 1, name: "q1".to_string() },
        MqParams { n: 64, m: 64, q: 0, name: "q0".to_string() },
    ] {
        let est = estimate_mq(&bad, 128.0, SecurityMetric::BrFixed, false);
        assert_eq!(est.classical_bits, 0.0);
        assert!(!est.meets_target);
        assert!(est.bottleneck.contains("Invalid parameters"));
    }

    let square = estimate_mq(
        &MqParams { n: 64, m: 64, q: 2, name: "mq-64-64".to_string() },
        128.0,
        SecurityMetric::BrFixed,
        false,
    );
    let underdet = estimate_mq(
        &MqParams { n: 128, m: 64, q: 2, name: "mq-128-64".to_string() },
        128.0,
        SecurityMetric::BrFixed,
        false,
    );
    assert!(
        underdet.classical_bits <= square.classical_bits + 1e-9,
        "Expected underdetermined mq(128,64,2) ({:.2}) <= mq(64,64,2) ({:.2})",
        underdet.classical_bits,
        square.classical_bits
    );
    assert!(
        underdet.attacks.iter().all(|a| a.notes.contains("fixed 64 free vars") && a.quantum_bits <= a.classical_bits),
        "Expected free-var note and Q <= C on all MQ attacks"
    );
}

#[test]
fn security_curve_respects_metric() {
    use proofoven_estimators::security_curve_for_family_with_metric;

    let br = security_curve_for_family_with_metric("ml-kem", SecurityMetric::BrFixed, false);
    let mw = security_curve_for_family_with_metric("ml-kem", SecurityMetric::MwWorkfactor, false);
    assert_eq!(br.len(), mw.len());
    for ((x1, y1), (x2, y2)) in br.iter().zip(mw.iter()) {
        assert!((x1 - x2).abs() < 1e-9);
        assert!(
            ((y2 - y1) - 16.4).abs() < 1e-6,
            "Expected +16.4 b delta at n={x1}, got {:.6} ({y1} -> {y2})",
            y2 - y1
        );
    }
}

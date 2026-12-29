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

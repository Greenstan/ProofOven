#![forbid(unsafe_code)]

//! Wave C3-2: Unified edge-value & untrusted-input boundary matrix across
//! parser/IR/pipeline, solver (AC4 & QF_BV), estimators, certcheck (V1/V2/V3),
//! and evaluator. Zero panics and strict fail-closed rejection on invalid inputs.

use num_bigint::BigInt;
use proofoven_certcheck::core_v3::check_cert_v3_json;
use proofoven_certcheck::core_v3_correct::check_correct_cert_v3_json;
use proofoven_certcheck::core_v3_hybrid::check_hybrid_cert_v3_json;
use proofoven_certcheck::core_v3_mac::check_mac_cert_v3_json;
use proofoven_certcheck::core_v3_sim::check_sim_cert_v3_json;
use proofoven_certcheck::{
    check_certificate_json, check_certificate_json_auto, check_certificate_v2_json, CheckLimits,
};
use proofoven_estimators::lpn::{estimate_lpn, validate_lpn_params, LpnParams};
use proofoven_estimators::lwe::{
    estimate_lwe, estimate_lwe_log2_q, validate_lwe_params, LweParams,
};
use proofoven_estimators::mq::{estimate_mq, validate_mq_params, MqParams};
use proofoven_estimators::sd::{estimate_sd, validate_sd_params, SdParams};
use proofoven_estimators::{estimate_by_name, SecurityMetric};
use proofoven_eval::{eval_expr, run_tests, EvalOptions};
use proofoven_ir::lower_and_check;
use proofoven_pipeline::{run_pure_verification_pipeline, PurePipelineConfig};
use proofoven_solver::{
    is_prime_bigint, solve_ac4_linear_first, solve_bv, Ac4Result, BvConstraint, BvExpr, BvResult,
    FpPoly, Monomial, SolverBudget,
};
use proofoven_syntax::{parse, parse_expr};
use std::collections::BTreeMap;

fn nested_if_blocks(depth: usize) -> String {
    let mut s = String::new();
    for i in 0..depth {
        s.push_str(&"  ".repeat(i));
        s.push_str("if true:\n");
    }
    s.push_str(&"  ".repeat(depth));
    s.push_str("x = 1\n");
    s
}

#[test]
fn parser_ir_edge_values_and_deep_nesting_no_panic() {
    let deep_parens = format!("x = {}1{}\n", "(".repeat(90), ")".repeat(90));
    let deep_blocks = nested_if_blocks(85);
    let u64_max = u64::MAX.to_string();
    let u128_max = u128::MAX.to_string();
    let two_256 = "115792089237316195423570985008687907853269984665640564039457584007913129639936";

    let cases = [
        ("empty", "".to_string()),
        ("whitespace_only", "   \t\r\n  \n".to_string()),
        ("nul_and_control", "\0\x01\x07\x0b\x1b".to_string()),
        ("deep_parens_90", deep_parens),
        ("deep_blocks_85", deep_blocks),
        (
            "unicode_and_case_collisions",
            "k = 1\nK = 2\nAES = 3\naes = 4\nα = 5\n".to_string(),
        ),
        (
            "int_boundaries",
            format!(
                "a = 0\nb = 1\nc = -1\nd = {u64_max}\ne = {u128_max}\nf = {two_256}\n"
            ),
        ),
        ("empty_protocol", "protocol P:\n".to_string()),
        ("empty_scheme", "scheme S:\n".to_string()),
        ("empty_theorem", "theorem T:\n".to_string()),
        ("empty_containers", "xs = []\ns = {}\n".to_string()),
        ("empty_map_colon_syntax", "m = {:}\n".to_string()),
        (
            "bigo_reversed_range",
            "fn f(n: Int) -> Int:\n  return n\nbigo(f, vary = (n: 100..1))\n".to_string(),
        ),
        (
            "bigo_huge_range",
            format!("fn f(n: Int) -> Int:\n  return n\nbigo(f, vary = (n: 1..{u64_max}))\n"),
        ),
    ];

    let cfg = PurePipelineConfig::default();
    for (label, src) in &cases {
        if let Ok(ast) = parse(src) {
            let compiled = lower_and_check(ast);
            let _ = compiled.ir.bigo_estimates.len() + compiled.diagnostics.len();
        }
        let _ = run_pure_verification_pipeline(src, &cfg);
        if *label == "nul_and_control" {
            assert!(
                parse(src).is_err(),
                "NUL/control input must be rejected by parser"
            );
        }
    }
}

#[test]
fn solver_ac4_and_bv_edge_moduli_no_panic() {
    let primality_matrix: &[(i64, bool)] = &[
        (0, false),
        (1, false),
        (2, true),
        (4, false),
        (15, false),
        (17, true),
        (561, false), // Carmichael number
        (65537, true),
    ];
    for &(n, expected) in primality_matrix {
        assert_eq!(
            is_prime_bigint(&BigInt::from(n)),
            expected,
            "is_prime_bigint({n}) mismatch"
        );
    }

    let budget = SolverBudget::default();
    let empty_pub = BTreeMap::new();
    let priv_x = vec!["x".to_string()];

    // Composite, zero, and one moduli must fail closed with Unknown.
    for bad_mod in [0i64, 1, 4, 15, 561] {
        let p = BigInt::from(bad_mod);
        let polys = vec![FpPoly::var("x", p.clone())];
        let res = solve_ac4_linear_first(&polys, &empty_pub, &priv_x, &p, budget);
        assert!(
            matches!(res, Ac4Result::Unknown { .. }),
            "modulus {bad_mod} must return Unknown, got {res:?}"
        );
    }

    // Empty system over valid prime 17 must not panic.
    let p17 = BigInt::from(17);
    let _empty_res = solve_ac4_linear_first(&[], &empty_pub, &[], &p17, budget);

    // Contradictory system: x == 0 and x - 1 == 0 over F_17.
    let x_eq_0 = FpPoly::var("x", p17.clone());
    let x_minus_1 = FpPoly::from_terms(
        [
            (Monomial::var("x"), BigInt::from(1)),
            (Monomial::one(), BigInt::from(-1)),
        ],
        p17.clone(),
    );
    let contra = solve_ac4_linear_first(&[x_eq_0, x_minus_1], &empty_pub, &priv_x, &p17, budget);
    assert!(
        matches!(contra, Ac4Result::OverConstrainedUnsat { .. }),
        "contradictory linear system must be OverConstrainedUnsat, got {contra:?}"
    );

    // Public-input-only system with prime 65537.
    let p65537 = BigInt::from(65537);
    let mut pub_map = BTreeMap::new();
    pub_map.insert("y".to_string(), BigInt::from(3));
    let y_zero = FpPoly::var("y", p65537.clone());
    let _pub_res = solve_ac4_linear_first(&[y_zero], &pub_map, &[], &p65537, budget);

    // QF_BV empty and boundary constraints must not panic.
    let _bv_empty = solve_bv(&[]);
    let bv_cases = [
        vec![BvConstraint::Eq(BvExpr::Var("x".into(), 0), BvExpr::Const(0, 0))],
        vec![BvConstraint::Eq(BvExpr::Var("a".into(), 8), BvExpr::Const(1, 16))],
        vec![BvConstraint::Eq(
            BvExpr::ShlConst(Box::new(BvExpr::Var("s".into(), 8)), 255),
            BvExpr::Const(0, 8),
        )],
        vec![BvConstraint::Eq(
            BvExpr::ShrConst(Box::new(BvExpr::Var("s".into(), 8)), 255),
            BvExpr::Const(0, 8),
        )],
        vec![BvConstraint::Eq(
            BvExpr::RotLConst(Box::new(BvExpr::Var("s".into(), 8)), 255),
            BvExpr::Const(0, 8),
        )],
        vec![BvConstraint::Eq(
            BvExpr::Extract {
                expr: Box::new(BvExpr::Var("e".into(), 8)),
                hi: 0,
                lo: 5,
            },
            BvExpr::Const(0, 1),
        )],
        vec![BvConstraint::And(vec![]), BvConstraint::Or(vec![])],
        vec![BvConstraint::Eq(
            BvExpr::Var("max64".into(), 64),
            BvExpr::Const(u64::MAX, 64),
        )],
        vec![BvConstraint::And(vec![
            BvConstraint::Eq(BvExpr::Var("c".into(), 8), BvExpr::Const(0, 8)),
            BvConstraint::Ne(BvExpr::Var("c".into(), 8), BvExpr::Const(0, 8)),
        ])],
    ];
    for cs in &bv_cases {
        let _ = solve_bv(cs);
    }
    let bv_contra = solve_bv(&bv_cases[8]);
    assert!(
        matches!(bv_contra, BvResult::Unsat(_) | BvResult::Unknown),
        "contradictory BV constraint must not return Sat, got {bv_contra:?}"
    );
}

fn assert_invalid_est_no_high_claim(
    label: &str,
    est: &proofoven_estimators::SchemeEstimate,
) {
    assert!(
        est.classical_bits < 128.0 && est.quantum_bits < 128.0,
        "{label}: invalid input claimed high bit security (classical={}, quantum={})",
        est.classical_bits,
        est.quantum_bits
    );
    assert!(!est.meets_target, "{label}: invalid input must not meet target");
}

#[test]
fn estimators_edge_values_fail_closed_no_panic() {
    let bad_targets = [0.0, 1.0, 2.0, 128.0, f64::NAN, f64::INFINITY, f64::NEG_INFINITY];

    // LWE invalid matrix (n=0, m=0, q<=2, NaN/Inf/negative sigma or secret_sigma).
    let invalid_lwe = [
        LweParams { n: 0, q: 3329, sigma: 1.0, m: 512, secret_sigma: 1.0, name: "n0".into() },
        LweParams { n: 512, q: 0, sigma: 1.0, m: 512, secret_sigma: 1.0, name: "q0".into() },
        LweParams { n: 512, q: 1, sigma: 1.0, m: 512, secret_sigma: 1.0, name: "q1".into() },
        LweParams { n: 512, q: 2, sigma: 1.0, m: 512, secret_sigma: 1.0, name: "q2".into() },
        LweParams { n: 512, q: 3329, sigma: f64::NAN, m: 512, secret_sigma: 1.0, name: "nan_s".into() },
        LweParams { n: 512, q: 3329, sigma: f64::INFINITY, m: 512, secret_sigma: 1.0, name: "inf_s".into() },
        LweParams { n: 512, q: 3329, sigma: f64::NEG_INFINITY, m: 512, secret_sigma: 1.0, name: "ninf_s".into() },
        LweParams { n: 512, q: 3329, sigma: -1.0, m: 512, secret_sigma: 1.0, name: "neg_s".into() },
        LweParams { n: 512, q: 3329, sigma: 0.0, m: 512, secret_sigma: 1.0, name: "zero_s".into() },
        LweParams { n: 512, q: u64::MAX, sigma: 1.0, m: 512, secret_sigma: f64::NAN, name: "qmax_nan".into() },
        LweParams { n: 512, q: 3329, sigma: 1.0, m: 0, secret_sigma: 1.0, name: "m0".into() },
    ];
    for p in &invalid_lwe {
        assert!(validate_lwe_params(p).is_err(), "LWE {} should fail validation", p.name);
        for &target in &bad_targets {
            let est = estimate_lwe(p, target, SecurityMetric::BrFixed, false);
            assert_invalid_est_no_high_claim(&p.name, &est);
        }
    }
    for bad_log2_q in [0.0, -1.0, 1.0, f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        let est = estimate_lwe_log2_q(
            256, bad_log2_q, 1.0, 256, 1.0, "bad_log2_q", 128.0, SecurityMetric::MwWorkfactor, true,
        );
        assert_invalid_est_no_high_claim("lwe_log2_q", &est);
    }
    // Composite modulus with tiny dimension: no panic, finite non-negative output.
    let comp_lwe = LweParams { n: 1, q: 15, sigma: 1.0, m: 1, secret_sigma: 1.0, name: "comp_q15".into() };
    let est_comp = estimate_lwe(&comp_lwe, 128.0, SecurityMetric::BrFixed, false);
    assert!(est_comp.classical_bits.is_finite() && est_comp.classical_bits < 128.0);

    // SD invalid matrix.
    let invalid_sd = [
        SdParams { n: 0, k: 0, w: 0, name: "sd_all0".into() },
        SdParams { n: 1, k: 0, w: 1, name: "sd_n1".into() },
        SdParams { n: 16, k: 0, w: 4, name: "sd_k0".into() },
        SdParams { n: 16, k: 16, w: 4, name: "sd_kn".into() },
        SdParams { n: 16, k: 8, w: 0, name: "sd_w0".into() },
        SdParams { n: 16, k: 8, w: 17, name: "sd_wgt".into() },
        SdParams { n: usize::MAX, k: usize::MAX, w: 1, name: "sd_umax".into() },
    ];
    for p in &invalid_sd {
        assert!(validate_sd_params(p).is_err(), "SD {} should fail validation", p.name);
        let est = estimate_sd(p, 128.0, SecurityMetric::BrFixed, false);
        assert_invalid_est_no_high_claim(&p.name, &est);
    }

    // MQ invalid + boundary matrix (composite q=4 and q=u64::MAX with small n,m).
    let invalid_mq = [
        MqParams { n: 0, m: 16, q: 2, name: "mq_n0".into() },
        MqParams { n: 16, m: 0, q: 2, name: "mq_m0".into() },
        MqParams { n: 16, m: 16, q: 0, name: "mq_q0".into() },
        MqParams { n: 16, m: 16, q: 1, name: "mq_q1".into() },
    ];
    for p in &invalid_mq {
        assert!(validate_mq_params(p).is_err(), "MQ {} should fail validation", p.name);
        let est = estimate_mq(p, 128.0, SecurityMetric::BrFixed, true);
        assert_invalid_est_no_high_claim(&p.name, &est);
    }
    for p in [
        MqParams { n: 1, m: 1, q: 4, name: "mq_comp_q4".into() },
        MqParams { n: 1, m: 1, q: u64::MAX, name: "mq_qmax".into() },
    ] {
        let est = estimate_mq(&p, 128.0, SecurityMetric::BrFixed, false);
        assert!(est.classical_bits < 128.0 && est.quantum_bits < 128.0);
    }

    // LPN invalid matrix.
    let invalid_lpn = [
        LpnParams { k: 0, tau: 0.125, n_samples: 1024, name: "lpn_k0".into() },
        LpnParams { k: 128, tau: 0.125, n_samples: 1, name: "lpn_small_n".into() },
        LpnParams { k: 128, tau: 0.0, n_samples: 1024, name: "lpn_tau0".into() },
        LpnParams { k: 128, tau: -0.1, n_samples: 1024, name: "lpn_tau_neg".into() },
        LpnParams { k: 128, tau: 0.5, n_samples: 1024, name: "lpn_tau_half".into() },
        LpnParams { k: 128, tau: 1.0, n_samples: 1024, name: "lpn_tau1".into() },
        LpnParams { k: 128, tau: f64::NAN, n_samples: 1024, name: "lpn_tau_nan".into() },
        LpnParams { k: 128, tau: f64::INFINITY, n_samples: 1024, name: "lpn_tau_inf".into() },
        LpnParams { k: 128, tau: f64::NEG_INFINITY, n_samples: 1024, name: "lpn_tau_ninf".into() },
    ];
    for p in &invalid_lpn {
        assert!(validate_lpn_params(p).is_err(), "LPN {} should fail validation", p.name);
        let est = estimate_lpn(p, 128.0, SecurityMetric::BrFixed, false);
        assert_invalid_est_no_high_claim(&p.name, &est);
    }

    // Named lookup: unsupported RSA/ECC/LWR names return None; NaN/Inf targets never meet target.
    for unknown in ["", "unknown", "rsa-2048", "ecc-p256", "lwr-512"] {
        assert!(estimate_by_name(unknown, 128.0, SecurityMetric::BrFixed, false).is_none());
    }
    for bad_target in [f64::NAN, f64::INFINITY] {
        let est = estimate_by_name("ml-kem-512", bad_target, SecurityMetric::BrFixed, false)
            .expect("ml-kem-512 preset should exist");
        assert!(!est.meets_target, "target={bad_target} must never report meets_target=true");
    }
}

#[test]
fn certcheck_json_all_formats_reject_untrusted_inputs() {
    let deep_arr = format!("{}0{}", "[".repeat(150), "]".repeat(150));
    let deep_obj = format!("{}0{}", "{\"a\":".repeat(150), "}".repeat(150));
    let short_hex = format!("{{\"cert_blake3\":\"{}\"}}", "a".repeat(63));
    let long_hex = format!("{{\"cert_blake3\":\"{}\"}}", "a".repeat(65));
    let upper_hex = format!("{{\"core_blake3\":\"{}\"}}", "A".repeat(64));

    let payloads: &[(&str, &str)] = &[
        ("empty", ""),
        ("empty_obj", "{}"),
        ("dup_keys", r#"{"version":1,"version":1}"#),
        ("trailing_garbage", r#"{} garbage"#),
        ("unknown_field", r#"{"unknown_field_xyz":true}"#),
        ("deep_array_150", &deep_arr),
        ("deep_object_150", &deep_obj),
        ("neg_and_nan", r#"{"version":-1,"count":NaN}"#),
        ("overflow_and_inf", r#"{"version":1e999,"bound":Infinity}"#),
        ("neg_inf", r#"{"bound":-Infinity}"#),
        ("non_hex_digest", r#"{"cert_blake3":"not_hex","core_blake3":"zzzz"}"#),
        ("hex_63", &short_hex),
        ("hex_65", &long_hex),
        ("hex_upper_64", &upper_hex),
    ];

    let limits = CheckLimits::default();
    for &(label, payload) in payloads {
        assert!(!check_certificate_json(payload).accepted, "v1 accepted {label}");
        assert!(!check_certificate_v2_json(payload).accepted, "v2 accepted {label}");
        assert!(!check_certificate_json_auto(payload, &limits).accepted, "auto accepted {label}");
        assert!(!check_cert_v3_json(payload).accepted, "core_v3 accepted {label}");
        assert!(!check_mac_cert_v3_json(payload).accepted, "core_v3_mac accepted {label}");
        assert!(!check_sim_cert_v3_json(payload).accepted, "core_v3_sim accepted {label}");
        assert!(!check_hybrid_cert_v3_json(payload).accepted, "core_v3_hybrid accepted {label}");
        assert!(!check_correct_cert_v3_json(payload).accepted, "core_v3_correct accepted {label}");
    }
}

#[test]
fn eval_edge_values_no_panic() {
    let opts = EvalOptions {
        allow_io: false,
        max_steps: 2_000,
        ..EvalOptions::default()
    };

    let expr_cases = [
        ("div_zero", "1 / 0"),
        ("mod_zero", "1 % 0"),
        ("shl_neg", "1 << -1"),
        ("shr_neg", "1 >> -1"),
        ("shl_huge", "1 << 5000"),
        ("empty_list_idx", "[][0]"),
        ("empty_set_idx", "{}[\"missing\"]"),
        ("missing_map_key", "{\"a\": 1}[\"missing\"]"),
    ];
    for (label, src) in expr_cases {
        let parsed = parse_expr(src).unwrap_or_else(|e| panic!("{label} failed to parse: {e:?}"));
        let res = eval_expr(None, &parsed, opts.clone());
        assert!(res.is_err(), "{label} should return Err, got {res:?}");
    }

    let test_src = r#"
fn loop_inf(n: Int) -> Int:
  return loop_inf(n + 1)

test "div_zero":
  x = 1 / 0

test "mod_zero":
  x = 1 % 0

test "shl_neg":
  x = 1 << -1

test "shl_huge":
  x = 1 << 5000

test "empty_list_idx":
  x = [][0]

test "deep_recursion":
  x = loop_inf(0)
"#;
    let ast = parse(test_src).expect("eval edge-value test script should parse");
    match run_tests(&ast, opts) {
        Err(_) => {}
        Ok(outcomes) => {
            assert!(!outcomes.is_empty(), "expected test outcomes");
            for outcome in outcomes {
                assert!(
                    !outcome.passed,
                    "edge-value test '{}' unexpectedly passed",
                    outcome.name
                );
            }
        }
    }
}

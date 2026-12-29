#![forbid(unsafe_code)]

//! Phase 11 Step 8 follow-up regressions:
//! - Auto-generated correctness properties run migrated stdlib schemes with `__l0_*` helper
//!   injection, with only the documented failing schemes left under `@no_auto_test`.
//! - Layer-1/Layer-0 audit fixes: STD-08, STD-09, STD-10 (`from_bits`/`pad_10star`), STD-15,
//!   STD-18, STD-19, STD-24.

use proofoven_eval::runner::execute_scheme_auto_properties;
use proofoven_eval::stdlib::call_builtin;
use proofoven_eval::stdlib::crypto::{p256_namespace, p384_namespace, ristretto255_namespace};
use proofoven_eval::stdlib::self_hosted::list_self_hosted_modules;
use proofoven_eval::{EvalOptions, EvalSession, Value, roast_file};
use proofoven_ir::schemes::analyze_all_schemes;
use proofoven_syntax::parse;

/// Schemes that still cannot pass auto-generated correctness in Step 8 and therefore keep
/// `@no_auto_test` with a `TODO(Layer-1/8b)` comment in the stdlib source.
const ALLOWED_NO_AUTO_TEST: &[&str] = &[
    "RSA_OAEP",
    "RSA_PSS",
    "Paillier",
    "OTP",
    "DoubleDES",
    "TripleDES",
    "AES_ECB",
    "AES_CBC_NoMAC",
    "TextbookRSA",
];

fn parse_ok(src: &str) -> proofoven_syntax::SourceFile {
    parse(src).unwrap_or_else(|errs| panic!("parse failed: {errs:?}"))
}

fn eval_expr(src: &str) -> Result<Value, String> {
    let ast = parse_ok(src);
    roast_file(&ast, EvalOptions::default()).map(|r| r.last_value)
}

fn call(name: &str, args: &[Value]) -> Result<Value, String> {
    let mut s = EvalSession::new(EvalOptions {
        seed: 0x5348_4950,
        ..Default::default()
    });
    call_builtin(name, args, &[], &mut s)
}

#[test]
fn stdlib_schemes_auto_properties_with_l0_helpers() {
    let mut tested_auto_names: Vec<String> = Vec::new();
    for spec in list_self_hosted_modules() {
        let ast = parse_ok(spec.source);
        let schemes = analyze_all_schemes(&ast);
        for scheme in &schemes {
            let allowed = ALLOWED_NO_AUTO_TEST.contains(&scheme.name.as_str());
            assert_eq!(
                scheme.no_auto_test, allowed,
                "{}: scheme `{}` @no_auto_test={} but allowlist expects {}",
                spec.file_name, scheme.name, scheme.no_auto_test, allowed
            );
            if allowed {
                // The allowlist must stay paired with an explicit TODO reason in source.
                assert!(
                    spec.source.contains("TODO(Layer-1/8b):"),
                    "{}: missing TODO(Layer-1/8b) reason for allowlisted scheme `{}`",
                    spec.file_name,
                    scheme.name
                );
            }
        }

        let (outcomes, _notes) =
            execute_scheme_auto_properties(&ast, EvalOptions::default()).expect("auto props");
        for outcome in &outcomes {
            assert!(
                outcome.passed,
                "{}: auto-property failed: {} ({:?})",
                spec.file_name, outcome.name, outcome.error
            );
            tested_auto_names.push(outcome.name.clone());
        }
    }

    // The migrated AES family is concrete/typed and must actually exercise generated properties.
    for required in [
        "AES_CTR: SymEnc correctness (auto)",
        "AES_OFB: SymEnc correctness (auto)",
        "AES_CFB: SymEnc correctness (auto)",
        "AES_CMAC: MAC correctness (auto)",
    ] {
        assert!(
            tested_auto_names.iter().any(|n| n == required),
            "expected generated scheme auto-property `{required}` to run; got {tested_auto_names:?}"
        );
    }
}

#[test]
fn std08_to_bytes_validation() {
    for (expr, needle) in [
        (
            "to_bytes_be(1, 0)",
            "byte length must be a positive integer",
        ),
        (
            "to_bytes_be(1, -1)",
            "byte length must be a positive integer",
        ),
        ("to_bytes_be(-5, 1)", "value must be non-negative"),
        ("to_bytes_be(0x1234, 1)", "does not fit in 1 byte(s)"),
        (
            "to_bytes_le(1, 0)",
            "byte length must be a positive integer",
        ),
        (
            "to_bytes_le(1, -1)",
            "byte length must be a positive integer",
        ),
        ("to_bytes_le(-5, 1)", "value must be non-negative"),
        ("to_bytes_le(0x1234, 1)", "does not fit in 1 byte(s)"),
    ] {
        let err = eval_expr(expr).expect_err(&format!("expected error for {expr}"));
        assert!(err.contains(needle), "{expr}: unexpected error {err}");
    }
    assert_eq!(
        call("to_bytes_be", &[Value::Int(0x1234), Value::Int(2)]).unwrap(),
        Value::Bytes(vec![0x12, 0x34])
    );
    assert_eq!(
        call("to_bytes_le", &[Value::Int(0x1234), Value::Int(2)]).unwrap(),
        Value::Bytes(vec![0x34, 0x12])
    );
    assert_eq!(
        call("to_bytes_be", &[Value::Int(0), Value::Int(1)]).unwrap(),
        Value::Bytes(vec![0x00])
    );
}

#[test]
fn std09_xor_bytes_requires_equal_lengths() {
    let err = call(
        "xor_bytes",
        &[Value::Bytes(vec![0x01, 0x02]), Value::Bytes(vec![0x01])],
    )
    .expect_err("unequal xor_bytes must fail");
    assert!(err.contains("equal-length"), "unexpected error: {err}");
    assert_eq!(
        call(
            "xor_bytes",
            &[
                Value::Bytes(vec![0x01, 0x02]),
                Value::Bytes(vec![0x03, 0x04]),
            ],
        )
        .unwrap(),
        Value::Bytes(vec![0x02, 0x06])
    );
    // The `xor` infix operator shares the equal-length contract.
    let err = eval_expr("Hex.decode(\"0102\") xor Hex.decode(\"01\")")
        .expect_err("unequal byte xor must fail");
    assert!(err.contains("equal-length"), "unexpected error: {err}");
}

#[test]
fn std10_from_bits_and_pad_10star_validation() {
    let err = call(
        "from_bits",
        &[Value::List(vec![Value::Int(2), Value::Int(0)])],
    )
    .expect_err("non-bit input must fail");
    assert!(err.contains("0 or 1"), "unexpected error: {err}");
    assert_eq!(
        call(
            "from_bits",
            &[Value::List(vec![
                Value::Int(1),
                Value::Int(0),
                Value::Int(1)
            ])]
        )
        .unwrap(),
        Value::Bytes(vec![0b1010_0000])
    );
    let err = call("pad_10star", &[Value::Bytes(vec![0x01]), Value::Int(-1)])
        .expect_err("negative block size must fail");
    assert!(
        err.contains("block size must be > 0"),
        "unexpected error: {err}"
    );
    assert_eq!(
        call("pad_10star", &[Value::Bytes(vec![0x01]), Value::Int(4)]).unwrap(),
        Value::Bytes(vec![0x01, 0x80, 0x00, 0x00])
    );
}

#[test]
fn std15_elgamal_keygen_rejects_unknown_curves() {
    for bad in [
        Value::Str("foo".to_string()),
        Value::Str("P384".to_string()),
        p384_namespace(),
    ] {
        let err = call("ElGamal.keygen", &[bad]).expect_err("unknown curve must fail");
        assert!(err.contains("unsupported curve"), "unexpected error: {err}");
    }
    // Default, explicit Ristretto255 namespace/string, and P256 namespace/string still work.
    for args in [
        vec![],
        vec![ristretto255_namespace()],
        vec![p256_namespace()],
        vec![Value::Str("Ristretto255".to_string())],
        vec![Value::Str("P256".to_string())],
    ] {
        let kp = call("ElGamal.keygen", &args).expect("valid curve must succeed");
        assert!(matches!(kp, Value::Tuple(_)));
    }
}

#[test]
fn std18_tlp_rejects_invalid_totient() {
    let p = Value::Int(104_729);
    let q = Value::Int(104_743);
    let setup = call("TLP.setup", &[p, q]).expect("setup");
    let Value::Tuple(sp) = setup else {
        unreachable!()
    };
    let (n, phi) = (sp[0].clone(), sp[1].clone());
    let msg = Value::Str("bounded-secret".to_string());

    // Valid trapdoor round-trip.
    let locked = call("TLP.lock", &[msg.clone(), Value::Int(8), n.clone()]).expect("lock");
    let Value::Tuple(ac) = locked else {
        unreachable!()
    };
    let (a, c_enc) = (ac[0].clone(), ac[1].clone());
    assert_eq!(
        call(
            "TLP.trapdoor_unlock",
            &[
                a.clone(),
                c_enc.clone(),
                Value::Int(8),
                n.clone(),
                phi.clone()
            ],
        )
        .unwrap(),
        msg
    );

    // Wrong totient is rejected without exposing a plaintext.
    let phi_plus_2 = Value::Int(phi.as_i128().unwrap() + 2);
    assert_eq!(
        call(
            "TLP.trapdoor_unlock",
            &[
                a.clone(),
                c_enc.clone(),
                Value::Int(8),
                n.clone(),
                phi_plus_2.clone()
            ],
        )
        .unwrap(),
        Value::Unit
    );
    // Even if lock was invoked with the bad phi (which falls back to sequential squaring),
    // trapdoor_unlock with that bad phi must still fail closed.
    let locked_bad = call(
        "TLP.lock",
        &[msg, Value::Int(8), n.clone(), phi_plus_2.clone()],
    )
    .expect("lock with ignored invalid phi");
    let Value::Tuple(ac_bad) = locked_bad else {
        unreachable!()
    };
    assert_eq!(
        call(
            "TLP.trapdoor_unlock",
            &[
                ac_bad[0].clone(),
                ac_bad[1].clone(),
                Value::Int(8),
                n,
                phi_plus_2,
            ],
        )
        .unwrap(),
        Value::Unit
    );
}

#[test]
fn std19_shamir_reconstruct_rejects_empty_shares() {
    let err = call("Shamir.reconstruct", &[Value::List(vec![]), Value::Int(23)])
        .expect_err("empty shares must fail");
    assert!(
        err.contains("at least one share"),
        "unexpected error: {err}"
    );
    let err = eval_expr("Shamir.reconstruct([], 23)").expect_err("empty shares via Oven must fail");
    assert!(
        err.contains("at least one share"),
        "unexpected error: {err}"
    );
}

#[test]
fn std24_threshold_exp_validates_threshold() {
    // Bare `2-of-2` syntax, string form, and explicit (2, 2) remain valid and equivalent.
    let enc_ok = eval_expr(
        r#"
let enc = ElGamal.ThresholdExp(P256, 2-of-2)
assert(enc.curve == "P256")
assert(enc.threshold == "2-of-2")
enc
"#,
    )
    .expect("2-of-2 must succeed");
    let Value::Map(ok_map) = enc_ok else {
        unreachable!()
    };
    assert_eq!(
        ok_map.get("threshold"),
        Some(&Value::Str("2-of-2".to_string()))
    );
    let ns_str = call(
        "ElGamal.ThresholdExp",
        &[p256_namespace(), Value::Str("2-of-2".to_string())],
    )
    .expect("string 2-of-2");
    let ns_pair = call(
        "ElGamal.ThresholdExp",
        &[p256_namespace(), Value::Int(2), Value::Int(2)],
    )
    .expect("2,2 threshold");
    assert_eq!(ns_str, ns_pair);

    for (args, needle) in [
        (
            vec![p256_namespace(), Value::Str("3-of-5".to_string())],
            "unsupported threshold",
        ),
        (
            vec![p256_namespace(), Value::Int(2), Value::Int(3)],
            "unsupported threshold",
        ),
        (
            vec![p256_namespace(), Value::Str("not-a-threshold".to_string())],
            "invalid threshold",
        ),
    ] {
        let err = call("ElGamal.ThresholdExp", &args).expect_err("bad threshold must fail");
        assert!(err.contains(needle), "unexpected error: {err}");
    }
    let err = eval_expr("ElGamal.ThresholdExp(P256, 2-of-3)")
        .expect_err("unsupported bare threshold must fail");
    assert!(
        err.contains("unsupported threshold"),
        "unexpected error: {err}"
    );
}

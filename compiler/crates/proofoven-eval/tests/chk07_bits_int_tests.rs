use num_bigint::BigInt;
use proofoven_eval::stdlib::{dist, try_values_equal, values_equal, values_equal_with_literal};
use proofoven_eval::{roast_file, roast_file_ast_only, EvalOptions, Value};
use proofoven_syntax::parse;
use std::collections::BTreeMap;

fn parse_ok(src: &str) -> proofoven_syntax::SourceFile {
    parse(src).unwrap_or_else(|errs| panic!("parse errors: {errs:?}"))
}

fn roast_both(src: &str) -> (Value, Value) {
    let ast = parse_ok(src);
    let vm = roast_file(&ast, EvalOptions::default())
        .unwrap_or_else(|e| panic!("VM failed: {e}\nsrc:\n{src}"));
    let ast_only = roast_file_ast_only(&ast, EvalOptions::default())
        .unwrap_or_else(|e| panic!("AST failed: {e}\nsrc:\n{src}"));
    assert_eq!(vm.last_value, ast_only.last_value, "VM/AST mismatch for:\n{src}");
    (vm.last_value, ast_only.last_value)
}

fn both_err(src: &str) -> (String, String) {
    let ast = parse_ok(src);
    let vm = roast_file(&ast, EvalOptions::default())
        .expect_err(&format!("expected VM error for:\n{src}"));
    let ast_err = roast_file_ast_only(&ast, EvalOptions::default())
        .expect_err(&format!("expected AST error for:\n{src}"));
    (vm, ast_err)
}

#[test]
fn chk07_pr_coin_literal_comparison_is_about_half_not_zero() {
    let src = r#"
fn coin() -> Bits(1):
  b <-$ Bits(1)
  return b
Pr[coin() == 1]
"#;
    let ast = parse_ok(src);
    for ast_only in [false, true] {
        let mut opts = EvalOptions::default();
        opts.seed = 0x1234;
        opts.default_property_trials = Some(2_000);
        let rep = if ast_only {
            roast_file_ast_only(&ast, opts).unwrap()
        } else {
            roast_file(&ast, opts).unwrap()
        };
        let iv = dist::statistical_interval(&rep.last_value)
            .expect("Pr[...] must produce a statistical interval");
        assert!(
            iv.estimate > 0.40 && iv.estimate < 0.60,
            "Pr[coin() == 1] should be ~0.5, got {} (ast_only={ast_only})",
            iv.estimate
        );
    }
}

#[test]
fn chk07_bits_int_literal_comparisons_and_conversions_work_with_vm_parity() {
    let src = r#"
fn eq_lit(b: Bits(16)) -> Bool:
  return b == 1

fn ne_lit(b: Bits(16)) -> Bool:
  return b != 1

fn lt_lit(b: Bits(16)) -> Bool:
  return b < 0x0102

(
  bits(1, 16) == 1,
  bits(1, 16) != 1,
  eq_lit(bits(1, 16)),
  ne_lit(bits(2, 16)),
  lt_lit(bits(0x0101, 16)),
  int(bits(0x1234, 16)) == 0x1234,
  bits(0x1234, 16) == hex"1234",
  int(bits(0xff, 8)) == 0xff
)
"#;
    let (v, _) = roast_both(src);
    assert_eq!(
        v,
        Value::Tuple(vec![
            Value::Bool(true),
            Value::Bool(false),
            Value::Bool(true),
            Value::Bool(true),
            Value::Bool(true),
            Value::Bool(true),
            Value::Bool(true),
            Value::Bool(true),
        ])
    );
}

#[test]
fn chk07_comparing_a_distribution_with_a_value_errors_with_a_sampling_hint() {
    // Before CHK-07 this compared the distribution object with 0 and Pr[...] reported 0.
    let (vm, ast) = both_err("Pr[uniform(0..2) == 0]");
    for err in [vm, ast] {
        assert!(
            err.contains("distribution") && err.contains("<-$"),
            "expected a sample-first hint, got: {err}"
        );
    }
}

#[test]
fn chk07_runtime_cross_family_equality_and_ordering_error_in_both_engines() {
    for src in [
        "fn f(b: Bits(16), x: Int) -> Bool:\n  return b == x\nf(bits(1, 16), 1)",
        "fn f(b: Bits(16), x: Int) -> Bool:\n  return b != x\nf(bits(1, 16), 1)",
        "fn f(b: Bits(16), x: Int) -> Bool:\n  return b < x\nf(bits(1, 16), 2)",
        "(Hex(\"01\") == 1)",
        "(1 == \"1\")",
        "(1 != \"1\")",
    ] {
        let (vm, ast) = both_err(src);
        for err in [vm, ast] {
            assert!(
                err.contains("cannot compare") && err.contains("int()") && err.contains("bits()"),
                "missing CHK-07 error hint for `{src}`: {err}"
            );
        }
    }
}

#[test]
fn chk07_cross_family_equality_is_defined_or_errors_property() {
    let mut map = BTreeMap::new();
    map.insert("k".to_string(), Value::Int(1));
    let samples = vec![
        Value::Unit,
        Value::Bool(true),
        Value::Byte(1),
        Value::Int(1),
        Value::BigInt(BigInt::from(1)),
        Value::Float(1.0),
        Value::Str("1".to_string()),
        Value::Bytes(vec![1]),
        Value::List(vec![Value::Byte(1)]),
        Value::Tuple(vec![Value::Int(1)]),
        Value::Set(vec![Value::Int(1)]),
        Value::Map(map),
    ];
    for a in &samples {
        for b in &samples {
            match try_values_equal(a, b) {
                Ok(eq) => assert_eq!(
                    eq,
                    values_equal(a, b),
                    "comparable pair must agree with structural equality: {a:?} vs {b:?}"
                ),
                Err(err) => {
                    assert!(
                        err.contains("cannot compare") && err.contains("int()") && err.contains("bits()"),
                        "bad incomparable error for {a:?} vs {b:?}: {err}"
                    );
                    assert!(
                        !values_equal(a, b),
                        "incomparable values must not be structurally equal: {a:?} vs {b:?}"
                    );
                }
            }
        }
    }
    // Literal exception: Bytes/Bits vs integer literal compares as unsigned big-endian integer.
    assert!(values_equal_with_literal(&Value::Bytes(vec![0, 1]), &Value::Int(1)).unwrap());
    assert!(!values_equal_with_literal(&Value::Bytes(vec![0, 1]), &Value::Int(2)).unwrap());
    assert!(values_equal_with_literal(&Value::Bytes(vec![0x01, 0x02]), &Value::BigInt(BigInt::from(0x0102))).unwrap());
    assert!(values_equal_with_literal(&Value::Int(1), &Value::Bytes(vec![0, 1])).unwrap());
}

#[test]
fn chk07_bits_conversion_rejects_negative_and_invalid_width() {
    for src in ["bits(-1, 8)", "bits(1, 0)", "bits(1, 70000)", "bits(256, 8)", "bits(300, 8)", "bits(4096, 12)"] {
        let (vm, ast) = both_err(src);
        assert!(vm.contains("bits(x, n)"), "vm: {vm}");
        assert!(ast.contains("bits(x, n)"), "ast: {ast}");
    }
}

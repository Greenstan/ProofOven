#![forbid(unsafe_code)]

//! Wave 6 / Phase 11 Step 6 prerequisite regressions: EVL-09/10/15/16,
//! STD-10/11, G08, plus Tier C runtime round-trips and derived scheme alias
//! auto-correctness.

use proofoven_eval::{roast_file, roast_file_ast_only, run_tests, EvalOptions, Value};
use proofoven_syntax::{parse, SourceFile};

fn parse_ok(src: &str) -> SourceFile {
    parse(src).unwrap_or_else(|e| panic!("parse failed: {e:?}\n{src}"))
}

fn assert_both(label: &str, src: &str) -> Value {
    let ast = parse_ok(src);
    let vm = roast_file(&ast, EvalOptions::default())
        .unwrap_or_else(|e| panic!("[{label}] VM failed: {e}"));
    let tree = roast_file_ast_only(&ast, EvalOptions::default())
        .unwrap_or_else(|e| panic!("[{label}] AST failed: {e}"));
    assert_eq!(vm.last_value, tree.last_value, "[{label}] VM/AST value mismatch");
    assert_eq!(vm.prints, tree.prints, "[{label}] VM/AST prints mismatch");
    vm.last_value
}

fn assert_both_err(label: &str, src: &str, needle: &str) {
    let ast = parse_ok(src);
    let vm = roast_file(&ast, EvalOptions::default())
        .expect_err(&format!("[{label}] VM unexpectedly succeeded"));
    let tree = roast_file_ast_only(&ast, EvalOptions::default())
        .expect_err(&format!("[{label}] AST unexpectedly succeeded"));
    assert!(vm.contains(needle), "[{label}] VM err missing `{needle}`: {vm}");
    assert!(tree.contains(needle), "[{label}] AST err missing `{needle}`: {tree}");
}

#[test]
fn evl09_floor_division_and_modulo_pair_vm_and_ast() {
    let src = r#"
(-7 / 2, -7 % 2, 7 / -2, 7 % -2, -3 % -5, 3 % -5)
"#;
    let v = assert_both("evl09", src);
    assert_eq!(
        v,
        Value::Tuple(vec![
            Value::Int(-4),
            Value::Int(1),
            Value::Int(-4),
            Value::Int(-1),
            Value::Int(-3),
            Value::Int(-2),
        ])
    );
}

#[test]
fn evl10_explicit_bit_vs_byte_slicing() {
    let src = r#"
fn bits_swap(b: Bits(64)) -> Bits(64):
  lo = b[0 : 32]
  hi = b[32 : 32]
  hi || lo
(hex"0102"[0..1], hex"0102"[0 : 16], hex"0102"[0..2], bits_swap(0x11223344AABBCCDD:64), hex"0102"[0:8])
"#;
    let v = assert_both("evl10", src);
    assert_eq!(
        v,
        Value::Tuple(vec![
            Value::Bytes(vec![0x01]),
            Value::Bytes(vec![0x01, 0x02]),
            Value::Bytes(vec![0x01, 0x02]),
            Value::Bits {
                width: 64,
                bytes: vec![0xAA, 0xBB, 0xCC, 0xDD, 0x11, 0x22, 0x33, 0x44],
            },
            Value::Bytes(vec![0x01]),
        ])
    );
    // Out-of-bounds explicit bit ranges are rejected (no truncating slices).
    assert_both_err(
        "evl10_oob",
        "hex\"01\"[0 : 16]",
        "out of bounds",
    );
}

#[test]
fn evl15_width_bounded_shift_and_rotate_semantics() {
    let src = r#"
(Byte(0x81) << 8, Byte(0x81) >>> 8, Byte(0x81) <<< 8, 1 << 100, 1 <<< 127, 1 << 128)
"#;
    let v = assert_both("evl15", src);
    assert_eq!(
        v,
        Value::Tuple(vec![
            Value::Byte(0),
            Value::Byte(0x81),
            Value::Byte(0x81),
            Value::Int(1i128 << 100),
            Value::Int(i128::MIN),
            Value::Int(0),
        ])
    );
    for (label, expr) in [
        ("neg_int_shl", "1 << -1"),
        ("neg_byte_shl", "Byte(1) << -1"),
        ("neg_byte_rot", "Byte(1) >>> -1"),
        ("neg_bytes_rot", "hex\"01\" <<< -1"),
        ("too_wide_int", "1 << 129"),
        ("too_wide_byte", "Byte(1) << 9"),
        ("too_wide_bytes", "hex\"01\" <<< 9"),
    ] {
        assert_both_err(label, expr, "E_SHIFT_INVALID_COUNT");
    }
}

#[test]
fn evl16_lazy_ranges_bounded_by_max_steps_vm_and_ast() {
    let ok_src = r#"
fn bounded() -> Int:
  n = 0
  for i in 0..1000000000:
    if i == 3:
      break
    n = n + 1
  n
bounded()
"#;
    assert_eq!(assert_both("evl16_lazy", ok_src), Value::Int(3));

    let huge = parse_ok("for i in 0..1000000000:\n  i\n");
    let mut opts = EvalOptions::default();
    opts.max_steps = 2_000;
    let vm_err = roast_file(&huge, opts.clone()).expect_err("VM must hit step limit");
    let tree_err = roast_file_ast_only(&huge, opts).expect_err("AST must hit step limit");
    assert!(vm_err.contains("step limit exceeded"), "{vm_err}");
    assert!(tree_err.contains("step limit exceeded"), "{tree_err}");
}

#[test]
fn g08_reversed_range_is_lazy_and_matches_vm_and_ast() {
    let src = r#"
fn first_reversed() -> Int:
  s = 0
  for i in reversed(0..1000000000):
    if i < 999999997:
      break
    s = s + 1
  s
([ x | x in reversed(0..4) ], [ x | x in reversed(1..=4) ], [ x | x in reversed(4..4) ], first_reversed())
"#;
    assert_eq!(
        assert_both("g08_reversed", src),
        Value::Tuple(vec![
            Value::List(vec![Value::Int(3), Value::Int(2), Value::Int(1), Value::Int(0)]),
            Value::List(vec![Value::Int(4), Value::Int(3), Value::Int(2), Value::Int(1)]),
            Value::List(vec![]),
            Value::Int(3),
        ])
    );
}

#[test]
fn std10_bad_bit_and_chunk_sizes_rejected() {
    for (expr, needle) in [
        ("from_bits([2])", "bits 0 or 1"),
        ("chunks([1, 2], -1)", "non-negative"),
        ("pad_10star(hex\"01\", -1)", "block size must be > 0"),
        ("to_bytes_be(1, -1)", "byte length must be a positive integer"),
    ] {
        assert_both_err(&format!("std10_{expr}"), expr, needle);
    }
}

#[test]
fn std11_gf_wrong_degree_and_reducible_polynomials_rejected() {
    assert_both_err(
        "std11_degree",
        "GF(8, 0x11b)",
        "expected degree 3",
    );
    assert_both_err(
        "std11_reducible",
        "GF(2^8, 0x101)",
        "reducible",
    );
    assert_both_err(
        "std11_high_bit",
        "GF(2^8, 0x211b)",
        "expected degree 8",
    );
    let v = assert_both(
        "std11_valid",
        "(GF(2^8, 0x11b)(0x57) * GF(2^8, 0x11b)(0x83)) == GF(2^8)(0xc1)",
    );
    assert_eq!(v, Value::Bool(true));
}

fn run_fixture_tests(src: &str) -> Vec<proofoven_eval::TestOutcome> {
    let ast = parse_ok(src);
    let outcomes = run_tests(&ast, EvalOptions::default())
        .unwrap_or_else(|e| panic!("test execution failed: {e}"));
    for o in &outcomes {
        assert!(o.passed, "test `{}` failed: {:?}", o.name, o.error);
    }
    outcomes
}

#[test]
fn tier_c_positive_fixtures_roundtrip() {
    for src in [
        include_str!("../../../../tests/phase11_wave6/inverses/caesar_tierc.oven"),
        include_str!("../../../../tests/phase11_wave6/inverses/vigenere_tierc.oven"),
        include_str!("../../../../tests/phase11_wave6/inverses/affine_tierc.oven"),
        include_str!("../../../../tests/phase11_wave6/inverses/feistel_tierc.oven"),
        include_str!("../../../../tests/phase11_wave6/inverses/shift_rows_mixcols.oven"),
        include_str!("../../../../tests/phase11_wave6/inverses/toy_spn_tierc.oven"),
        include_str!("../../../../tests/phase11_wave6/inverses/aes128_tierc.oven"),
    ] {
        run_fixture_tests(src);
    }
}

#[test]
fn derived_scheme_alias_decrypt_is_auto_roundtrip_tested() {
    let src = include_str!("../../../../tests/phase11_wave6/inverses/caesar_scheme_alias.oven");
    let outcomes = run_fixture_tests(src);
    let auto = outcomes
        .iter()
        .find(|o| o.name == "Caesar: SymEnc correctness (auto)")
        .unwrap_or_else(|| panic!("missing auto property: {outcomes:#?}"));
    assert!(auto.passed, "{auto:?}");
}

#[test]
fn tier_c_unsupported_statement_reports_offending_span() {
    let src = r#"
level L1
fn bad(x: Int) -> Int:
  (x + 3) % 10
g = inv(bad)
g(5)
"#;
    let ast = parse_ok(src);
    let err = roast_file(&ast, EvalOptions::default()).expect_err("must fail");
    assert!(err.contains("E_NOT_INVERTIBLE"), "{err}");
    assert!(err.contains("line 4") || err.contains("line 3"), "{err}");
    assert!(err.contains("Z(n)"), "expected hint to type as Z(n): {err}");
}

#[test]
fn inverse_value_is_not_spoofable_by_user_map() {
    let src = r#"
fn add1(x: Int) -> Int:
  return x + 1

fake = {"__type": "Inverse", "target": 1, "display": "fake"}
fake == {"__type": "Inverse", "target": 1, "display": "fake"}
"#;
    assert_eq!(assert_both("inverse_map_equality", src), Value::Bool(true));

    let spoof_call = r#"
fake = {"__type": "Inverse", "target": 1, "display": "fake"}
fake(1)
"#;
    assert_both_err("inverse_spoof_call", spoof_call, "not callable");

    let spoof_inv = r#"
fake = {"__type": "Inverse", "target": 1, "display": "fake"}
inv(fake)(1)
"#;
    assert_both_err("inverse_spoof_inv", spoof_inv, "");

    // A real inverse is a distinct value kind and round-trips through equality.
    let real_src = r#"
fn add1(x: Int) -> Int:
  return x + 1
i = inv(add1)
j = inv(add1)
(i == j, i(4))
"#;
    assert_eq!(
        assert_both("inverse_real_equality", real_src),
        Value::Tuple(vec![Value::Bool(true), Value::Int(3)])
    );
}

#[test]
fn dcl14_sbox_where_bindings_table_and_body() {
    let table_src = r#"
sbox T(x: Int) -> Int where base = 10, inc = 2 = [base, base + inc, base + 2 * inc]

test "sbox table where":
  assert(T(0) == 10)
  assert(T(1) == 12)
  assert(T(2) == 14)
"#;
    let ast = parse_ok(table_src);
    let outcomes = run_tests(&ast, EvalOptions::default()).expect("test run failed");
    assert!(outcomes.iter().all(|o| o.passed), "outcomes: {outcomes:?}");

    let body_src = r#"
sbox Add(x: Int) -> Int where k = 5:
  return x + k

test "sbox body where":
  assert(Add(7) == 12)
"#;
    let ast = parse_ok(body_src);
    let outcomes = run_tests(&ast, EvalOptions::default()).expect("test run failed");
    assert!(outcomes.iter().all(|o| o.passed), "outcomes: {outcomes:?}");

    // Duplicate bindings are rejected at parse time.
    let dup_src = "sbox D(x: Int) -> Int where a = 1, a = 2 = [a, 2]\n";
    let errs = proofoven_syntax::parse(dup_src).expect_err("duplicate binding should fail");
    assert!(
        format!("{errs:?}").contains("duplicate `where` binding"),
        "errs: {errs:?}"
    );
}

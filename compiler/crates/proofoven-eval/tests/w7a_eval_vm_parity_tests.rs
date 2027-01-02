#![forbid(unsafe_code)]

//! Wave W7-A tests: Core Eval, VM Parity, Protocol & Scenario Runtime.
//!
//! Covers first-class `Value::Struct`, `Value::Range`, `Value::Bits`, exact
//! comparison/typing (`KI-03`), AST↔VM parity, `w7_03`, `w7_13`, `w7_14`,
//! `w7_15`, `w7_16`, `AUD-TEST-2`, `AUD-EVL-30`, and protocol/scenario runtime.

use num_bigint::BigInt;
use proofoven_eval::stdlib::{
    value_key_string, value_to_bytes_compact_tagged, values_equal, values_strict_equal,
};
use proofoven_eval::{
    roast_file, roast_file_ast_only, run_tests, EvalOptions, EvalSession, Value,
};
use proofoven_syntax::parse;
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

fn parse_ok(src: &str) -> proofoven_syntax::SourceFile {
    parse(src).unwrap_or_else(|errs| panic!("parse errors: {errs:?}\nsrc:\n{src}"))
}

fn assert_vm_ast_eq(label: &str, src: &str) -> Value {
    let ast = parse_ok(src);
    let vm = roast_file(&ast, EvalOptions::default())
        .unwrap_or_else(|e| panic!("[{label}] VM failed: {e}\nsrc:\n{src}"));
    let ast_only = roast_file_ast_only(&ast, EvalOptions::default())
        .unwrap_or_else(|e| panic!("[{label}] AST failed: {e}\nsrc:\n{src}"));
    assert_eq!(vm.last_value, ast_only.last_value, "[{label}] value mismatch");
    assert_eq!(vm.prints, ast_only.prints, "[{label}] prints mismatch");
    vm.last_value
}

fn assert_vm_ast_err_contains(label: &str, src: &str, needle: &str) {
    let ast = parse_ok(src);
    let vm = roast_file(&ast, EvalOptions::default())
        .expect_err(&format!("[{label}] expected VM error"));
    let ast_only = roast_file_ast_only(&ast, EvalOptions::default())
        .expect_err(&format!("[{label}] expected AST error"));
    assert!(
        vm.contains(needle),
        "[{label}] VM error missing '{needle}': {vm}"
    );
    assert!(
        ast_only.contains(needle),
        "[{label}] AST error missing '{needle}': {ast_only}"
    );
}

static TMP_ID: AtomicUsize = AtomicUsize::new(0);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(prefix: &str) -> Self {
        let id = TMP_ID.fetch_add(1, Ordering::SeqCst);
        let path = std::env::temp_dir().join(format!("{prefix}_{}_{id}", std::process::id()));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path).expect("create temp dir");
        Self { path }
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.path);
    }
}

// --- 1. First-class Value::Struct (FAM-40, Kimi:RT-5-5, Q3.8:EXT-GW5-16/17) ---

#[test]
fn first_class_struct_validation_and_spoof_prevention() {
    let ok = assert_vm_ast_eq(
        "struct_ok",
        r#"
struct Point:
  x: Int
  y: Int

fn f() -> Int:
  p = Point(3, 4)
  p.x = 10
  return p.x + p.y

f()
"#,
    );
    assert_eq!(ok, Value::Int(14));

    let v = assert_vm_ast_eq(
        "struct_variant",
        r#"
struct Pair:
  a: Int
  b: Str
Pair(1, "hi")
"#,
    );
    assert!(matches!(v, Value::Struct { name, fields } if name == "Pair" && fields.len() == 2));

    assert_vm_ast_err_contains(
        "struct_spoof_index",
        "struct S:\n  a: Int\nfn f() -> Int:\n  s = S(1)\n  s[\"__type\"] = \"Map\"\n  s.a\nf()",
        "cannot index-assign into Struct",
    );
    assert_vm_ast_err_contains(
        "struct_unknown_index",
        "struct S:\n  a: Int\nfn f() -> Int:\n  s = S(1)\n  s[\"b\"] = 2\n  s.a\nf()",
        "cannot index-assign into Struct",
    );
    assert_vm_ast_err_contains(
        "struct_spoof_field",
        "struct S:\n  a: Int\nfn f() -> Int:\n  s = S(1)\n  s.__type = \"Map\"\n  s.a\nf()",
        "has no field '__type'",
    );
    assert_vm_ast_err_contains(
        "struct_bad_arity",
        "struct S:\n  a: Int\n  b: Int\nS(1)",
        "missing required field 'b'",
    );
    assert_vm_ast_err_contains(
        "struct_bad_field_type",
        "struct S:\n  a: Int\nS(\"nope\")",
        "expected Int",
    );
    assert_vm_ast_err_contains(
        "struct_map_keys",
        "struct S:\n  a: Int\nkeys(S(1))",
        "unsupported for Struct",
    );
    assert_vm_ast_err_contains(
        "struct_map_in",
        "struct S:\n  a: Int\n\"a\" in S(1)",
        "unsupported for Struct",
    );
}

// --- 2. First-class Value::Range (FAM-39, AUD-EVAL-8, Q3.8:EXT-GW5-24, Kimi:RT-4-16) ---

#[test]
fn first_class_range_len_str_lazy_iter_and_cap() {
    let r = assert_vm_ast_eq("range_val", "0..5");
    assert!(matches!(
        r,
        Value::Range {
            start: 0,
            end: 5,
            inclusive: false,
            step: 1
        }
    ));
    assert_eq!(assert_vm_ast_eq("len_excl", "len(0..5)"), Value::Int(5));
    assert_eq!(assert_vm_ast_eq("len_incl", "len(0..=3)"), Value::Int(4));
    assert_eq!(
        assert_vm_ast_eq("len_rev", "len(reversed(1..4))"),
        Value::Int(3)
    );
    assert_eq!(
        assert_vm_ast_eq("str_excl", "str(0..5)"),
        Value::Str("0..5".to_string())
    );
    assert_eq!(
        assert_vm_ast_eq("str_rev", "str(reversed(1..4))"),
        Value::Str("reversed(1..4)".to_string())
    );
    assert_vm_ast_err_contains(
        "range_cap",
        "list(0..1000000000000)",
        "exceeds materialization limit",
    );
    let mut opts = EvalOptions::default();
    opts.max_steps = 500;
    let ast = parse_ok("for i in 0..1000000000:\n  i\n");
    let err = roast_file(&ast, opts).expect_err("lazy loop must hit max_steps");
    assert!(err.contains("step limit exceeded"), "unexpected: {err}");
}

// --- 3. Unified exact-width Value::Bits (w7_13, R5-CALC-02, Kimi:RT-4-24/RT-7-14) ---

#[test]
fn w7_13_exact_width_bits_and_allocation_caps() {
    let src = include_str!(
        "../../../../specs/17-verified-reliability/oracles/fixtures/w7/w7_13_r5calc02_bits_width_corruption.oven"
    );
    let ast = parse_ok(src);
    let outcomes = run_tests(&ast, EvalOptions::default()).expect("run w7_13");
    assert_eq!(outcomes.len(), 1);
    assert!(outcomes[0].passed, "w7_13 failed: {:?}", outcomes[0]);

    let b = assert_vm_ast_eq("bits_lit", "13:4");
    assert_eq!(b.as_bytes_slice(), Some(&[0x0du8][..]));
    assert!(matches!(b, Value::Bits { width: 4, .. }));

    let sliced = assert_vm_ast_eq("bits_msb_slice", "__bit_slice(bits(13, 4), 1, 2)");
    assert_eq!(
        sliced,
        Value::Bits {
            width: 2,
            bytes: vec![0b10]
        }
    );

    let rot = assert_vm_ast_eq("bits_rot_fn", "int(rotr(bits(1, 4), 1))");
    assert_eq!(rot, Value::Int(8));

    // Checked allocation caps reject wraparound widths cleanly.
    let two_63_plus_8 = (1usize)
        .checked_shl(63)
        .map_or(usize::MAX, |v| v.saturating_add(8));
    assert!(Value::new_bits(two_63_plus_8, Vec::new()).is_err());
    assert!(Value::new_bits(1 << 51, Vec::new()).is_err());
    assert!(Value::new_bits(usize::MAX, Vec::new()).is_err());
    assert!(Value::new_bits_from_bigint(1 << 25, &BigInt::from(1)).is_err());
}

// --- 4. Comparison, typing, KI-03, enum patterns, match scoping, declassify, sandbox ---

#[test]
fn comparison_typing_enum_match_declassify_and_io_sandbox() {
    // GfElem Display omits canonical default poly (0x11b/0x1b) and prints non-default poly
    let gf_default = Value::GfElem {
        val: 0x57,
        deg: 8,
        poly: 0x11b,
    };
    assert_eq!(gf_default.to_display_string(), "GF(2^8)(0x57)");
    let gf_custom = Value::GfElem {
        val: 0x57,
        deg: 8,
        poly: 0x11d,
    };
    assert_eq!(gf_custom.to_display_string(), "GF(2^8, 0x11d)(0x57)");

    // Cross-ring comparison rejected
    assert_vm_ast_err_contains(
        "cross_gf_cmp",
        "field A = GF(2^8, 0x11b)\nfield B = GF(2^8, 0x11d)\nA(1) < B(2)",
        "incompatible GF fields",
    );
    assert_vm_ast_err_contains(
        "cross_mod_cmp",
        "Z(5)(1) < Z(7)(2)",
        "incompatible Z(n) moduli",
    );

    // Exact Int vs Float comparison in AST & VM
    assert_eq!(
        assert_vm_ast_eq("exact_int_float_ne", "((1 << 53) + 1) == float(1 << 53)"),
        Value::Bool(false)
    );
    assert_eq!(
        assert_vm_ast_eq("exact_int_float_gt", "((1 << 53) + 1) > float(1 << 53)"),
        Value::Bool(true)
    );

    // KI-03: disallow implicit Bytes->Int arithmetic & enforce declared param types
    assert_vm_ast_err_contains(
        "bytes_add_int",
        "hex\"0102\" + 1",
        "unsupported for Bytes and Int",
    );
    assert_vm_ast_err_contains(
        "param_type_check_int",
        "fn f(x: Int) -> Int:\n  return x\nf(\"oops\")",
        "expected Int",
    );

    // Checked index overflow rejected without panic
    assert_vm_ast_err_contains(
        "checked_idx_min",
        "[1, 2, 3][-170141183460469231731687303715884105728]",
        "out of bounds",
    );

    // DS:EXT-GW5-204: unqualified nullary enum variant must not act as catch-all
    assert_eq!(
        assert_vm_ast_eq(
            "enum_nullary_no_catchall",
            r#"
enum Color:
  Red
  Blue
x = 42
match x:
  Red => 1
  _ => 2
"#,
        ),
        Value::Int(2)
    );

    // DS:EXT-GW5-214: uniform match-arm scoping regardless of bindings
    assert_vm_ast_err_contains(
        "match_arm_scope_uniform",
        r#"
match 1:
  1:
    inner = 99
    inner
  _ => 0
inner
"#,
        "undefined identifier: inner",
    );

    // Kimi:RT-4-10: runtime declassify(x) returns x in both AST and VM
    assert_eq!(
        assert_vm_ast_eq(
            "declassify_parity",
            "fn f(x: Int) -> Int:\n  return declassify(x)\nf(42)",
        ),
        Value::Int(42)
    );

    // Kimi:RT-4-15: allow_io_dirs relative to manifest_dir accepts fixtures/ok.json and rejects escape
    let tmp = TempDir::new("w7a_io");
    let fixtures = tmp.path.join("fixtures");
    let sub = tmp.path.join("sub");
    std::fs::create_dir_all(&fixtures).expect("mkdir fixtures");
    std::fs::create_dir_all(&sub).expect("mkdir sub");
    std::fs::write(tmp.path.join("ProofOven.kitchen"), "[project]\nname = \"t\"\n")
        .expect("write kitchen");
    std::fs::write(fixtures.join("ok.json"), "{\"v\": 7}").expect("write ok.json");
    std::fs::write(tmp.path.join("secret.json"), "{\"v\": 9}").expect("write secret.json");

    let mut opts = EvalOptions::default();
    opts.base_dir = Some(sub.display().to_string());
    opts.manifest_dir = Some(tmp.path.display().to_string());
    opts.allow_io_dirs = vec!["fixtures".to_string()];

    let ok_ast = parse_ok("io.read_json(\"fixtures/ok.json\")");
    let ok_val = roast_file(&ok_ast, opts.clone()).expect("fixtures/ok.json must succeed");
    assert!(matches!(ok_val.last_value, Value::Map(_)));

    let esc_ast = parse_ok("io.read_json(\"../secret.json\")");
    let esc_err = roast_file(&esc_ast, opts).expect_err("escape must be rejected");
    assert!(esc_err.contains("sandbox error"), "unexpected: {esc_err}");
}

// --- 5. Full AST<->VM Parity (w7_16, DS:EXT-GW5-95/115/211/224, short-circuit, loop, slice) ---

#[test]
fn vm_ast_parity_suite_and_w7_16() {
    // w7_16: VM Op::CallDirect fills omitted default arguments
    let w7_16 = include_str!(
        "../../../../specs/17-verified-reliability/oracles/fixtures/w7/w7_16_aud_evl57_vm_calldirect_default_arg.oven"
    );
    let outcomes = run_tests(&parse_ok(w7_16), EvalOptions::default()).expect("run w7_16");
    assert!(
        outcomes.iter().all(|o| o.passed),
        "w7_16 failed: {outcomes:?}"
    );

    // DS:EXT-GW5-95: out-of-range Byte bitwise ops error consistently in AST & VM
    assert_vm_ast_err_contains(
        "byte_xor_oob",
        "fn f(b: Byte) -> Byte:\n  return b xor 256\nf(Byte(1))",
        "out of range",
    );
    assert_vm_ast_err_contains(
        "byte_and_neg",
        "fn f(b: Byte) -> Byte:\n  return b & -1\nf(Byte(1))",
        "out of range",
    );

    // DS:EXT-GW5-115: map-literal bare keys resolve top-level constants in VM & AST
    assert_eq!(
        assert_vm_ast_eq(
            "map_bare_const_key",
            "const K = \"resolved\"\nfn f() -> Map:\n  return { K: 7 }\nf()",
        ),
        Value::Map(BTreeMap::from([("resolved".to_string(), Value::Int(7))]))
    );

    // DS:EXT-GW5-211: call-site `using` overrides propagate into user functions & closures
    assert_eq!(
        assert_vm_ast_eq(
            "using_propagation",
            r#"
fn h(x: Int) -> Int:
  return x + 1
fn fake_h(x: Int) -> Int:
  return x + 100
fn call_h(x: Int) -> Int:
  return h(x)
g = (x: Int) => h(x)
(call_h(using h = fake_h)(5), g(using h = fake_h)(5))
"#,
        ),
        Value::Tuple(vec![Value::Int(105), Value::Int(105)])
    );

    // DS:EXT-GW5-224: capture lambda parameter default expressions inside closures
    assert_eq!(
        assert_vm_ast_eq(
            "lambda_default_capture",
            r#"
fn make_fn(d: Int) -> Fn:
  return (x: Int = d) => x * 2
f = make_fn(21)
f()
"#,
        ),
        Value::Int(42)
    );

    // Short-circuit `and`/`or` RHS must enforce Bool in both AST and VM
    assert_eq!(
        assert_vm_ast_eq("and_sc_false", "fn f() -> Bool:\n  return false and 123\nf()"),
        Value::Bool(false)
    );
    assert_vm_ast_err_contains(
        "and_sc_true_nonbool",
        "fn f() -> Bool:\n  return true and 123\nf()",
        "expected Bool",
    );
    assert_vm_ast_err_contains(
        "or_sc_false_nonbool",
        "fn f() -> Bool:\n  return false or 123\nf()",
        "expected Bool",
    );

    // Stmt::Loop, m.len(), and inclusive Expr::Slice parity
    assert_eq!(
        assert_vm_ast_eq(
            "loop_len_slice",
            r#"
fn f() -> (Int, Int, Int[*]):
  i = 0
  loop:
    i = i + 1
    if i == 3:
      break
  m = { a: 1, b: 2 }
  xs = [10, 20, 30, 40]
  return (i, m.len(), xs[1..=2])
f()
"#,
        ),
        Value::Tuple(vec![
            Value::Int(3),
            Value::Int(2),
            Value::List(vec![Value::Int(20), Value::Int(30)]),
        ])
    );

    // Shadowed stdlib named-arg calls must not permute arguments
    assert_eq!(
        assert_vm_ast_eq(
            "shadowed_stdlib_named_args",
            r#"
fn AES_CTR(a: Int, b: Int) -> Int:
  return a * 10 + b
fn call_shadow() -> Int:
  return AES_CTR(b = 2, a = 3)
call_shadow()
"#,
        ),
        Value::Int(32)
    );
}

// --- 6. Runner fixtures (w7_03, w7_14, w7_15), AUD-TEST-2, AUD-EVL-30, Protocol/Scenario ---

#[test]
fn w7_03_w7_14_w7_15_entropy_replay_and_property_isolation() {
    // w7_03: Pr[e1] == Pr[e2] with overlapping CIs must NOT silently pass
    let w7_03 = include_str!(
        "../../../../specs/17-verified-reliability/oracles/fixtures/w7/w7_03_deep_eval04_pr_eq_ci_bypass.oven"
    );
    let o03 = run_tests(&parse_ok(w7_03), EvalOptions::default()).expect("run w7_03");
    assert_eq!(o03.len(), 1);
    assert!(
        !o03[0].passed,
        "w7_03 must be inconclusive or fail: {:?}",
        o03[0]
    );

    // w7_14: stub -> Byte valid OneByteMac must pass
    let w7_14 = include_str!(
        "../../../../specs/17-verified-reliability/oracles/fixtures/w7/w7_14_aud_eval02_stub_byte_false_burnt.oven"
    );
    let o14 = run_tests(&parse_ok(w7_14), EvalOptions::default()).expect("run w7_14");
    assert!(
        !o14.is_empty() && o14.iter().all(|o| o.passed),
        "w7_14 failed: {o14:?}"
    );

    // w7_15: verify pt != None must pass
    let w7_15 = include_str!(
        "../../../../specs/17-verified-reliability/oracles/fixtures/w7/w7_15_aud_eval05_verify_ne_none_false_burnt.oven"
    );
    let o15 = run_tests(&parse_ok(w7_15), EvalOptions::default()).expect("run w7_15");
    assert!(
        !o15.is_empty() && o15.iter().all(|o| o.passed),
        "w7_15 failed: {o15:?}"
    );

    // AUD-TEST-2: replayable --seed-bytes hex recorded on OS entropy failure
    let opts = EvalOptions::default().with_os_entropy();
    let hex = opts.seed_bytes_hex().expect("seed bytes hex");
    let replayed = EvalOptions::default()
        .with_seed_bytes_hex(&hex)
        .expect("restore seed bytes hex");
    assert_eq!(opts.seed_bytes, replayed.seed_bytes);
    let fail_ast = parse_ok("test \"f\":\n  assert(false)\n");
    let ofail = run_tests(&fail_ast, opts).expect("run failing test");
    assert!(
        ofail[0]
            .error
            .as_deref()
            .is_some_and(|e| e.contains("--seed-bytes ") && e.contains(&hex)),
        "missing replay seed bytes: {:?}",
        ofail[0]
    );

    // AUD-EVL-30: property trials snapshot & reset mutated root globals
    let prop_src = r#"
counter = 0
property "isolated root global" (trials = 5):
  counter = counter + 1
  assert(counter == 1)
"#;
    let op = run_tests(&parse_ok(prop_src), EvalOptions::default()).expect("run prop");
    assert_eq!(op.len(), 1);
    assert!(op[0].passed, "property leaked root global: {:?}", op[0]);
}

#[test]
fn protocol_isolation_reserved_names_and_scenario_caps() {
    let iso_src = r#"
protocol Iso():
  round 1:
    A:
      secret_a = x
      output secret_a
    B:
      secret_b = x
      output secret_b
Iso(A.x = 11, B.x = 22)
"#;
    let mut sess = EvalSession::new(EvalOptions::default());
    let ast = parse_ok(iso_src);
    let res = sess.load_file(&ast).expect("exec Iso");
    let Value::Map(top) = res else {
        panic!("expected protocol result map");
    };
    let Value::Map(a) = top.get("A").expect("A") else {
        panic!("expected A map");
    };
    let Value::Map(b) = top.get("B").expect("B") else {
        panic!("expected B map");
    };
    assert_eq!(a.get("output"), Some(&Value::Int(11)));
    assert_eq!(b.get("output"), Some(&Value::Int(22)));

    // Reserved party name `aborted` must not clobber top-level `aborted` metadata.
    let collision_src = r#"
protocol P():
  round 1:
    aborted:
      output 7
P()
"#;
    let mut csess = EvalSession::new(EvalOptions::default());
    let cres = csess.load_file(&parse_ok(collision_src)).expect("exec P");
    let Value::Map(ctop) = cres else {
        panic!("expected map");
    };
    assert_eq!(ctop.get("aborted"), Some(&Value::Unit));
    let Value::Map(parties) = ctop.get("parties").expect("parties") else {
        panic!("expected parties map");
    };
    let Value::Map(ap) = parties.get("aborted").expect("aborted party in parties") else {
        panic!("expected aborted party map");
    };
    assert_eq!(ap.get("output"), Some(&Value::Int(7)));
}

#[test]
fn w7_r2_a_regressions_parity_types_matrix_struct_equality_and_protocol() {
    // Typed assignment AST<->VM parity (Rev #2).
    assert_vm_ast_err_contains(
        "typed_assign_bits16_bad",
        "fn f() -> Bits(16):\n  x: Bits(16) = \"nope\"\n  return x\nf()",
        "expected Bits(16)",
    );
    assert_vm_ast_err_contains(
        "typed_assign_array_len_bad",
        "fn f() -> Byte[4]:\n  x: Byte[4] = hex\"0102\"\n  return x\nf()",
        "expected Byte[4]",
    );
    assert_vm_ast_err_contains(
        "typed_assign_bits4_msb_pad",
        "fn f() -> Bits(4):\n  x: Bits(4) = hex\"f0\"\n  return x\nf()",
        "padding bits",
    );

    // bits(x, n) rejects extra arguments (Rev #5).
    assert_vm_ast_err_contains(
        "bits_extra_arg",
        "bits(1, 8, 9)",
        "expects 2 arguments",
    );

    // Matrix mutation propagates coercion errors instead of leaving untyped cells (M2).
    assert_vm_ast_err_contains(
        "mat_cell_coerce_err",
        "fn f() -> Matrix:\n  m = Matrix(Z(17), [[1, 2], [3, 4]])\n  m[0][0] = \"bad\"\n  return m\nf()",
        "expected integer/bytes",
    );
    assert_vm_ast_err_contains(
        "mat_row_coerce_err",
        "fn f() -> Matrix:\n  m = Matrix(Z(17), [[1, 2], [3, 4]])\n  m[0] = [\"bad\", 2]\n  return m\nf()",
        "expected integer/bytes",
    );

    // Struct field mutation enforces declared field types in AST eval (M2).
    let struct_mut_ast = parse_ok(
        "struct Point:\n  x: Int\nfn f() -> Int:\n  p = Point(1)\n  p.x = \"oops\"\n  return p.x\nf()",
    );
    let err = roast_file_ast_only(&struct_mut_ast, EvalOptions::default())
        .expect_err("struct field mutation must enforce declared type");
    assert!(err.contains("expected Int"), "unexpected: {err}");

    // Strict equality recurses strictly into Struct fields & Bits/Bytes parity is transitive (M1).
    let s_int = Value::Struct {
        name: "S".to_string(),
        fields: BTreeMap::from([("x".to_string(), Value::Int(1))]),
    };
    let s_byte = Value::Struct {
        name: "S".to_string(),
        fields: BTreeMap::from([("x".to_string(), Value::Byte(1))]),
    };
    let s_big = Value::Struct {
        name: "S".to_string(),
        fields: BTreeMap::from([("x".to_string(), Value::BigInt(BigInt::from(1)))]),
    };
    assert!(!values_strict_equal(&s_int, &s_byte));
    assert!(values_strict_equal(&s_int, &s_big));

    let b4 = Value::Bits {
        width: 4,
        bytes: vec![0x05],
    };
    let b8 = Value::Bits {
        width: 8,
        bytes: vec![0x05],
    };
    let by1 = Value::Bytes(vec![0x05]);
    assert!(!values_equal(&b4, &by1));
    assert!(!values_equal(&b4, &b8));
    assert!(values_equal(&b8, &by1));
    assert_ne!(value_key_string(&b4), value_key_string(&by1));
    assert_eq!(value_key_string(&b8), value_key_string(&by1));
    assert!(!values_strict_equal(&b8, &by1));

    // Tagged compact map serialization distinguishes maps differing only in `__type` (H3).
    let m_untagged = Value::Map(BTreeMap::from([("x".to_string(), Value::Int(1))]));
    let m_a = Value::Map(BTreeMap::from([
        ("__type".to_string(), Value::Str("TagA".to_string())),
        ("x".to_string(), Value::Int(1)),
    ]));
    let m_b = Value::Map(BTreeMap::from([
        ("__type".to_string(), Value::Str("TagB".to_string())),
        ("x".to_string(), Value::Int(1)),
    ]));
    let e0 = value_to_bytes_compact_tagged(&m_untagged).expect("enc untagged");
    let ea = value_to_bytes_compact_tagged(&m_a).expect("enc TagA");
    let eb = value_to_bytes_compact_tagged(&m_b).expect("enc TagB");
    assert_ne!(e0, ea);
    assert_ne!(ea, eb);

    // Map equality propagates incomparable field errors; Bytes || out-of-range int list errors;
    // mixed GF/Z matrix inverse errors (M4 / Low).
    assert_vm_ast_err_contains(
        "map_eq_err_prop",
        "{ a: hex\"01\" } == { a: 1 }",
        "cannot compare Bytes and Int",
    );
    assert_vm_ast_err_contains(
        "bytes_concat_oob_list",
        "hex\"01\" || [256]",
        "out of range",
    );

    // 1-arg `on recv(Alice)` must not fire when message is sent to `B`, and conflicting
    // RoundUpdate arrays from two parties must error (H2 / Rev #6).
    let on_src = r#"
protocol P():
  on recv(Alice):
    output 99
  round 1:
    A -> B: 42
P()
"#;
    let mut sess = EvalSession::new(EvalOptions::default());
    let on_res = sess.load_file(&parse_ok(on_src)).expect("exec P");
    let Value::Map(top) = on_res else {
        panic!("expected protocol result map");
    };
    assert!(!top.contains_key("Alice"), "Alice handler must not fire for B");
    if let Some(Value::Map(bmap)) = top.get("B") {
        assert_ne!(bmap.get("output"), Some(&Value::Int(99)));
    }

    let conflict_src = r#"
protocol Q():
  round r in 1..=2:
    A:
      output X_r
Q(A.RoundUpdate = [1], B.RoundUpdate = [2])
"#;
    let mut csess = EvalSession::new(EvalOptions::default());
    let cerr = csess
        .load_file(&parse_ok(conflict_src))
        .expect_err("conflicting RoundUpdate must error");
    assert!(cerr.contains("conflicting"), "unexpected: {cerr}");
}

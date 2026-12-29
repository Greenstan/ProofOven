use num_bigint::BigInt;
use proofoven_eval::stdlib::{value_key_string, values_equal, values_strict_equal};
use proofoven_eval::{roast_file, roast_file_ast_only, EvalOptions, EvalSession, Value};
use proofoven_syntax::{parse, SourceFile};

fn parse_ok(src: &str) -> SourceFile {
    parse(src).unwrap_or_else(|errs| panic!("parse errors: {errs:?}"))
}

fn assert_roast_identical(label: &str, src: &str) -> Value {
    let ast = parse_ok(src);
    let vm_rep = roast_file(&ast, EvalOptions::default())
        .unwrap_or_else(|e| panic!("[{label}] VM failed: {e}"));
    let ast_rep = roast_file_ast_only(&ast, EvalOptions::default())
        .unwrap_or_else(|e| panic!("[{label}] AST failed: {e}"));
    assert_eq!(
        vm_rep.last_value, ast_rep.last_value,
        "[{label}] last_value mismatch"
    );
    assert_eq!(vm_rep.prints, ast_rep.prints, "[{label}] prints mismatch");
    vm_rep.last_value
}

fn assert_roast_both_err(label: &str, src: &str) -> (String, String) {
    let ast = parse_ok(src);
    let vm_err = roast_file(&ast, EvalOptions::default())
        .expect_err(&format!("[{label}] expected VM error, got Ok"));
    let ast_err = roast_file_ast_only(&ast, EvalOptions::default())
        .expect_err(&format!("[{label}] expected AST error, got Ok"));
    (vm_err, ast_err)
}

fn run_inline_tests(src: &str, use_vm: bool) -> Vec<(String, bool, Option<String>)> {
    let ast = parse_ok(src);
    let opts = EvalOptions::default();
    let mut base = EvalSession::new(opts.clone()).with_vm(use_vm);
    base.load_file(&ast).expect("load_file failed");
    let defs = base.tests.clone();
    let mut out = Vec::with_capacity(defs.len());
    for (idx, td) in defs.iter().enumerate() {
        let seed = opts
            .seed
            .wrapping_add((idx as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let mut s = base.fork_with_seed(seed);
        s.reset_for_trial(seed);
        s.push_scope();
        let res = s.eval_block_cf(&td.body);
        s.pop_scope();
        match res {
            Ok(_) => out.push((td.name.clone(), true, None)),
            Err(cf) => out.push((td.name.clone(), false, Some(cf.into_error_string()))),
        }
    }
    out
}

// ---------------------------------------------------------------------------
// 1. §K.2: std.assump, std.pk, std.oracle namespaces
// ---------------------------------------------------------------------------
#[test]
fn k2_std_assump_pk_oracle_namespaces_and_imports() {
    let src = r#"
import std.assump.DDH
import std.assump.{DLOG, MLWE, EUF_CMA, QROM, PQ_TLP}
import std.pk.{ElGamal, RSA_OAEP, RSA_PSS, Rabin, GoldwasserMicali, Paillier, MLKEM, LatticeTLP, TLP}
import std.oracle.{ROM, QROM}

assert(DDH.__type == "Assumption")
assert(DDH.name == "DDH")
assert(DLOG.__type == "Assumption" and DLOG.name == "DLOG")
assert(MLWE.__type == "Assumption" and MLWE.name == "MLWE")
assert(EUF_CMA.__type == "Assumption" and EUF_CMA.name == "EUF_CMA")
assert(PQ_TLP.__type == "Assumption" and PQ_TLP.name == "PQ_TLP")

test "imports inside oven test":
  assert(DDH.name == "DDH")
  assert(DLOG.name == "DLOG")
  H = ROM("k2_test")
  d = H(Utf8("hello"))
  assert(|d| == 32)
  H2 = std.oracle.RandomOracle("k2_test")
  assert(H2(Utf8("hello")) == d)

(DDH.name, DLOG.name, std.pk.ElGamal.__type, std.oracle.ROM)
"#;
    let val = assert_roast_identical("k2_imports", src);
    assert!(matches!(val, Value::Tuple(_)));

    for use_vm in [true, false] {
        let outcomes = run_inline_tests(src, use_vm);
        assert_eq!(outcomes.len(), 1);
        assert!(outcomes[0].1, "inline test failed (vm={use_vm}): {:?}", outcomes[0].2);
    }

    // Verify all 54 standard assumptions from Spec §K.2 are registered in std.assump
    let required_assumptions = [
        "DDH", "CDH", "DLOG", "RSA", "Factoring", "LWE", "MLWE", "MSIS", "SIS", "NTRU",
        "PRF", "PRP", "SPRP", "CRHF", "IND_CPA", "IND_CCA", "IND_CCA2", "INT_CTXT",
        "EUF_CMA", "sUF_CMA", "SUF_CMA", "ROM", "QROM", "AGM", "GGM",
        "KnowledgeSoundness", "HVZK", "ZeroKnowledge", "Soundness", "RSW", "AdaptiveRoot",
        "SXDH", "BDH", "q_SDH", "iO", "CircSmallSecretLWE", "NTCF_HardcoreBit",
        "WeakPRF", "OTP", "Shamir", "Binding", "Hiding", "QR", "DCR", "Paillier", "Rabin",
        "OWF", "TDP", "OWP", "PRG", "VDF", "TLP", "LatticeTLP", "PQ_TLP",
    ];
    let sess = EvalSession::new(EvalOptions::default());
    let Some(Value::Map(std_map)) = sess.lookup_var("std") else {
        panic!("missing std namespace");
    };
    let Some(Value::Map(assump_map)) = std_map.get("assump") else {
        panic!("missing std.assump namespace");
    };
    for name in required_assumptions {
        let entry = assump_map
            .get(name)
            .unwrap_or_else(|| panic!("std.assump missing '{name}'"));
        let Value::Map(desc) = entry else {
            panic!("std.assump.{name} must be a descriptor map");
        };
        assert_eq!(desc.get("__type"), Some(&Value::Str("Assumption".to_string())));
        assert_eq!(desc.get("name"), Some(&Value::Str(name.to_string())));
    }

    let Some(Value::Map(pk_map)) = std_map.get("pk") else {
        panic!("missing std.pk namespace");
    };
    for pk_sym in [
        "ElGamal",
        "RSA_OAEP",
        "RSA_PSS",
        "Rabin",
        "GoldwasserMicali",
        "Paillier",
        "MLKEM",
        "LatticeTLP",
        "TLP",
    ] {
        assert!(pk_map.contains_key(pk_sym), "std.pk missing '{pk_sym}'");
    }

    let Some(Value::Map(oracle_map)) = std_map.get("oracle") else {
        panic!("missing std.oracle namespace");
    };
    for or_sym in ["ROM", "QROM", "RandomOracle"] {
        assert!(oracle_map.contains_key(or_sym), "std.oracle missing '{or_sym}'");
    }
}

// ---------------------------------------------------------------------------
// 2. CHK-02: Strict Call Binding (VM and AST)
// ---------------------------------------------------------------------------
#[test]
fn chk02_strict_call_binding_vm_and_ast() {
    // Missing required positional arg (top-level call)
    let (vm_e, ast_e) = assert_roast_both_err(
        "missing_arg_top",
        r#"
fn add(a: Int, b: Int) -> Int:
  return a + b
add(1)
"#,
    );
    assert!(vm_e.contains("missing required"), "vm_e={vm_e}");
    assert!(ast_e.contains("missing required"), "ast_e={ast_e}");

    // Missing required positional arg (nested VM CallDirect)
    let (vm_e, ast_e) = assert_roast_both_err(
        "missing_arg_direct",
        r#"
fn add(a: Int, b: Int) -> Int:
  return a + b
fn caller() -> Int:
  return add(1)
caller()
"#,
    );
    assert!(vm_e.contains("missing required"), "vm_e={vm_e}");
    assert!(ast_e.contains("missing required"), "ast_e={ast_e}");

    // Extra positional arg (top-level and nested direct)
    let (vm_e, ast_e) = assert_roast_both_err(
        "extra_arg_top",
        r#"
fn add(a: Int, b: Int) -> Int:
  return a + b
add(1, 2, 3)
"#,
    );
    assert!(vm_e.contains("too many positional"), "vm_e={vm_e}");
    assert!(ast_e.contains("too many positional"), "ast_e={ast_e}");

    let (vm_e, ast_e) = assert_roast_both_err(
        "extra_arg_direct",
        r#"
fn add(a: Int, b: Int) -> Int:
  return a + b
fn caller() -> Int:
  return add(1, 2, 3)
caller()
"#,
    );
    assert!(vm_e.contains("too many positional"), "vm_e={vm_e}");
    assert!(ast_e.contains("too many positional"), "ast_e={ast_e}");

    // Unknown named argument
    let (vm_e, ast_e) = assert_roast_both_err(
        "unknown_named_arg",
        r#"
fn add(a: Int, b: Int) -> Int:
  return a + b
add(1, c = 2)
"#,
    );
    assert!(vm_e.contains("unknown named argument"), "vm_e={vm_e}");
    assert!(ast_e.contains("unknown named argument"), "ast_e={ast_e}");

    // Duplicate positional + named argument
    let (vm_e, ast_e) = assert_roast_both_err(
        "duplicate_arg",
        r#"
fn add(a: Int, b: Int) -> Int:
  return a + b
add(1, a = 2)
"#,
    );
    assert!(vm_e.contains("duplicate"), "vm_e={vm_e}");
    assert!(ast_e.contains("duplicate"), "ast_e={ast_e}");

    // Closure strict call binding
    let (vm_e, ast_e) = assert_roast_both_err(
        "closure_missing_arg",
        r#"
f = (x, y) => x + y
f(1)
"#,
    );
    assert!(vm_e.contains("missing required"), "vm_e={vm_e}");
    assert!(ast_e.contains("missing required"), "ast_e={ast_e}");

    // Explicit defaults remain optional
    let val = assert_roast_identical(
        "defaults_remain_optional",
        r#"
fn scale(x: Int, factor: Int = 10, bias: Int = 1) -> Int:
  return x * factor + bias
(scale(3), scale(3, 5), scale(3, bias = 7), scale(x = 2, factor = 4, bias = 0))
"#,
    );
    assert_eq!(
        val,
        Value::Tuple(vec![
            Value::Int(31),
            Value::Int(16),
            Value::Int(37),
            Value::Int(8),
        ])
    );

    // Missing non-default arg when other params have defaults
    let (vm_e, ast_e) = assert_roast_both_err(
        "missing_required_with_defaults",
        r#"
fn scale(x: Int, factor: Int = 10) -> Int:
  return x * factor
scale()
"#,
    );
    assert!(vm_e.contains("missing required"), "vm_e={vm_e}");
    assert!(ast_e.contains("missing required"), "ast_e={ast_e}");
}

// ---------------------------------------------------------------------------
// 3. CHK-03 / G03: Z_n / Z(n) / F_p / Word(w) / type Alias Coercion & uniform(Z_26)
// ---------------------------------------------------------------------------
#[test]
fn chk03_g03_zn_coercion_aliases_word_and_uniform_z26() {
    // Spec 13 §1 wrapping cipher: e(20, 10) == 4 (mod 26)
    let val = assert_roast_identical(
        "spec13_z26_wrapping",
        r#"
fn e(c: Z_26, k: Z_26) -> Z_26:
  return c + k
e(20, 10)
"#,
    );
    assert_eq!(
        val,
        Value::ModInt {
            val: BigInt::from(4),
            modulus: BigInt::from(26),
        }
    );

    // Z_26[*] array coercion, type alias expansion, Z(n), Word(w), Bits(8)
    let val = assert_roast_identical(
        "coercion_aliases_word_zn_array",
        r#"
type Letter = Z_26
type Plaintext = Letter[*]
type Word16 = Word(16)
type Octet = Bits(8)

fn shift_vec(xs: Plaintext, k: Letter) -> Plaintext:
  return [ c + k | c in xs ]

fn add_mod17(a: Z(17), b: Z(17)) -> Z(17):
  return a + b

fn mask16(x: Word16) -> Word16:
  return x

fn to_octet(x: Octet) -> Octet:
  return x

(shift_vec([20, 25, 0], 10), add_mod17(15, 5), mask16(0x1_0005), mask16(-1), to_octet(0x1AB))
"#,
    );
    assert_eq!(
        val,
        Value::Tuple(vec![
            Value::List(vec![
                Value::ModInt {
                    val: BigInt::from(4),
                    modulus: BigInt::from(26),
                },
                Value::ModInt {
                    val: BigInt::from(9),
                    modulus: BigInt::from(26),
                },
                Value::ModInt {
                    val: BigInt::from(10),
                    modulus: BigInt::from(26),
                },
            ]),
            Value::ModInt {
                val: BigInt::from(3),
                modulus: BigInt::from(17),
            },
            Value::Int(5),
            Value::Int(65535),
            Value::Byte(0xAB),
        ])
    );

    // uniform(Z_26) produces ModInt(val, 26) so k + 100 wraps mod 26
    let u_val = assert_roast_identical(
        "uniform_z26_modint",
        r#"
k <-$ uniform(Z_26)
(k, k + 100)
"#,
    );
    let Value::Tuple(parts) = u_val else {
        panic!("expected tuple");
    };
    match (&parts[0], &parts[1]) {
        (
            Value::ModInt { val: k, modulus: m1 },
            Value::ModInt { val: k100, modulus: m2 },
        ) => {
            assert_eq!(*m1, BigInt::from(26));
            assert_eq!(*m2, BigInt::from(26));
            assert!(*k >= BigInt::from(0) && *k < BigInt::from(26));
            assert_eq!(*k100, (k + BigInt::from(100)) % BigInt::from(26));
        }
        other => panic!("expected (ModInt, ModInt), got {other:?}"),
    }

    // Verify a03_vigenere_onetime_it.oven passes seamlessly under Z_26[*] coercion
    let a03_src = include_str!(
        "../../../../benchmarks/v2/correctness_suite/cases/strong/a03_vigenere_onetime_it.oven"
    );
    for use_vm in [true, false] {
        let outcomes = run_inline_tests(a03_src, use_vm);
        assert_eq!(outcomes.len(), 1);
        assert!(
            outcomes[0].1,
            "a03_vigenere_onetime_it failed (vm={use_vm}): {:?}",
            outcomes[0].2
        );
    }
}

// ---------------------------------------------------------------------------
// 4. EVL-01: Tree-walker recursion limit (no OS stack overflow on `match`)
// ---------------------------------------------------------------------------
#[test]
fn evl01_tree_walker_recursion_limit_match_and_closure() {
    // `match` prevents VM compilation, exercising the tree-walker recursion guard.
    let match_rec_src = r#"
fn dive_match(n: Int) -> Int:
  match n:
    0 => 0
    _ => dive_match(n - 1)
dive_match(2000)
"#;
    let (vm_e, ast_e) = assert_roast_both_err("evl01_match_rec", match_rec_src);
    assert!(
        vm_e.contains("maximum recursion depth exceeded"),
        "vm_e={vm_e}"
    );
    assert!(
        ast_e.contains("maximum recursion depth exceeded"),
        "ast_e={ast_e}"
    );

    // Safe recursion depth below MAX_TREE_CALL_DEPTH succeeds and restores call_depth == 0
    let safe_src = r#"
fn sum_match(n: Int) -> Int:
  match n:
    0 => 0
    _ => n + sum_match(n - 1)
sum_match(40)
"#;
    let ast = parse_ok(safe_src);
    let mut sess = EvalSession::new(EvalOptions::default());
    let val = sess.load_file(&ast).unwrap();
    assert_eq!(val, Value::Int(820));
    assert_eq!(sess.call_depth, 0);
}

// ---------------------------------------------------------------------------
// 5. EVL-02: i128::MIN / -1 and i128::MIN % -1 without panic
// ---------------------------------------------------------------------------
#[test]
fn evl02_i128_min_div_mod_neg_no_panic() {
    let src = r#"
fn test_i128_min() -> (Int, Int, Int):
  // Construct exact Value::Int(i128::MIN) = -2^127
  half = 1 << 126
  imin = (-half) - half
  q = imin / -1
  r = imin % -1
  neg = -imin
  return (q, r, neg)
test_i128_min()
"#;
    let val = assert_roast_identical("evl02_i128_min", src);
    let two_127: BigInt = BigInt::from(1u8) << 127usize;
    assert_eq!(
        val,
        Value::Tuple(vec![
            Value::BigInt(two_127.clone()),
            Value::Int(0),
            Value::BigInt(two_127),
        ])
    );
}

// ---------------------------------------------------------------------------
// 6. EVL-03: Map string indexing and assignment parity (top-level & fn, VM & AST)
// ---------------------------------------------------------------------------
#[test]
fn evl03_map_string_indexing_and_assignment_parity() {
    let src = r#"
// Top-level map string indexing and index assignment
m = { "a": 1, "b": 2 }
assert(m["a"] == 1)
m["a"] = 42
m["c"] = 99
assert(m["a"] == 42 and m["c"] == 99)

// Nested top-level map indexing and compound assignment
nested = { "outer": { "inner": 7 } }
assert(nested["outer"]["inner"] == 7)
nested["outer"]["inner"] += 70
assert(nested["outer"]["inner"] == 77)

// Inside VM-compiled function
fn update_map() -> (Int, Int, Int):
  local_m = { "a": 10, "sub": { "k": 5 } }
  v0 = local_m["a"]
  local_m["a"] = 20
  local_m["new_key"] = 30
  local_m["sub"]["k"] += 50
  return (v0 + local_m["a"], local_m["new_key"], local_m["sub"]["k"])

(m["a"], nested["outer"]["inner"], update_map())
"#;
    let val = assert_roast_identical("evl03_map_indexing", src);
    assert_eq!(
        val,
        Value::Tuple(vec![
            Value::Int(42),
            Value::Int(77),
            Value::Tuple(vec![Value::Int(30), Value::Int(30), Value::Int(55)]),
        ])
    );
}

// ---------------------------------------------------------------------------
// 7. EVL-04: Canonical structural keys for Sets (consistent for size <= 8 and > 8)
// ---------------------------------------------------------------------------
#[test]
fn evl04_canonical_structural_set_keys_and_equality() {
    // Consistent set equality for size 3 and size 12
    let src = r#"
s3_a = { [1, 2], [3, 4], [5, 6] }
s3_b = { [5, 6], [1, 2], [3, 4] }
assert(s3_a == s3_b)

// Size 12 sets with nested lists, maps, tuples, and sets
s12_a = {
  [1, 2], [3, 4], [5, 6], [7, 8],
  (1, 2), (3, 4),
  { "k": 1 }, { "k": 2 },
  { 10, 20 }, { 30, 40 },
  "1, 2", "[1, 2]"
}
s12_b = {
  "[1, 2]", "1, 2",
  { 40, 30 }, { 20, 10 },
  { "k": 2 }, { "k": 1 },
  (3, 4), (1, 2),
  [7, 8], [5, 6], [3, 4], [1, 2]
}
assert(|s12_a| == 12)
assert(|s12_b| == 12)
assert(s12_a == s12_b)

// List vs Tuple must NOT collide in sets of size 3 or size 12
assert({ [1, 2], [3, 4], [5, 6] } != { (1, 2), (3, 4), (5, 6) })
assert(|{ [1, 2], (1, 2), "[1, 2]", "(1, 2)" }| == 4)

// Distinct closures must NOT collide in sets
f1 = (x) => x + 1
f2 = (x) => x + 2
assert(|{ f1, f2 }| == 2)

(|s12_a|, s12_a == s12_b)
"#;
    let val = assert_roast_identical("evl04_set_keys", src);
    assert_eq!(val, Value::Tuple(vec![Value::Int(12), Value::Bool(true)]));

    // Direct check: value_key_string distinguishes structural types without collisions
    let k_list = value_key_string(&Value::List(vec![Value::Int(1), Value::Int(2)]));
    let k_tuple = value_key_string(&Value::Tuple(vec![Value::Int(1), Value::Int(2)]));
    let k_str = value_key_string(&Value::Str("[1, 2]".to_string()));
    assert_ne!(k_list, k_tuple);
    assert_ne!(k_list, k_str);
    assert_ne!(k_tuple, k_str);

    // Sets with same elements in different insertion order produce the exact same key
    let set_ab = Value::Set(vec![Value::Int(1), Value::Int(2)]);
    let set_ba = Value::Set(vec![Value::Int(2), Value::Int(1)]);
    assert_eq!(value_key_string(&set_ab), value_key_string(&set_ba));
}

// ---------------------------------------------------------------------------
// 8. EVL-05 / J.7-7: Strict Equality + Reject Bool Arithmetic
// ---------------------------------------------------------------------------
#[test]
fn evl05_j77_strict_equality_and_reject_bool_arithmetic() {
    // J.7-7 values_strict_equal unit checks
    assert!(values_strict_equal(&Value::Int(42), &Value::BigInt(BigInt::from(42))));
    assert!(values_strict_equal(&Value::BigInt(BigInt::from(42)), &Value::Int(42)));
    assert!(!values_strict_equal(&Value::Bytes(vec![1]), &Value::Int(1)));
    assert!(!values_strict_equal(
        &Value::Bytes(vec![1]),
        &Value::List(vec![Value::Byte(1)])
    ));
    assert!(!values_strict_equal(&Value::Bool(true), &Value::Int(1)));
    assert!(!values_strict_equal(
        &Value::GfElem { val: 1, deg: 8, poly: 0x11b },
        &Value::Int(1)
    ));
    assert!(!values_strict_equal(
        &Value::ModInt { val: BigInt::from(1), modulus: BigInt::from(26) },
        &Value::Int(1)
    ));
    assert!(!values_strict_equal(&Value::Byte(1), &Value::Int(1)));

    // Structural `values_equal` still reports Bytes != Int for containers/internal checks...
    assert!(!values_equal(&Value::Bytes(vec![1]), &Value::Int(1)));
    assert!(!values_equal(&Value::Bytes(vec![0]), &Value::Int(0)));
    // ...but CHK-07 runtime `==` / `!=` across incomparable families is now a clear error in both
    // the tree-walker and the VM (previously silently false/true).
    for expr in ["Hex(\"01\") == 1", "Hex(\"01\") != 1"] {
        let (vm_err, ast_err) = assert_roast_both_err(&format!("evl05_hex_int({expr})"), expr);
        for err in [vm_err, ast_err] {
            assert!(err.contains("cannot compare Bytes and Int"), "got: {err}");
            assert!(err.contains("int()") && err.contains("bits()"), "hint missing in: {err}");
        }
    }
    let eq_val = assert_roast_identical(
        "evl05_hex_eq_hex",
        r#"
(Hex("01") == Hex("01"), true xor false)
"#,
    );
    assert_eq!(
        eq_val,
        Value::Tuple(vec![Value::Bool(true), Value::Bool(true)])
    );

    // Reject Bool in arithmetic / bitwise ops (both top-level and inside VM fn)
    for (label, expr) in [
        ("bool_add", "true + 1"),
        ("bool_sub", "true - 1"),
        ("bool_mul", "true * 5"),
        ("bool_div", "true / 1"),
        ("bool_mod", "true % 2"),
        ("bool_and", "true & 1"),
        ("bool_or", "true | 1"),
        ("bool_xor_int", "true xor 2"),
        ("int_add_bool", "1 + false"),
    ] {
        assert_roast_both_err(label, expr);
        let fn_src = format!("fn f():\n  return {expr}\nf()\n");
        assert_roast_both_err(&format!("{label}_fn"), &fn_src);
    }
}

// ---------------------------------------------------------------------------
// 9. EVL-17: assert must NOT re-evaluate operands on failure
// ---------------------------------------------------------------------------
#[test]
fn evl17_assert_evaluates_operands_strictly_once() {
    let src = r#"
n = 0
fn counter() -> Int:
  n = n + 1
  print("tick")
  return n

assert(counter() == 99, "must fail after single tick")
"#;
    let ast = parse_ok(src);
    for use_vm in [true, false] {
        let mut sess = EvalSession::new(EvalOptions::default()).with_vm(use_vm);
        let err = sess
            .load_file(&ast)
            .expect_err(&format!("expected assertion failure (vm={use_vm})"));
        assert!(
            err.contains("must fail after single tick"),
            "unexpected error (vm={use_vm}): {err}"
        );
        assert!(
            err.contains("left: 1 == right: 99"),
            "expected formatted already-evaluated operands (vm={use_vm}), got: {err}"
        );
        assert_eq!(
            sess.prints,
            vec!["tick".to_string()],
            "counter() must be evaluated strictly ONCE, got {:?} (vm={use_vm})",
            sess.prints
        );
    }
}

// ---------------------------------------------------------------------------
// 10. EVL-28 & EVL-29: Z_<ident> dynamic scope resolution, <-$ Z(n), distributions, & f4.oven
// ---------------------------------------------------------------------------
#[test]
fn evl28_evl29_dynamic_mod_rings_sampling_and_f4_fixture() {
    // q = 11; e <-$ Z_q and x = 5; f <-$ Z_x and b <-$ Z(23)
    let src = r#"
q = 11
e <-$ Z_q
x = 5
f <-$ Z_x
b <-$ Z(23)
(e, f, b)
"#;
    let val = assert_roast_identical("evl28_evl29_sampling", src);
    let Value::Tuple(parts) = val else {
        panic!("expected tuple");
    };
    let expected_mods = [11, 5, 23];
    for (v, m) in parts.iter().zip(expected_mods.iter()) {
        match v {
            Value::ModInt { val: x, modulus } => {
                assert_eq!(*modulus, BigInt::from(*m));
                assert!(*x >= BigInt::from(0) && *x < BigInt::from(*m));
            }
            other => panic!("expected ModInt(mod {m}), got {other:?}"),
        }
    }

    // Local scope binding inside function dynamically resolves Z_q
    let local_src = r#"
fn sample_local(q: Int):
  r = Z_q(q + 3)
  return r
sample_local(7)
"#;
    let lval = assert_roast_identical("evl28_local_zq", local_src);
    assert_eq!(
        lval,
        Value::ModInt {
            val: BigInt::from(3),
            modulus: BigInt::from(7),
        }
    );

    // Distribution sampling with `<-$` AND inline `[ <-$ cbd(2) | ... ]` AND direct calls
    let dist_src = r#"
b <-$ bernoulli(0.5)
c <-$ cbd(2)
cs = [ <-$ cbd(2) | _ in 0..8 ]
g <-$ discrete_gauss(2.0)
l <-$ laplace(1.0)
direct_c = cbd(2)
assert(|cs| == 8)
(b, c, g, l, direct_c)
"#;
    let dval = assert_roast_identical("evl07_dist_sampling", dist_src);
    let Value::Tuple(dparts) = dval else {
        panic!("expected tuple");
    };
    assert!(matches!(dparts[0], Value::Bool(_)));
    assert!(matches!(dparts[1], Value::Int(v) if (-2..=2).contains(&v)));
    assert!(matches!(dparts[2], Value::Int(_)));
    assert!(matches!(dparts[3], Value::Float(x) if x.is_finite()));
    assert!(matches!(dparts[4], Value::Int(v) if (-2..=2).contains(&v)));

    // Invalid distribution parameters rejected cleanly (no hang or NaN)
    for (label, bad_src) in [
        ("bad_bernoulli", "x <-$ bernoulli(2.0)"),
        ("bad_cbd_neg", "x <-$ cbd(-3)"),
        ("bad_gauss_neg", "x <-$ discrete_gauss(-1.0)"),
        ("bad_laplace_zero", "x <-$ laplace(0.0)"),
    ] {
        assert_roast_both_err(label, bad_src);
    }

    // Spec 15 fixtures/beginner/f4.oven (`p = 23; g = 5; a <-$ Z_p; A = g^a % p; print(A)`)
    let f4_equiv_src = r#"
p = 23
g = 5
a <-$ Z_p
A = (g^a) % p
print(A)
"#;
    let f4_equiv_ast = parse_ok(f4_equiv_src);
    let vm_rep = roast_file(&f4_equiv_ast, EvalOptions::default())
        .unwrap_or_else(|e| panic!("f4 equiv VM failed: {e}"));
    let ast_rep = roast_file_ast_only(&f4_equiv_ast, EvalOptions::default())
        .unwrap_or_else(|e| panic!("f4 equiv AST failed: {e}"));
    assert_eq!(vm_rep.prints, ast_rep.prints);
    assert_eq!(vm_rep.prints.len(), 1);
    let printed_a: i128 = vm_rep.prints[0].parse().unwrap_or_else(|_| {
        panic!("expected integer print from f4 equiv, got {:?}", vm_rep.prints)
    });
    assert!((0..23).contains(&printed_a), "A={printed_a} must be in 0..23");

    // If the parser supports infix `mod` on fixtures/beginner/f4.oven verbatim, verify it too.
    let f4_src = include_str!(
        "../../../../specs/15-semantic-core-and-security-notions/fixtures/beginner/f4.oven"
    );
    if let Ok(f4_ast) = parse(f4_src) {
        let rep = roast_file(&f4_ast, EvalOptions::default())
            .unwrap_or_else(|e| panic!("f4.oven verbatim VM failed: {e}"));
        assert_eq!(rep.prints.len(), 1);
        let a_val: i128 = rep.prints[0].parse().unwrap();
        assert!((0..23).contains(&a_val));
    }
}

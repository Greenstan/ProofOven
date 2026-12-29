#![forbid(unsafe_code)]

//! Wave 5 / Phase 11 Step 5 — runtime function inverses, sbox DCL-12/13, STD-07.

use proofoven_eval::{roast_file, run_tests, EvalOptions, Value};
use proofoven_syntax::parse;
use std::fs;

fn run_ok(src: &str) -> Value {
    let ast = parse(src).unwrap_or_else(|e| panic!("parse failed: {e:?}\nsrc:\n{src}"));
    let outcomes = run_tests(&ast, EvalOptions::default())
        .unwrap_or_else(|e| panic!("test execution failed: {e}\nsrc:\n{src}"));
    for o in &outcomes {
        assert!(o.passed, "test `{}` failed: {:?}", o.name, o.error);
    }
    let report = roast_file(&ast, EvalOptions::default())
        .unwrap_or_else(|e| panic!("execution failed: {e}\nsrc:\n{src}"));
    report.last_value
}

fn run_err(src: &str) -> String {
    let ast = parse(src).unwrap_or_else(|e| panic!("parse failed: {e:?}\nsrc:\n{src}"));
    let opts = EvalOptions::default();
    match run_tests(&ast, opts.clone()) {
        Err(e) => return e,
        Ok(outcomes) => {
            if let Some(o) = outcomes.iter().find(|o| !o.passed) {
                return o.error.clone().unwrap_or_default();
            }
        }
    }
    roast_file(&ast, opts)
        .expect_err(&format!("expected runtime error for:\n{src}"))
        .to_string()
}

#[test]
fn scheme_encrypt_inverse_equals_decrypt_roundtrip() {
    let src = r#"
level L1

scheme Shift is SymEnc:
  keygen() -> Byte[16]:
    k <-$ uniform(Byte[16])
    return k
  encrypt(k: Byte[16], pt: Byte[16]) -> Byte[16]:
    return AES128.encrypt(pt = pt, key = k)
  decrypt(k: Byte[16], ct: Byte[16]) -> Byte[16]:
    return AES128.decrypt(ct = ct, key = k)

test "scheme inverse":
  k = hex"000102030405060708090a0b0c0d0e0f"
  pt = hex"00112233445566778899aabbccddeeff"
  ct = Shift.encrypt(k, pt)
  assert(Shift.encrypt^-1(k, ct) == pt)
  assert(Shift.decrypt^-1(k, pt) == ct)
  true
"#;
    assert_eq!(run_ok(src), Value::Unit);
}

#[test]
fn scheme_inverse_arg_roles_with_swapped_parameter_order() {
    let src = r#"
level L1

scheme SwappedShift is SymEnc:
  keygen() -> Byte[16]:
    k <-$ uniform(Byte[16])
    return k
  encrypt(pt: Byte[16], k: Byte[16]) -> Byte[16]:
    return AES128.encrypt(pt = pt, key = k)
  decrypt(k: Byte[16], ct: Byte[16]) -> Byte[16]:
    return AES128.decrypt(ct = ct, key = k)

test "swapped role inverse":
  k = hex"000102030405060708090a0b0c0d0e0f"
  pt = hex"00112233445566778899aabbccddeeff"
  ct = SwappedShift.encrypt(pt, k)
  assert(SwappedShift.encrypt^-1(ct, k) == pt)
  assert(SwappedShift.decrypt^-1(k, pt) == ct)
"#;
    assert_eq!(run_ok(src), Value::Unit);
}

#[test]
fn at_inverse_pair_resolves_both_directions_and_inv_builtin() {
    let src = r#"
level L1

fn enc(x: Int, k: Int) -> Int:
  return (x + k) % 25

@inverse(enc)
fn dec(y: Int, k: Int) -> Int:
  return (y - k + 25) % 25

test "pair":
  assert(enc^-1(7, 3) == 4)
  assert(dec^-1(4, 3) == 7)
  assert(inv(enc)(7, 3) == 4)
  assert(inv(dec)(4, 3) == 7)
"#;
    assert_eq!(run_ok(src), Value::Unit);
}

#[test]
fn pke_encrypt_inverse_errors_with_kind_reason() {
    let src = r#"
level L1

scheme ToyPKE is PKE:
  keygen() -> (Int, Int):
    sk <-$ uniform(1..1024)
    return (sk + 7, sk)
  encrypt(pk: Int, m: Int) -> (Int, Int):
    r <-$ uniform(0..1024)
    return (r, m xor (pk + r))
  decrypt(sk: Int, c1: Int, c2: Int) -> Int:
    return c2 xor ((sk + 7) + c1)

bad = ToyPKE.encrypt^-1(3, 4)
"#;
    let err = run_err(src);
    assert!(err.contains("E_NOT_INVERTIBLE"), "err: {err}");
    assert!(
        err.contains("public-key encryption") && err.contains("sk"),
        "expected PKE-specific reason, got: {err}"
    );
}

#[test]
fn sbox_inverse_tabulates_all_256_values() {
    let perm: Vec<String> = (0..=255u16)
        .map(|i| format!("0x{:02x}", ((i * 167 + 13) & 0xff) as u8))
        .collect();
    let src = format!(
        r#"
level L1
sbox Perm(x: Byte) -> Byte = [{}]

test "all 256":
  inv_perm = Perm^-1
  for i in 0..256:
    bx = Byte(i)
    assert(inv_perm(Perm(bx)) == bx)
"#,
        perm.join(", ")
    );
    assert_eq!(run_ok(&src), Value::Unit);
}

#[test]
fn noninjective_byte_function_errors_with_collision() {
    let src = r#"
level L1

fn collapse(x: Byte) -> Byte:
  return Byte(x & 0x0f)

test "collision":
  f_inv = collapse^-1
  assert(f_inv(Byte(3)) == Byte(3))
"#;
    let err = run_err(src);
    assert!(err.contains("E_NOT_INVERTIBLE"), "err: {err}");
    assert!(err.contains("not injective"), "err: {err}");
    assert!(
        err.contains("0x00") && err.contains("0x10"),
        "expected colliding inputs 0x00 and 0x10, got: {err}"
    );
}

#[test]
fn keyed_byte_function_inverse_is_cached_per_key() {
    let src = r#"
level L1

fn keyed_add(k: Byte, x: Byte) -> Byte:
  return Byte((x + k) % 256)

test "keyed":
  inv_add = inv(keyed_add, wrt = "x")
  assert(inv_add(Byte(7), keyed_add(Byte(7), Byte(100))) == Byte(100))
  assert(inv_add(Byte(9), keyed_add(Byte(9), Byte(200))) == Byte(200))
  assert(inv_add(Byte(7), keyed_add(Byte(7), Byte(123))) == Byte(123))
"#;
    assert_eq!(run_ok(src), Value::Unit);
}

#[test]
fn matrix_inv_dispatch_unchanged_and_zero_modulus_is_clean_error() {
    let ok_src = r#"
level L1

test "matrix inv":
  A = [[2, 1], [5, 3]]
  inv_A = inv(A, 97)
  assert(mat_mul(A, inv_A, 97) == [[1, 0], [0, 1]])
  assert(inv(A, 97)[0][0] == 3)
"#;
    assert_eq!(run_ok(ok_src), Value::Unit);

    let cases = [
        "poly_eval([1, 2], 3, 0)",
        "det([[1, 2], [3, 4]], 0)",
        "rref([[1, 2], [3, 4]], 0)",
        "inv([[1, 2], [3, 4]], 0)",
        "mat_mul([[1]], [[1]], 0)",
        "lagrange_interp([(0, 1), (1, 2)], 5, 0)",
    ];
    for expr in cases {
        let src = format!("level L1\n{expr}\n");
        let err = run_err(&src);
        assert!(
            err.contains("modulus must be positive"),
            "expected clean modulus error for `{expr}`, got: {err}"
        );
    }
}

#[test]
fn dcl12_sbox_tables_use_consts_and_reject_non_integers() {
    let const_src = r#"
level L1
const V = 7
sbox S(x: Byte) -> Byte = [V, 2, 3]
test "const table":
  assert(S(0) == 7)
"#;
    assert_eq!(run_ok(const_src), Value::Unit);

    let after_src = r#"
level L1
sbox S(x: Byte) -> Byte = [V, 2, 3]
const V = 7
test "const table after sbox":
  assert(S(0) == 7)
"#;
    assert_eq!(run_ok(after_src), Value::Unit);

    let bad_src = r#"
level L1
sbox BadTbl(x: Byte) -> Byte = [0, "oops", 3]
"#;
    let err = run_err(bad_src);
    assert!(
        err.contains("table entry 1") && err.contains("must be an integer"),
        "expected non-integer table error, got: {err}"
    );
}

#[test]
fn dcl13_sbox_extra_params_rejected_and_extra_call_args_error() {
    let bad_param = r#"
level L1
sbox Bad(a: Int, b: Int) -> Int = [1, 2, 3]
"#;
    let parsed = parse(bad_param);
    assert!(parsed.is_err(), "extra sbox params must be rejected at parse");

    let extra_args = r#"
level L1
sbox T(x: Byte) -> Byte = [0, 1, 2]
test "extra args":
  assert(T(1, 2) == 1)
"#;
    let err = run_err(extra_args);
    assert!(
        err.contains("expects exactly 1 argument"),
        "expected strict sbox arity error, got: {err}"
    );

    let body_expr = r#"
level L1
sbox Body2(x: Int) -> Int = x * 3
test "expr body":
  assert(Body2(3) == 9)
"#;
    assert_eq!(run_ok(body_expr), Value::Unit);
}

#[test]
fn unknown_inverse_target_errors_runtime() {
    let src = r#"
level L1
fn bad() -> Int:
  return no_such_fn^-1(1)
bad()
"#;
    let err = run_err(src);
    assert!(
        err.contains("E_INVERSE_NOT_FOUND"),
        "expected E_INVERSE_NOT_FOUND, got: {err}"
    );
}


#[test]
fn inverse_pairs_and_scheme_inverses_survive_import_prefixing() {
    let dir = std::env::temp_dir().join(format!(
        "proofoven_wave5_invert_import_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    fs::write(
        dir.join("helper.oven"),
        r#"
fn enc(x: Byte) -> Byte:
  return x xor 0x5a

@inverse(enc)
fn dec(y: Byte) -> Byte:
  return y xor 0x5a

scheme Box is SymEnc:
  keygen() -> Byte[16]:
    k <-$ uniform(Byte[16])
    return k
  encrypt(k: Byte[16], pt: Byte[16]) -> Byte[16]:
    return AES128.encrypt(pt = pt, key = k)
  decrypt(k: Byte[16], ct: Byte[16]) -> Byte[16]:
    return AES128.decrypt(ct = ct, key = k)
"#,
    )
    .expect("write helper.oven");
    let main_src = r#"
level L1
import helper

k = hex"000102030405060708090a0b0c0d0e0f"
pt = hex"00112233445566778899aabbccddeeff"
ct = helper.Box.encrypt(k, pt)
assert(helper.Box.encrypt^-1(k, ct) == pt)
assert(helper.enc^-1(helper.enc(Byte(9))) == Byte(9))
assert(helper.dec^-1(helper.dec(Byte(9))) == Byte(9))
"#;
    let ast = parse(main_src).expect("parse main");
    let mut opts = EvalOptions::default();
    opts.base_dir = Some(dir.to_string_lossy().into_owned());
    let report = roast_file(&ast, opts).expect("import inverse execution failed");
    assert_eq!(report.last_value, Value::Unit);
    let _ = fs::remove_dir_all(&dir);
}


#[test]
fn nonfinite_free_function_inverse_errors_at_runtime_with_reason() {
    let src = r#"
level L1
fn twice(x: Int) -> Int:
  return x * 2

g = twice^-1
g(5)
"#;
    let err = run_err(src);
    assert!(err.contains("E_NOT_INVERTIBLE"), "err: {err}");
    assert!(
        err.contains("small finite domain") || err.contains("no small finite domain"),
        "expected finite-domain tabulation reason, got: {err}"
    );
}

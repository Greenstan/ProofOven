#![cfg(test)]

//! Regression tests for Spec 17 Wave W6-B1 (core typecheck, scoping, modules, aliases, imports).

use proofoven_ir::diag::{DiagnosticEnvelope, OvenVerdict, Severity};
use proofoven_ir::lower_and_check;
use proofoven_syntax::parse;

fn check_src(src: &str) -> Vec<DiagnosticEnvelope> {
    match parse(src) {
        Ok(ast) => lower_and_check(ast).diagnostics,
        Err(errs) => {
            assert!(
                errs.is_empty(),
                "unexpected parse error(s) for:\n{src}\n{errs:#?}"
            );
            Vec::new()
        }
    }
}

fn error_codes(diags: &[DiagnosticEnvelope]) -> Vec<&str> {
    diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| d.code.as_str())
        .collect()
}

fn assert_has_error(src: &str, code: &str) {
    let diags = check_src(src);
    assert!(
        diags
            .iter()
            .any(|d| d.severity == Severity::Error && d.code == code),
        "expected error `{code}` for:\n{src}\ngot: {diags:#?}"
    );
}

fn assert_has_raw_error(src: &str, code: &str) {
    let diags = check_src(src);
    assert!(
        diags.iter().any(|d| {
            d.severity == Severity::Error
                && d.code == code
                && d.verdict_impact == OvenVerdict::Raw
        }),
        "expected Raw error `{code}` for:\n{src}\ngot: {diags:#?}"
    );
}

fn assert_no_errors(src: &str) {
    let diags = check_src(src);
    let errs: Vec<&DiagnosticEnvelope> = diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .collect();
    assert!(
        errs.is_empty(),
        "expected no errors for:\n{src}\ngot: {errs:#?}"
    );
}

#[test]
fn w6_03_domain_erasure_rejected() {
    assert_has_raw_error(
        "level L2\nfn bad_mod(x: Z(17)) -> Z(23):\n  return x\n",
        "E_TYPE_MISMATCH",
    );
    assert_has_raw_error(
        "level L2\nfn bad_field(x: F(7)) -> F(13):\n  return x\n",
        "E_TYPE_MISMATCH",
    );
    assert_has_raw_error(
        "level L2\nfn bad_float_mod(x: Float) -> Z(17):\n  return x\n",
        "E_TYPE_MISMATCH",
    );
    assert_has_raw_error(
        "level L2\nalgebra G1 : PrimeOrderGroup\nalgebra G2 : PrimeOrderGroup\nfn bad_group(x: G1.Elem) -> G2.Elem:\n  return x\n",
        "E_TYPE_MISMATCH",
    );
    assert_has_raw_error(
        "level L2\nalgebra G1 : PrimeOrderGroup\nfn bad_group_str(x: Str) -> G1.Elem:\n  return x\n",
        "E_TYPE_MISMATCH",
    );
    assert_has_raw_error(
        "level L2\nfn bad_xor(a: Bits(128), b: Bits(256)) -> Bits(128):\n  return a xor b\n",
        "E_TYPE_MISMATCH",
    );
    assert_has_raw_error(
        "level L2\nfn bad_xor_bool(a: Bits(128), b: Bool) -> Bits(128):\n  return a xor b\n",
        "E_TYPE_MISMATCH",
    );
    assert_has_raw_error(
        "level L2\nfn bad_secret(s: Secret(Bits(128))) -> Public(Bits(128)):\n  return s\n",
        "E_TYPE_MISMATCH",
    );
    assert_has_raw_error(
        "level L2\nfn bad_arr_len(x: Byte[16]) -> Bits(256):\n  return x\n",
        "E_TYPE_MISMATCH",
    );
    assert_has_raw_error(
        "level L2\nfn bad_list_len() -> Byte[16]:\n  return [1, 2, 3, 4]\n",
        "E_TYPE_MISMATCH",
    );
    assert_has_raw_error(
        "level L2\nfn bad_nat() -> Nat:\n  let n: Nat = -8\n  return n\n",
        "E_TYPE_MISMATCH",
    );
    assert_has_raw_error(
        "level L2\nfn bad_het() -> Int[*]:\n  let xs: Int[*] = [1, \"a\", true]\n  return xs\n",
        "E_TYPE_MISMATCH",
    );
    // Valid cases still pass.
    assert_no_errors("level L2\nfn ok_mod(x: Z(17)) -> Z(17):\n  return x\n");
    assert_no_errors("level L2\nfn ok_xor(a: Bits(128), b: Bits(128)) -> Bits(128):\n  return a xor b\n");
    assert_no_errors("level L2\nfn ok_arr(x: Byte[16]) -> Bits(128):\n  return x\n");
    assert_no_errors("level L2\nfn ok_sec(x: Bits(128)) -> Secret(Bits(128)):\n  return x\n");
}

#[test]
fn w6_04_call_arg_types_overlap_and_non_callable() {
    assert_has_error(
        "level L2\nfn takes_bits(x: Bits(128)) -> Bits(128):\n  return x\nfn caller(n: Int) -> Bits(128):\n  return takes_bits(n)\n",
        "E_TYPE_MISMATCH",
    );
    assert_has_error(
        "level L2\nfn takes_bits(x: Bits(128)) -> Bits(128):\n  return x\nfn caller(b: Bits(256)) -> Bits(128):\n  return takes_bits(b)\n",
        "E_TYPE_MISMATCH",
    );
    assert_has_error(
        "level L2\nfn takes_bits(x: Bits(128)) -> Bits(128):\n  return x\nfn caller(s: Str) -> Bits(128):\n  return takes_bits(s)\n",
        "E_TYPE_MISMATCH",
    );
    assert_has_error(
        "level L2\nmodule M:\n  fn f(x: Bits(128)) -> Bits(128):\n    return x\nfn caller(s: Str) -> Bits(128):\n  return M.f(s)\n",
        "E_TYPE_MISMATCH",
    );
    assert_has_error(
        "level L2\nfn f(a: Int, b: Int) -> Int:\n  return a + b\nfn caller() -> Int:\n  return f(1, a = 2)\n",
        "E_TYPE_ARITY_MISMATCH",
    );
    assert_has_error(
        "level L2\nconst X = 1\nfn caller() -> Int:\n  return X()\n",
        "E_CALL_NON_CALLABLE",
    );
    assert_has_error(
        "level L2\nfn caller() -> Int:\n  let g = (x: Int) => x + 1\n  return g(\"bad\")\n",
        "E_TYPE_MISMATCH",
    );
    assert_has_error(
        "level L2\nfn f() -> Int:\n  let mut x: Int = 1\n  x = \"hello\"\n  return 0\n",
        "E_TYPE_MISMATCH",
    );
}

#[test]
fn w6_12_undefined_var_in_proof_rejected() {
    let src = r#"
level L3

game G0:
  k <-$ Bits(128)
  return k

theorem T_undef_in_proof
  threat chosen-plaintext adversary (PPT)
  claim: G0 === G0
  bound: 0
proof:
  x = totally_undefined_var
  G0 ~> G0 by egg | loss: 0
"#;
    assert_has_error(src, "E_NAME_UNDEFINED");
}

#[test]
fn w6_14_module_type_alias_is_scoped() {
    let ok = r#"
level L2
type Key = Bits(128)
module M:
  type Key = Bits(256)
fn outer_valid(k: Key) -> Bits(128):
  return k
"#;
    assert_no_errors(ok);
}

#[test]
fn w6_15_missing_return_and_stray_break_rejected() {
    let missing = "level L3\nfn missing_ret(b: Bool) -> Int:\n  if b:\n    return 1\n";
    assert_has_error(missing, "E_TYPE_MISMATCH");

    let stray = "level L3\nfn stray_break() -> Int:\n  break\n  return 0\n";
    assert_has_error(stray, "E_TYPE_MISMATCH");

    let bare_ret = "level L3\nfn bare() -> Int:\n  return\n";
    assert_has_error(bare_ret, "E_TYPE_MISMATCH");
}

#[test]
fn w6_16_tuple_destructure_mismatch_rejected() {
    assert_has_error(
        "level L2\nfn bad() -> Int:\n  (a, b, c) = (1, 2)\n  return a + b + c\n",
        "E_TYPE_MISMATCH",
    );
    assert_has_error(
        "level L2\nfn bad() -> Int:\n  (x, y) = 42\n  return x + y\n",
        "E_TYPE_MISMATCH",
    );
    assert_has_error(
        "level L2\nfn bad() -> Int:\n  for (a, b, c) in [(1, 2)]:\n    return a\n  return 0\n",
        "E_TYPE_MISMATCH",
    );
    assert_no_errors(
        "level L2\nfn ok() -> Int:\n  (a, b) = (1, 2)\n  return a + b\n",
    );
}

#[test]
fn sample_recv_and_branch_types_enforced() {
    assert_has_error(
        "level L1\nfn f() -> Bits(128):\n  let x: Bits(8) <-$ Bits(128)\n  return x\n",
        "E_TYPE_MISMATCH",
    );
    assert_has_error(
        "level L1\nfn f() -> Z(17):\n  let x: Z(17) <-$ Z(23)\n  return x\n",
        "E_TYPE_MISMATCH",
    );
    assert_has_error(
        "level L2\nfn f() -> Int:\n  let x: Int = if false then 1 else \"abc\"\n  return x\n",
        "E_TYPE_MISMATCH",
    );
    assert_has_error(
        "level L2\nfn f(n: Int) -> Int:\n  match n:\n    1 => 1\n    _ => \"abc\"\n",
        "E_TYPE_MISMATCH",
    );
    assert_has_error(
        "level L2\nfn f(x: Bool) -> Bits(128):\n  y: Bits(128) = 0:128\n  match x:\n    true:\n      y = 0:1\n    false:\n      y = 0:1\n  return y\n",
        "E_TYPE_MISMATCH",
    );
    assert_has_error(
        "level L2\nfn f():\n  assert(\"not_bool\")\n",
        "E_TYPE_MISMATCH",
    );
}

#[test]
fn type_params_cycles_structs_and_unknown_types() {
    assert_has_error("level L2\nfn f(x: Bits(0)) -> Bits(0):\n  return x\n", "E_TYPE_MISMATCH");
    assert_has_error("level L2\nfn f(x: Bits(-8)) -> Bits(128):\n  return x\n", "E_TYPE_MISMATCH");
    assert_has_error("level L2\nfn f(x: Bits(2000000)) -> Bits(2000000):\n  return x\n", "E_TYPE_MISMATCH");
    assert_has_error("level L2\nfn f(x: Z(0)) -> Z(0):\n  return x\n", "E_TYPE_MISMATCH");
    assert_has_error("level L2\nfn f(x: Z(1)) -> Z(1):\n  return x\n", "E_TYPE_MISMATCH");
    assert_has_error("level L2\nfn f(x: F(4)) -> F(4):\n  return x\n", "E_TYPE_MISMATCH");

    assert_has_error("level L2\ntype A = B\ntype B = A\n", "E_TYPE_MISMATCH");
    assert_has_error("level L2\nstruct Node:\n  val: Int\n  next: Node\n", "E_TYPE_MISMATCH");

    assert_has_error("level L2\nstruct S:\n  a: BogusType\n", "E_NAME_UNDEFINED");
    assert_has_error("level L2\nenum E:\n  V(BogusType)\n", "E_NAME_UNDEFINED");
    assert_has_error("level L2\nfn f(x: BogusType) -> Int:\n  return 0\n", "E_NAME_UNDEFINED");
    assert_has_error(
        "level L2\nmodule M:\n  type Inner = Int\ntype Bad = M.DoesNotExistType\n",
        "E_NAME_UNDEFINED",
    );
    assert_has_error(
        "level L2\ntype BadBits = Bits(NoSuchParamXYZ)\n",
        "E_NAME_UNDEFINED",
    );

    assert_has_error(
        "level L2\nstruct P:\n  a: Int\n  b: Int\nfn f() -> P:\n  return P { a: 1, a: 2, b: 3 }\n",
        "E_TYPE_MISMATCH",
    );
    assert_has_error(
        "level L2\nstruct P:\n  a: Int\n  b: Int\nfn f() -> P:\n  return P { a: 1 }\n",
        "E_TYPE_MISMATCH",
    );
    assert_has_error(
        "level L2\nstruct P:\n  a: Int\n  b: Int\nfn f() -> P:\n  return P { a: 1, b: 2, c: 9 }\n",
        "E_TYPE_MISMATCH",
    );
}

#[test]
fn xor_alias_lambda_default_byte_range_and_secparam() {
    assert_has_error(
        "level L2\ntype B128 = Bits(128)\nfn f(a: B128, b: B128) -> B128:\n  return a ^ b\n",
        "E_SYN_AMBIGUOUS_XOR",
    );
    assert_has_error(
        "level L2\nfn f() -> Int:\n  let g = (x: Int = \"oops\") => x\n  return g()\n",
        "E_TYPE_MISMATCH",
    );
    assert_has_error(
        "level L2\nfn f() -> Byte:\n  let b: Byte = -1\n  return b\n",
        "E_TYPE_MISMATCH",
    );
    assert_has_error(
        "level L2\nfn f() -> Byte:\n  let b: Byte = 100 + 200\n  return b\n",
        "E_TYPE_MISMATCH",
    );
    assert_has_error("level L2\nsecparam lambda = 0 - 16\n", "E_TYPE_MISMATCH");
    assert_has_error("level L2\nsecparam lambda = true and false\n", "E_TYPE_MISMATCH");
    assert_has_error("level L2\nsecparam lambda = undefined_sp_var\n", "E_NAME_UNDEFINED");
}

#[test]
fn shadowing_duplicate_alias_deep_import_hmac_hint_and_mod_inverse() {
    assert_has_error("level L2\nmodule std:\n  const x = 1\n", "E_DUPLICATE_DECL");
    assert_has_error("level L2\nimport std.crypto.AES_GCM\nimport foo as AES_GCM\n", "E_DUPLICATE_DECL");
    assert_has_error("level L2\nimport foo as std\n", "E_DUPLICATE_DECL");
    assert_has_error(
        "level L1\nscheme BaseSym:\n  fn id(x: Int) -> Int:\n    return x\nscheme AES128 = BaseSym\n",
        "E_DUPLICATE_DECL",
    );
    assert_has_error(
        "level L1\nscheme DupSym is SymEnc:\n  fn keygen() -> Int:\n    return 1\n  fn encrypt(pt: Int, k: Int) -> Int:\n    return pt\n  fn decrypt(ct: Int, k: Int) -> Int:\n    return ct\nscheme Plain is SymEnc:\n  fn keygen() -> Int:\n    return 1\n  fn encrypt(pt: Int, k: Int) -> Int:\n    return (pt + k) % 256\n  fn decrypt(ct: Int, k: Int) -> Int:\n    return (ct - k + 256) % 256\nscheme DupSym = Plain\n",
        "E_DUPLICATE_DECL",
    );
    assert_has_error("level L1\nimport std.hash.SHA256.bogus\n", "E_IMPORT_NOT_FOUND");

    // R2-UX-09: repair hint for `import std.crypto.HMAC_SHA256` must not suggest `import HMAC_SHA256`.
    let diags = check_src("level L1\nimport std.crypto.HMAC_SHA256\n");
    let dep = diags.iter().find(|d| d.code == "W_DEPRECATED_ATTR");
    assert!(dep.is_some(), "expected W_DEPRECATED_ATTR, got {diags:#?}");
    if let Some(d) = dep {
        let joined = d.repair_recipe.join(" ");
        assert!(
            joined.contains("prelude") && !joined.contains("Replace `std.crypto.HMAC_SHA256` with `HMAC_SHA256`"),
            "unexpected repair hint for std.crypto.HMAC_SHA256: {joined:?}"
        );
    }

    // Kimi:RT-3-17: module-local sibling `f^-1` inside a `fn` body resolves to `M.f`.
    let inv_ok = r#"
level L1
module M:
  fn f(x: Byte) -> Byte:
    return x xor 0x55
  fn caller(y: Byte) -> Byte:
    return f^-1(y)
"#;
    assert!(
        !error_codes(&check_src(inv_ok)).contains(&"E_INVERSE_NOT_FOUND"),
        "expected module-local f^-1 inside fn body to resolve cleanly"
    );
}

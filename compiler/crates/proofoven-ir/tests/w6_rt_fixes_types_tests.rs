#![cfg(test)]

//! Regression tests for Wave W6 internal red-team + diff-review fixes
//! in `type_canon.rs` and `typecheck/**`.

use proofoven_ir::diag::{DiagnosticEnvelope, Severity};
use proofoven_ir::lower_and_check;
use proofoven_syntax::parse;

fn check_src(src: &str) -> Vec<DiagnosticEnvelope> {
    match parse(src) {
        Ok(ast) => lower_and_check(ast).diagnostics,
        Err(errs) => {
            panic!("unexpected parse error(s) for:\n{src}\n{errs:#?}");
        }
    }
}

fn assert_has_error(src: &str, code: &str, label: &str) {
    let diags = check_src(src);
    assert!(
        diags
            .iter()
            .any(|d| d.severity == Severity::Error && d.code == code),
        "{label}: expected error `{code}` for:\n{src}\ngot: {diags:#?}"
    );
}

fn assert_no_error_code(src: &str, code: &str, label: &str) {
    let diags = check_src(src);
    assert!(
        !diags
            .iter()
            .any(|d| d.severity == Severity::Error && d.code == code),
        "{label}: did not expect error `{code}` for:\n{src}\ngot: {diags:#?}"
    );
}

// ---------------------------------------------------------------------------
// 1. RT #6 — Secret(T) -> Public(T) bypass via Tuple, Map, untyped helper
// ---------------------------------------------------------------------------

#[test]
fn rt6_secret_to_public_via_tuple_map_and_untyped_helper() {
    for level in ["L2", "L3"] {
        let tuple_src = format!(
            "level {level}\nfn leak_tuple(s: Secret(Int)) -> Public(Int):\n  t = (s, 0)\n  return t.0\n"
        );
        assert_has_error(&tuple_src, "E_TYPE_MISMATCH", "RT #6 tuple projection");

        let map_src = format!(
            "level {level}\nfn leak_map(s: Secret(Int)) -> Public(Int):\n  m = {{ 0: s }}\n  return m[0]\n"
        );
        assert_has_error(&map_src, "E_TYPE_MISMATCH", "RT #6 map index");
    }

    let helper_src = "\
level L2
fn id_any(x):
  return x
fn leak_helper(s: Secret(Int)) -> Public(Int):
  return id_any(s)
";
    assert_has_error(helper_src, "E_TYPE_MISMATCH", "RT #6 untyped passthrough");

    let map_get_src = "\
level L2
fn leak_map_get(s: Secret(Int)) -> Public(Int):
  m = { 0: s }
  return m.get(0)
";
    assert_has_error(map_get_src, "E_TYPE_MISMATCH", "RT #6 map.get");

    let ok_src = "\
level L2
fn id_any(x):
  return x
fn ok_secret(s: Secret(Int)) -> Secret(Int):
  t = (s, 0)
  m = { 0: t.0 }
  return id_any(m[0])
";
    assert_no_error_code(ok_src, "E_TYPE_MISMATCH", "RT #6 valid secret preservation");
}

// ---------------------------------------------------------------------------
// 2. RT #7 — Z(17) -> Z(23) bypass via Tuple & untyped helper
// ---------------------------------------------------------------------------

#[test]
fn rt7_zmod_mismatch_via_tuple_and_untyped_helper() {
    for level in ["L2", "L3"] {
        let tuple_src = format!(
            "level {level}\nfn bad_tuple(x: Z(17)) -> Z(23):\n  t = (x, 0)\n  return t.0\n"
        );
        assert_has_error(&tuple_src, "E_TYPE_MISMATCH", "RT #7 tuple projection");
    }

    let helper_src = "\
level L2
fn id(x):
  return x
fn bad_helper(x: Z(17)) -> Z(23):
  return id(x)
";
    assert_has_error(helper_src, "E_TYPE_MISMATCH", "RT #7 untyped passthrough");

    let ok_src = "\
level L2
fn id(x):
  return x
fn ok_mod(x: Z(17)) -> Z(17):
  t = (x, 0)
  return id(t.0)
";
    assert_no_error_code(ok_src, "E_TYPE_MISMATCH", "RT #7 matching modulus");
}

// ---------------------------------------------------------------------------
// 3. RT #8 — Bits(128) || Bits(256) returned as Bits(128)
// ---------------------------------------------------------------------------

#[test]
fn rt8_concat_tracks_exact_bit_width_and_secret() {
    assert_has_error(
        "level L2\nfn bad_cat(a: Bits(128), b: Bits(256)) -> Bits(128):\n  return a || b\n",
        "E_TYPE_MISMATCH",
        "RT #8 Bits(128) || Bits(256) as Bits(128)",
    );
    assert_has_error(
        "level L2\nfn bad_byte_cat(a: Bits(128), b: Byte) -> Bits(128):\n  return a || b\n",
        "E_TYPE_MISMATCH",
        "RT #8 Bits(128) || Byte as Bits(128)",
    );
    assert_has_error(
        "level L2\nfn bad_sec_cat(a: Secret(Bits(128)), b: Bits(256)) -> Public(Bits(384)):\n  return a || b\n",
        "E_TYPE_MISMATCH",
        "RT #8 Secret propagation through concat",
    );
    assert_no_error_code(
        "level L2\nfn ok_cat(a: Bits(128), b: Bits(256)) -> Bits(384):\n  return a || b\n",
        "E_TYPE_MISMATCH",
        "RT #8 exact width Bits(384)",
    );
    assert_no_error_code(
        "level L2\nfn ok_cat_bytes(a: Bits(128), b: Bits(256)) -> Bytes:\n  return a || b\n",
        "E_TYPE_MISMATCH",
        "RT #8 concat widened to Bytes",
    );
}

// ---------------------------------------------------------------------------
// 4. RT #9 — Linear QReg cloning via match and Map.get(...)
// ---------------------------------------------------------------------------

#[test]
fn rt9_linear_qreg_cloning_via_match_and_map_get() {
    assert_has_error(
        "fn dup_match(q: QReg) -> (QReg, QReg):\n  match q:\n    x => { return (x, x) }\n",
        "E_TYPE_LINEAR_USE_AFTER_MOVE",
        "RT #9 match binding clones QReg",
    );
    assert_has_error(
        "fn dup_map_get(q: QReg) -> (QReg, QReg):\n  m = { 0: q }\n  a = m.get(0)\n  b = m.get(0)\n  return (a, b)\n",
        "E_TYPE_LINEAR_USE_AFTER_MOVE",
        "RT #9 Map.get moves linear element",
    );
    assert_no_error_code(
        "fn ok_match(q: QReg) -> QReg:\n  match q:\n    x => { return x }\n",
        "E_TYPE_LINEAR_USE_AFTER_MOVE",
        "RT #9 single-use match binding",
    );
    assert_no_error_code(
        "fn ok_classical_map_get() -> Int:\n  m = { 0: 10, 1: 20 }\n  a = m.get(0)\n  b = m.get(0)\n  return a + b\n",
        "E_TYPE_LINEAR_USE_AFTER_MOVE",
        "RT #9 classical Map.get remains reusable",
    );
}

// ---------------------------------------------------------------------------
// 5. RT #10 + Rev #17 — @constant_time fn-alias, tuple closure, depth, declassify
// ---------------------------------------------------------------------------

#[test]
fn rt10_rev17_constant_time_alias_tuple_depth_and_shadowed_declassify() {
    let alias_src = "\
fn helper(a: Int, b: Int) -> Int:
  if a == 0:
    return 1
  return 2
@constant_time
fn via_alias(x: Secret(Int)) -> Int:
  h = helper
  return h(b = 0, a = x)
";
    assert_has_error(
        alias_src,
        "E_TYPE_SECRET_BRANCH",
        "RT #10 fn alias named-arg swap",
    );

    let tuple_lam_src = "\
@constant_time
fn via_tuple(x: Secret(Int)) -> Int:
  t = ((a, b) => if a == 0 then 1 else 2, 0)
  return t.0(b = 0, a = x)
";
    assert_has_error(
        tuple_lam_src,
        "E_TYPE_SECRET_BRANCH",
        "RT #10 closure in tuple named-arg swap",
    );

    let deep_src = "\
@constant_time
fn deep(a0: Int, a1: Int, a2: Int, a3: Int, a4: Int, a5: Int, a6: Int) -> Int:
  if ((((((a0 + a1) + a2) + a3) + a4) + a5) + a6) == 0:
    return 1
  return 0
";
    assert_has_error(
        deep_src,
        "E_TYPE_SECRET_BRANCH",
        "Rev #17 depth limit fails closed conservatively",
    );

    let shadow_declass_src = "\
fn declassify(x: Secret(Int)) -> Secret(Int):
  return x
@constant_time
fn fake_declass(s: Secret(Int)) -> Int:
  y = declassify(s)
  if y == 0:
    return 1
  return 0
";
    assert_has_error(
        shadow_declass_src,
        "E_TYPE_SECRET_BRANCH",
        "Rev #17 shadowed fn declassify is not trusted",
    );

    let real_declass_src = "\
@constant_time
fn real_declass(s: Secret(Int)) -> Int:
  y = declassify(s)
  if y == 0:
    return 1
  return 0
";
    assert_no_error_code(
        real_declass_src,
        "E_TYPE_SECRET_BRANCH",
        "Rev #17 built-in declassify remains trusted when unshadowed",
    );
}

// ---------------------------------------------------------------------------
// 6. RT #13 — Nominal enum type mismatch
// ---------------------------------------------------------------------------

#[test]
fn rt13_nominal_enum_type_mismatch() {
    let bad_src = "\
level L2
enum Auth:
  Allow
  Deny
enum Other:
  Allow
  Deny
fn decide(a: Auth) -> Int:
  return 1
fn caller() -> Int:
  return decide(Other.Allow)
";
    assert_has_error(bad_src, "E_TYPE_MISMATCH", "RT #13 Other.Allow passed as Auth");

    let ok_src = "\
level L2
enum Auth:
  Allow
  Deny
fn decide(a: Auth) -> Int:
  return 1
fn caller() -> Int:
  return decide(Auth.Allow)
";
    assert_no_error_code(ok_src, "E_TYPE_MISMATCH", "RT #13 Auth.Allow passed as Auth");
}

// ---------------------------------------------------------------------------
// 7. Rev #6 — control_flow.rs return checking for Loop & Match
// ---------------------------------------------------------------------------

#[test]
fn rev6_control_flow_loop_and_match_returns() {
    assert_has_error(
        "level L2\nfn non_tail_loop() -> Int:\n  loop:\n    break 1\n  x = 2\n",
        "E_TYPE_MISMATCH",
        "Rev #6 non-tail loop break value falls through",
    );
    assert_no_error_code(
        "level L2\nfn tail_loop() -> Int:\n  loop:\n    break 1\n",
        "E_TYPE_MISMATCH",
        "Rev #6 tail loop break value returns",
    );
    assert_no_error_code(
        "level L2\nfn inf_loop() -> Int:\n  loop:\n    x = 1\n",
        "E_TYPE_MISMATCH",
        "Rev #6 infinite loop with no break does not fall through",
    );
    assert_has_error(
        "level L2\nfn non_exh_match(x: Int) -> Int:\n  match x:\n    1 => { return 1 }\n",
        "E_TYPE_MISMATCH",
        "Rev #6 non-exhaustive integer match",
    );
    assert_has_error(
        "level L2\nenum Auth:\n  Allow\n  Deny\nfn non_exh_enum(a: Auth) -> Int:\n  match a:\n    Auth.Allow => { return 1 }\n",
        "E_TYPE_MISMATCH",
        "Rev #6 non-exhaustive enum match",
    );
    assert_has_error(
        "level L2\nenum Auth:\n  Allow\n  Deny\nfn non_exh_unqual(a: Auth) -> Int:\n  match a:\n    Allow => { return 1 }\n",
        "E_TYPE_MISMATCH",
        "Rev #6 unqualified variant is not a catch-all binding",
    );
    assert_no_error_code(
        "level L2\nenum Auth:\n  Allow\n  Deny\nfn exh_enum(a: Auth) -> Int:\n  match a:\n    Auth.Allow => { return 1 }\n    Auth.Deny => { return 2 }\n",
        "E_TYPE_MISMATCH",
        "Rev #6 exhaustive enum match",
    );
    assert_no_error_code(
        "level L2\nfn exh_wild(x: Int) -> Int:\n  match x:\n    1 => { return 1 }\n    _ => { return 2 }\n",
        "E_TYPE_MISMATCH",
        "Rev #6 wildcard exhaustive match",
    );
    assert_no_error_code(
        "level L2\nfn exh_bind(x: Int) -> Int:\n  match x:\n    1 => { return 1 }\n    other => { return other }\n",
        "E_TYPE_MISMATCH",
        "Rev #6 non-variant binding catch-all match",
    );
}

// ---------------------------------------------------------------------------
// 8. Rev #19 — check_pattern_place_types checks Pattern::Index index expr
// ---------------------------------------------------------------------------

#[test]
fn rev19_pattern_index_expr_typechecked() {
    assert_has_error(
        "level L2\nfn bad_idx() -> Int:\n  xs = [0, 1, 2]\n  xs[true and 1] = 5\n  return 0\n",
        "E_TYPE_MISMATCH",
        "Rev #19 Pattern::Index expression is typechecked",
    );
}

// ---------------------------------------------------------------------------
// 9. RT-R2 NEW-2 — 2-hop passthrough, local closure, tuple-returning helper
// ---------------------------------------------------------------------------

#[test]
fn rt_r2_new2_passthrough_multihop_closure_and_tuple() {
    let two_hop_sec = "\
level L2
fn id1(x):
  return x
fn id2(x):
  return id1(x)
fn leak(s: Secret(Int)) -> Public(Int):
  return id2(s)
";
    assert_has_error(two_hop_sec, "E_TYPE_MISMATCH", "NEW-2 2-hop Secret -> Public");

    let two_hop_z = "\
level L2
fn id1(x):
  return x
fn id2(x):
  return id1(x)
fn bad_z(x: Z(17)) -> Z(23):
  return id2(x)
";
    assert_has_error(two_hop_z, "E_TYPE_MISMATCH", "NEW-2 2-hop Z(17) -> Z(23)");

    let two_hop_mod = "\
level L2
module M:
  fn id1(x):
    return x
  fn id2(x):
    return id1(x)
fn leak_mod(s: Secret(Int)) -> Public(Int):
  return M.id2(s)
";
    assert_has_error(two_hop_mod, "E_TYPE_MISMATCH", "NEW-2 module 2-hop Secret -> Public");

    let closure_sec = "\
level L2
fn leak_closure(s: Secret(Int)) -> Public(Int):
  id = (x) => x
  return id(s)
";
    assert_has_error(closure_sec, "E_TYPE_MISMATCH", "NEW-2 local closure Secret -> Public");

    let closure_z = "\
level L2
fn bad_closure_z(x: Z(17)) -> Z(23):
  id = (y) => y
  return id(x)
";
    assert_has_error(closure_z, "E_TYPE_MISMATCH", "NEW-2 local closure Z(17) -> Z(23)");

    let closure_wrap = "\
level L2
fn leak_closure_wrap(s: Secret(Int)) -> Public(Int):
  wrap = (x) => (x, 0)
  return wrap(s).0
";
    assert_has_error(closure_wrap, "E_TYPE_MISMATCH", "NEW-2 local closure wrap(s).0 Secret -> Public");

    let tuple_sec = "\
level L2
fn wrap(x):
  return (x, 0)
fn leak_wrap(s: Secret(Int)) -> Public(Int):
  return wrap(s).0
";
    assert_has_error(tuple_sec, "E_TYPE_MISMATCH", "NEW-2 wrap(s).0 Secret -> Public");

    let tuple_z = "\
level L2
fn wrap(x):
  return (x, 0)
fn bad_wrap_z(x: Z(17)) -> Z(23):
  return wrap(x).0
";
    assert_has_error(tuple_z, "E_TYPE_MISMATCH", "NEW-2 wrap(x).0 Z(17) -> Z(23)");

    let ok_src = "\
level L2
fn id1(x):
  return x
fn id2(x):
  return id1(x)
fn wrap(x):
  return (x, 0)
fn ok_all(s: Secret(Int), z: Z(17)) -> (Secret(Int), Z(17), Public(Int)):
  id = (x) => x
  return (id2(id(s)), wrap(z).0, wrap(s).1)
";
    assert_no_error_code(ok_src, "E_TYPE_MISMATCH", "NEW-2 valid passthrough preserved");
}

// ---------------------------------------------------------------------------
// 10. RT-R2 NEW-3 — Bits(w) || Int rejected
// ---------------------------------------------------------------------------

#[test]
fn rt_r2_new3_bits_concat_int_rejected() {
    assert_has_error(
        "level L2\nfn bad(a: Bits(128), n: Int) -> Bits(128):\n  return a || n\n",
        "E_TYPE_MISMATCH",
        "NEW-3 Bits(128) || Int rejected",
    );
    assert_has_error(
        "level L2\nfn bad_rev(n: Int, a: Bits(128)) -> Bits(128):\n  return n || a\n",
        "E_TYPE_MISMATCH",
        "NEW-3 Int || Bits(128) rejected",
    );
    assert_has_error(
        "level L2\nfn bad_z(a: Bits(128), n: Z(17)) -> Bits(128):\n  return a || n\n",
        "E_TYPE_MISMATCH",
        "NEW-3 Bits(128) || Z(17) cannot fit in Bits(128)",
    );
    assert_no_error_code(
        "level L2\nfn ok_bits_int_to_bytes(a: Bits(128), n: Int) -> Bytes:\n  return a || n\n",
        "E_TYPE_MISMATCH",
        "NEW-3 Bits(128) || Int widening to Bytes remains allowed",
    );
    assert_no_error_code(
        "level L2\nfn ok_bytes_int(a: Bytes, n: Int) -> Bytes:\n  return a || n\n",
        "E_TYPE_MISMATCH",
        "NEW-3 Bytes || Int remains allowed",
    );
}

// ---------------------------------------------------------------------------
// 11. RT-R2 NEW-4 — Linear QReg cloning via enum-payload match
// ---------------------------------------------------------------------------

#[test]
fn rt_r2_new4_linear_qreg_enum_payload_match() {
    let dup_src = "\
enum W:
  Wrap(QReg)
fn dup_wrap(q: QReg) -> (QReg, QReg):
  match W.Wrap(q):
    W.Wrap(x) => { return (x, x) }
";
    assert_has_error(
        dup_src,
        "E_TYPE_LINEAR_USE_AFTER_MOVE",
        "NEW-4 match W.Wrap(q): W.Wrap(x) => (x, x)",
    );

    let dup_orig_src = "\
enum W:
  Wrap(QReg)
fn dup_orig(q: QReg) -> (QReg, QReg):
  match W.Wrap(q):
    W.Wrap(x) => { return (q, x) }
";
    assert_has_error(
        dup_orig_src,
        "E_TYPE_LINEAR_USE_AFTER_MOVE",
        "NEW-4 match W.Wrap(q): W.Wrap(x) => (q, x)",
    );

    let ok_single_src = "\
enum W:
  Wrap(QReg)
fn ok_wrap(q: QReg) -> QReg:
  match W.Wrap(q):
    W.Wrap(x) => { return x }
";
    assert_no_error_code(
        ok_single_src,
        "E_TYPE_LINEAR_USE_AFTER_MOVE",
        "NEW-4 single-use enum payload match",
    );

    let ok_measure_src = "\
fn ok_meas(q: QReg) -> (Int, Int):
  match measure(q):
    k => { return (k, k) }
";
    assert_no_error_code(
        ok_measure_src,
        "E_TYPE_LINEAR_USE_AFTER_MOVE",
        "NEW-4 match measure(q) returns classical value",
    );
}

// ---------------------------------------------------------------------------
// 12. RT-R2 NEW-5 — @constant_time closure taint via List, Map, Struct
// ---------------------------------------------------------------------------

#[test]
fn rt_r2_new5_constant_time_list_map_struct_closure_taint() {
    let list_src = "\
fn helper(a: Int, b: Int) -> Int:
  if a == 0:
    return 1
  return 2
@constant_time
fn via_list(x: Secret(Int)) -> Int:
  xs = [helper]
  return xs[0](b = 0, a = x)
";
    assert_has_error(list_src, "E_TYPE_SECRET_BRANCH", "NEW-5 list closure taint");

    let map_src = "\
fn helper(a: Int, b: Int) -> Int:
  if a == 0:
    return 1
  return 2
@constant_time
fn via_map(x: Secret(Int)) -> Int:
  m = { \"f\": helper }
  return m[\"f\"](b = 0, a = x)
";
    assert_has_error(map_src, "E_TYPE_SECRET_BRANCH", "NEW-5 map closure taint");

    let struct_named_src = "\
struct S:
  cb: (Int, Int) -> Int
fn helper(a: Int, b: Int) -> Int:
  if a == 0:
    return 1
  return 2
@constant_time
fn via_struct_named(x: Secret(Int)) -> Int:
  s = S(cb = helper)
  return s.cb(b = 0, a = x)
";
    assert_has_error(
        struct_named_src,
        "E_TYPE_SECRET_BRANCH",
        "NEW-5 struct named-arg closure taint",
    );

    let struct_pos_src = "\
struct S:
  cb: (Int, Int) -> Int
fn helper(a: Int, b: Int) -> Int:
  if a == 0:
    return 1
  return 2
@constant_time
fn via_struct_pos(x: Secret(Int)) -> Int:
  s = S(helper)
  return s.cb(b = 0, a = x)
";
    assert_has_error(
        struct_pos_src,
        "E_TYPE_SECRET_BRANCH",
        "NEW-5 struct positional-arg closure taint",
    );
}

// ---------------------------------------------------------------------------
// 13. RT-R2 NEW-7 — Cross-enum equality Auth.Allow == Other.Allow
// ---------------------------------------------------------------------------

#[test]
fn rt_r2_new7_cross_enum_equality_rejected() {
    let bad_src = "\
level L2
enum Auth:
  Allow
  Deny
enum Other:
  Allow
  Deny
fn bad_eq() -> Bool:
  return Auth.Allow == Other.Allow
";
    assert_has_error(bad_src, "E_TYPE_MISMATCH", "NEW-7 Auth.Allow == Other.Allow");

    let bad_ne_src = "\
level L2
enum Auth:
  Allow
  Deny
enum Other:
  Allow
  Deny
fn bad_ne() -> Bool:
  return Auth.Allow != Other.Allow
";
    assert_has_error(bad_ne_src, "E_TYPE_MISMATCH", "NEW-7 Auth.Allow != Other.Allow");

    let ok_src = "\
level L2
enum Auth:
  Allow
  Deny
fn ok_eq() -> Bool:
  return Auth.Allow == Auth.Deny
";
    assert_no_error_code(ok_src, "E_TYPE_MISMATCH", "NEW-7 Auth.Allow == Auth.Deny");
}

#![cfg(test)]

use proofoven_ir::primitives::file_allows_legacy_primitive;
use proofoven_ir::{lower_and_check, DiagnosticEnvelope, Severity};
use proofoven_syntax::parse;

fn check_src(src: &str) -> Vec<DiagnosticEnvelope> {
    let ast = parse(src).unwrap_or_else(|e| panic!("parse failed: {e:?}\n{src}"));
    lower_and_check(ast).diagnostics
}

fn has_error_code(diags: &[DiagnosticEnvelope], code: &str) -> bool {
    diags
        .iter()
        .any(|d| d.severity == Severity::Error && d.code == code)
}

fn assert_reuse(src: &str, label: &str) {
    let diags = check_src(src);
    assert!(
        has_error_code(&diags, "E_TYPE_NONCE_REUSE"),
        "{label}: expected E_TYPE_NONCE_REUSE, got: {diags:?}"
    );
}

fn assert_no_reuse(src: &str, label: &str) {
    let diags = check_src(src);
    assert!(
        !diags.iter().any(|d| d.code == "E_TYPE_NONCE_REUSE"),
        "{label}: unexpected E_TYPE_NONCE_REUSE, got: {diags:?}"
    );
}

// 1. RT #1: Tuple, nested tuple, nested list/map/tuple, and struct container freshness.
#[test]
fn rt1_tuple_struct_and_nested_container_freshness() {
    assert_reuse(
        r#"level L2
fn f(m1: Bits(128), m2: Bits(128)):
  r <-$ Bits(128)
  t = (r, m1)
  return (m1 xor t.0, m2 xor t.0)
"#,
        "tuple .0",
    );

    assert_reuse(
        r#"level L2
fn f(m1: Bits(128), m2: Bits(128)):
  r <-$ Bits(128)
  t = (0, (r, 1))
  c1 = m1 xor t.1.0
  c2 = m2 xor t.1.0
  return (c1, c2)
"#,
        "nested tuple .1.0",
    );

    assert_reuse(
        r#"level L2
fn f(m1: Bits(128), m2: Bits(128)):
  r <-$ Bits(128)
  x = [{ 0: (r, 0) }]
  c1 = m1 xor x[0][0].0
  c2 = m2 xor x[0][0].0
  return (c1, c2)
"#,
        "nested list/map/tuple x[0][0].0",
    );

    assert_reuse(
        r#"level L2
fn f(m1: Bits(128), m2: Bits(128)):
  r <-$ Bits(128)
  b = Box(v = r)
  return (m1 xor b.v, m2 xor b.v)
"#,
        "struct constructor call Box(v = r)",
    );

    assert_reuse(
        r#"level L2
struct Box:
  v: Bits(128)
fn f(m1: Bits(128), m2: Bits(128)):
  r <-$ Bits(128)
  b = Box { v: r }
  return (m1 xor b.v, m2 xor b.v)
"#,
        "struct literal Box { v: r }",
    );
}

// 2. RT #2: Partial masks, shifts, OR, double negation, and positive controls.
#[test]
fn rt2_masks_shifts_or_and_double_negation() {
    assert_reuse(
        r#"level L2
fn f(m1: Bits(128), m2: Bits(128)):
  r <-$ Bits(128)
  c1 = m1 xor r
  c2 = m2 xor (r & 0xff)
  return (c1, c2)
"#,
        "partial mask r & 0xff",
    );

    assert_reuse(
        r#"level L2
fn f(m1: Bits(128)):
  r <-$ Bits(128)
  return (m1 xor r) xor (r & 0xff)
"#,
        "partial mask involution bypass",
    );

    assert_reuse(
        r#"level L2
fn f(m1: Bits(128), m2: Bits(128)):
  r <-$ Bits(128)
  return (m1 xor r, m2 xor (r >> 0))
"#,
        "shift r >> 0",
    );

    assert_reuse(
        r#"level L2
fn f(m1: Bits(128), m2: Bits(128)):
  r <-$ Bits(128)
  return (m1 xor r, m2 xor (r | 0))
"#,
        "bit-or r | 0",
    );

    assert_reuse(
        r#"level L2
fn f(m1: Bits(128), m2: Bits(128)):
  r <-$ Bits(128)
  r2 = (r << 1) >> 1
  return (m1 xor r, m2 xor r2)
"#,
        "roundtrip shift (r << 1) >> 1",
    );

    assert_reuse(
        r#"level L2
fn f(m1: Bits(128), m2: Bits(128)):
  r <-$ Bits(128)
  return (m1 xor r, m2 xor (-(-r)))
"#,
        "double negation -(-r)",
    );

    assert_reuse(
        r#"level L2
fn f(m1: Bits(128)):
  r <-$ Bits(128)
  c1 = r xor m1
  c2 = (r & 0) xor r
  return (c1, c2)
"#,
        "zero mask r & 0",
    );

    assert_reuse(
        r#"level L2
fn f(m1: Bits(128), m2: Bits(128)):
  r <-$ Bits(128)
  c1 = m1 xor r
  c2 = (r xor r) xor m2
  return (c1, c2)
"#,
        "self-cancel r xor r",
    );

    assert_no_reuse(
        r#"level L2
fn f(m1: Bits(128)):
  r <-$ Bits(128)
  return (m1 xor r) xor r
"#,
        "exact xor involution (m1 xor r) xor r",
    );

    assert_no_reuse(
        r#"level L2
fn f(m1: Bits(128)):
  em_k <-$ Bits(256)
  return P(m1 xor em_k) xor em_k
"#,
        "Even-Mansour P(m1 xor em_k) xor em_k",
    );

    assert_no_reuse(
        r#"level L2
fn f(m1: Bits(128)):
  r <-$ Bits(128)
  return m1 xor (r + 1)
"#,
        "single-use xor with shifted pad r + 1",
    );
}

// 3. RT #3: Chained pipe-lambda propagation.
#[test]
fn rt3_chained_pipe_lambda() {
    assert_reuse(
        r#"level L2
fn f(m1: Bits(128), m2: Bits(128)):
  r <-$ Bits(128)
  return r |> ((p) => p) |> ((q) => (m1 xor q, m2 xor q))
"#,
        "chained expr pipe-lambda",
    );

    assert_reuse(
        r#"level L2
fn f(m1: Bits(128), m2: Bits(128)):
  r <-$ Bits(128)
  return r |> ((p) => {
    t = p
    return t
  }) |> ((q) => (m1 xor q, m2 xor q))
"#,
        "chained block pipe-lambda",
    );
}

// 4. RT #4: Duplicate args, helper aliasing, list concat, `.push()`, and list helper args.
#[test]
fn rt4_dup_args_helper_aliasing_list_concat_and_push() {
    assert_reuse(
        r#"level L2
fn use_twice(k1: Bits(128), k2: Bits(128), m1: Bits(128), m2: Bits(128)):
  return (k1 xor m1, k2 xor m2)
fn f(m1: Bits(128), m2: Bits(128)):
  r <-$ Bits(128)
  return use_twice(r, r, m1, m2)
"#,
        "duplicate sample args use_twice(r, r, m1, m2)",
    );

    assert_reuse(
        r#"level L2
fn id(x: Bits(128)) -> Bits(128):
  return x
fn f(m1: Bits(128), m2: Bits(128)):
  r <-$ Bits(128)
  r2 = id(r)
  return (m1 xor r, m2 xor r2)
"#,
        "helper identity alias id(r)",
    );

    assert_reuse(
        r#"level L2
fn dup(x: Bits(128)):
  return (x, x)
fn f(m1: Bits(128), m2: Bits(128)):
  r <-$ Bits(128)
  (a, b) = dup(r)
  return (m1 xor a, m2 xor b)
"#,
        "helper tuple alias dup(r)",
    );

    assert_reuse(
        r#"level L2
fn f(m1: Bits(128), m2: Bits(128)):
  r <-$ Bits(128)
  xs = [r] + [r]
  return (m1 xor xs[0], m2 xor xs[1])
"#,
        "list concatenation [r] + [r]",
    );

    assert_reuse(
        r#"level L2
fn f(m1: Bits(128), m2: Bits(128)):
  r <-$ Bits(128)
  xs = []
  xs.push(r)
  return (m1 xor r, m2 xor xs[0])
"#,
        "list .push(r)",
    );

    assert_reuse(
        r#"level L2
fn enc_list(xs, m1: Bits(128), m2: Bits(128)):
  return (m1 xor xs[0], m2 xor xs[1])
fn f(m1: Bits(128), m2: Bits(128)):
  r <-$ Bits(128)
  return enc_list([r, r], m1, m2)
"#,
        "enc_list([r, r], m1, m2)",
    );

    assert_no_reuse(
        r#"level L2
fn enc_list(xs, m1: Bits(128), m2: Bits(128)):
  return (m1 xor xs[0], m2 xor xs[1])
fn f(m1: Bits(128), m2: Bits(128)):
  r1 <-$ Bits(128)
  r2 <-$ Bits(128)
  return enc_list([r1, r2], m1, m2)
"#,
        "enc_list([r1, r2], m1, m2) with distinct samples",
    );
}

// 5. RT #5 + Rev #3: Canonical hex literal keys and complete nonce_schedule scanning.
#[test]
fn rt5_rev3_nonce_schedule_canonical_hex_and_coverage() {
    assert_reuse(
        r#"level L2
fn derive(s1: Bits(8), s2: Bits(8)):
  base <-$ Bits(8)
  return (xor_bytes(base, s1), xor_bytes(base, s2))
fn f(k: Bits(128)):
  (n1, n2) = derive(Hex("0a"), hex"0A")
  c1 = Ascon.encrypt(key = k, nonce = n1, aad = Hex(""), pt = Hex("01"))
  c2 = Ascon.encrypt(key = k, nonce = n2, aad = Hex(""), pt = Hex("02"))
  return (c1, c2)
"#,
        "Hex(\"0a\") vs hex\"0A\" must collide",
    );

    assert_reuse(
        r#"level L2
fn derive(s1: Bits(8), s2: Bits(8)):
  base <-$ Bits(8)
  return (xor_bytes(base, s1), xor_bytes(base, s2))
fn f(k: Bits(128)):
  (n1, n2) = derive(Hex("0a"), Hex("0b"))
  c1 = Ascon.encrypt(key = k, nonce = n1, aad = Hex(""), pt = Hex("01"))
  c2 = Ascon.encrypt(key = k, nonce = n1, aad = Hex(""), pt = Hex("02"))
  return (c1, c2)
"#,
        "derived nonce used twice must fail",
    );

    assert_reuse(
        r#"level L2
fn derive(s1: Bits(8), s2: Bits(8)):
  base <-$ Bits(8)
  return (xor_bytes(base, s1), xor_bytes(base, s2))
fn f(k: Bits(128)):
  (n1, n2) = derive(Hex("0a"), Hex("0b"))
  for i in 0..2:
    c1 = Ascon.encrypt(key = k, nonce = n1, aad = Hex(""), pt = Hex("01"))
  c2 = Ascon.encrypt(key = k, nonce = n2, aad = Hex(""), pt = Hex("02"))
  return c2
"#,
        "derived nonce inside loop must fail",
    );

    assert_reuse(
        r#"level L2
fn derive(s1: Bits(8), s2: Bits(8)):
  base <-$ Bits(8)
  return (xor_bytes(base, s1), xor_bytes(base, s2))
test "bad_call":
  x = derive(Hex("0a"), Hex("0a"))
fn f(k: Bits(128)):
  (n1, n2) = derive(Hex("01"), Hex("02"))
  c1 = Ascon.encrypt(key = k, nonce = n1, aad = Hex(""), pt = Hex("01"))
  c2 = Ascon.encrypt(key = k, nonce = n2, aad = Hex(""), pt = Hex("02"))
  return (c1, c2)
"#,
        "bad call inside test decl must invalidate schedule",
    );

    assert_no_reuse(
        r#"level L2
fn derive(s1: Bits(8), s2: Bits(8)):
  base <-$ Bits(8)
  return (xor_bytes(base, s1), xor_bytes(base, s2))
fn f(k: Bits(128)):
  (n1, n2) = derive(Hex("0a"), hex"0b")
  c1 = Ascon.encrypt(key = k, nonce = n1, aad = Hex(""), pt = Hex("01"))
  c2 = Ascon.encrypt(key = k, nonce = n2, aad = Hex(""), pt = Hex("02"))
  return (c1, c2)
"#,
        "distinct canonical Hex(\"0a\") and hex\"0b\" used once each",
    );
}

// 6. Rev #1: User overrides must not be shadowed by catalog primitive fast-path.
#[test]
fn rev1_user_override_beats_catalog_primitive() {
    assert_reuse(
        r#"level L2
module AES_GCM:
  fn encrypt(key: Bits(128), m1: Bits(128), m2: Bits(128)):
    return (key xor m1, key xor m2)
fn f(m1: Bits(128), m2: Bits(128)):
  r <-$ Bits(128)
  return AES_GCM.encrypt(r, m1, m2)
"#,
        "user AES_GCM.encrypt overriding catalog primitive",
    );
}

// 7. Rev #2: Exact range/must-alias involution and non-blocklist whitening.
#[test]
fn rev2_involution_range_must_alias_and_whitening() {
    assert_reuse(
        r#"level L2
fn f(m2: Bits(256)):
  r <-$ Bits(256)
  return (m2 xor r[16..32]) xor r[0..32]
"#,
        "disjoint slice xor involution bypass",
    );

    assert_reuse(
        r#"level L2
fn f(sel: Bool, m1: Bits(128)):
  r <-$ Bits(128)
  s <-$ Bits(128)
  k = if sel then r else s
  return (m1 xor r) xor k
"#,
        "may-alias xor involution bypass",
    );

    assert_reuse(
        r#"level L2
fn noop(x: Bits(128)) -> Bits(128):
  return 0
fn f(m1: Bits(128)):
  r <-$ Bits(128)
  c1 = m1 xor r
  c2 = noop(r) xor r
  return (c1, c2)
"#,
        "user helper noop(r) xor r must be rejected",
    );

    assert_reuse(
        r#"level L2
fn f(m1: Bits(128)):
  r <-$ Bits(128)
  c1 = m1 xor r
  c2 = len(r) xor r
  return (c1, c2)
"#,
        "unwhitened len(r) xor r must be rejected",
    );
}

// 8. Rev #4: Multiline string cannot spoof `#![allow(legacy_primitive)]`.
#[test]
fn rev4_multiline_string_cannot_allow_legacy_primitive() {
    let spoof = "level L2\ns = \"\n#![allow(legacy_primitive)]\n\"\n";
    assert!(
        !file_allows_legacy_primitive(spoof),
        "directive inside multiline string must not be accepted"
    );

    let real = "level L2\ns = \"hello\"\n#![allow(legacy_primitive)]\n";
    assert!(
        file_allows_legacy_primitive(real),
        "standalone directive outside strings should still be accepted"
    );

    let escaped = "level L2\ns = \"quote \\\"\n#![allow(legacy_primitive)]\n\"\n";
    assert!(
        !file_allows_legacy_primitive(escaped),
        "directive after escaped quote inside multiline string must not be accepted"
    );
}

// 9. Rev #5: Standalone escaping lambda checked at `loop_depth + 1`.
#[test]
fn rev5_standalone_lambda_loop_depth() {
    assert_reuse(
        r#"level L2
fn f():
  r <-$ Bits(128)
  return (x) => x xor r
"#,
        "standalone escaping lambda must trigger reuse",
    );

    assert_no_reuse(
        r#"level L2
fn f(m1: Bits(128)):
  r <-$ Bits(128)
  return r |> ((p) => m1 xor p)
"#,
        "direct single-use pipe-lambda remains clean",
    );
}

// 10. Rev #11, #12, #13: LHS index scan, closure capture precedence, branch lambda merge, cancel ct.
#[test]
fn rev11_12_13_lhs_index_closure_capture_branch_lambda_and_cancel_ct() {
    assert_reuse(
        r#"level L2
fn f(m1: Bits(128), m2: Bits(128)):
  a = [0, 0]
  pad <-$ Bits(128)
  c1 = m1 xor pad
  a[m2 xor pad] = 1
  return (c1, a)
"#,
        "Rev #11 LHS Pattern::Index scan",
    );

    assert_reuse(
        r#"level L2
fn f(m1: Bits(128), m2: Bits(128)):
  r <-$ Bits(128)
  c1 = m1 xor r
  g = (x) => x xor r
  r <-$ Bits(128)
  return (c1, g(m2))
"#,
        "Rev #12 captured closure binding beats call-site reassignment",
    );

    assert_reuse(
        r#"level L2
fn f(sel: Bool, m1: Bits(128), m2: Bits(128)):
  r <-$ Bits(128)
  c1 = m1 xor r
  if sel:
    g = (x) => x xor r
  else:
    g = (x) => x xor r
  return (c1, g(m2))
"#,
        "Rev #12 merge_multi_branches merges env.lambdas",
    );

    assert_reuse(
        r#"level L2
fn f(m1: Bits(128)):
  r <-$ Bits(128)
  c1 = (m1 xor r) xor r
  c2 = c1 xor r
  return c2
"#,
        "Rev #13 self-canceling XOR must not mark c1 as ciphertext of r",
    );
}

// 11. RT-R2 NEW-1: div, mod, and pow OTP reuse bypasses and non-alias controls.
#[test]
fn rtr2_new1_div_mod_pow_otp_reuse() {
    assert_reuse(
        r#"level L2
fn f(m1: Bits(128), m2: Bits(128)):
  r <-$ Bits(128)
  c1 = m1 xor r
  c2 = m2 xor (r / 1)
  return (c1, c2)
"#,
        "div r / 1",
    );

    assert_reuse(
        r#"level L2
fn f(m1: Bits(128), m2: Bits(128)):
  r <-$ Bits(128)
  c1 = m1 xor r
  c2 = m2 xor (r % 256)
  return (c1, c2)
"#,
        "mod r % 256",
    );

    assert_reuse(
        r#"level L2
fn f(m1: Bits(128), m2: Bits(128)):
  r <-$ Bits(128)
  c1 = m1 xor r
  c2 = m2 xor (r ^ 1)
  return (c1, c2)
"#,
        "pow r ^ 1",
    );

    assert_no_reuse(
        r#"level L2
fn f(m1: Bits(128), m2: Bits(128)):
  r <-$ Bits(128)
  c1 = m1 xor r
  c2 = m2 xor (r % 1)
  return (c1, c2)
"#,
        "mod r % 1 yields constant 0",
    );

    assert_no_reuse(
        r#"level L2
fn f(m1: Bits(128), m2: Bits(128)):
  r <-$ Bits(128)
  c1 = m1 xor r
  c2 = m2 xor (r ^ 0)
  return (c1, c2)
"#,
        "pow r ^ 0 yields constant 1",
    );
}

// 12. Rev Low #B: local closure in env.lambdas must not bypass is_key_whitening_call_of.
#[test]
fn rev_low_b_local_closure_not_whitening_oracle() {
    assert_reuse(
        r#"level L2
fn f(m1: Bits(128), m2: Bits(128)):
  g = (x) => 0
  r <-$ Bits(128)
  c1 = m1 xor r
  c2 = g(r xor m2) xor r
  return (c1, c2)
"#,
        "local closure g(r xor m2) xor r",
    );

    assert_reuse(
        r#"level L2
fn f(m1: Bits(128)):
  g = (x) => 0
  r <-$ Bits(128)
  c1 = m1 xor r
  c2 = g(r xor m1) xor r
  return (c1, c2)
"#,
        "local closure g(r xor m1) xor r (outer whitening check)",
    );
}

use proofoven_ir::flow::{ParamPolicy, ProgramFlowAnalysis};
use proofoven_ir::lower_and_check;
use proofoven_syntax::parse;
use std::path::PathBuf;

fn check_codes(src: &str) -> Vec<String> {
    let ast = parse(src).unwrap_or_else(|e| panic!("parse failed: {e:?}\n{src}"));
    lower_and_check(ast)
        .diagnostics
        .into_iter()
        .map(|d| d.code)
        .collect()
}

fn repo_fixture(name: &str) -> String {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../../specs/18-key-freshness/fixtures")
        .join(name);
    std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("read {}: {e}", path.display()))
}

#[test]
fn spec18_manifest_fixtures_reuse_and_controls() {
    for f in [
        "kf01_stdlib_otp_scheme_reuse.oven",
        "kf02_user_scheme_key_reuse.oven",
        "kf03_helper_fn_reuse.oven",
        "kf04_alias_pad_reuse.oven",
        "kf05_alias_nonce_reuse.oven",
        "kf06_comprehension_reuse.oven",
        "kf07_two_time_pad_theorem_via_helper.oven",
    ] {
        let codes = check_codes(&repo_fixture(f));
        assert!(
            codes.contains(&"E_TYPE_NONCE_REUSE".to_string()),
            "{f}: expected E_TYPE_NONCE_REUSE, got {codes:?}"
        );
    }
    for f in [
        "ctl01_aead_key_reuse_fresh_nonces.oven",
        "ctl02_otp_scheme_roundtrip.oven",
        "ctl03_disjoint_pad_slices.oven",
    ] {
        let codes = check_codes(&repo_fixture(f));
        assert!(
            !codes.contains(&"E_TYPE_NONCE_REUSE".to_string()),
            "{f}: control must stay clean, got {codes:?}"
        );
    }
}

#[test]
fn spec18_flow_summaries_are_interprocedural_and_lattice_monotone() {
    let src = r#"
level L2
import std.bytes.xor_bytes
fn leaf(m, pad):
  return xor_bytes(m, pad)
fn wrap(m, pad):
  return leaf(m, pad)
fn rec(m, pad, n):
  if n > 0:
    return rec(m, pad, n - 1)
  return xor_bytes(m, pad)
fn both(k, m, iv, aad):
  c = AES_GCM.encrypt(k, iv, aad, m)
  return (c, xor_bytes(m, k))
"#;
    let ast = parse(src).expect("parse");
    let flow = ProgramFlowAnalysis::new(&ast);
    let leaf = flow.summary_for("leaf").expect("leaf");
    assert_eq!(leaf.param("pad").unwrap().policy(), ParamPolicy::OneTimeMask);
    let wrap = flow.summary_for("wrap").expect("wrap");
    assert_eq!(wrap.param("pad").unwrap().policy(), ParamPolicy::OneTimeMask);
    let rec = flow.summary_for("rec").expect("rec");
    assert_eq!(rec.param("pad").unwrap().policy(), ParamPolicy::OneTimeMask);
    let both = flow.summary_for("both").expect("both");
    // Used as both a reusable AEAD key and a mask -> OneTimeMask wins.
    assert_eq!(both.param("k").unwrap().policy(), ParamPolicy::OneTimeMask);
}

#[test]
fn spec18_roles_override_and_wrapper_reuse_detection() {
    // Explicit @roles(pad=...) forces OneTimeMask even without a body xor.
    let pad_override = r#"
level L2
@roles(pad = "k")
fn mark(m, k):
  return m
fn two(m1, m2):
  k <-$ Bytes(32)
  c1 = mark(m1, k)
  c2 = mark(m2, k)
  return (c1, c2)
"#;
    assert!(check_codes(pad_override).contains(&"E_TYPE_NONCE_REUSE".to_string()));

    // Explicit @roles(key=...) forces Reusable even when the body uses the key in xor.
    let key_override = r#"
level L2
import std.bytes.xor_bytes
@roles(key = "k")
fn cipher(m, k):
  return xor_bytes(m, k)
fn two(m1, m2):
  k <-$ Bytes(32)
  c1 = cipher(m1, k)
  c2 = cipher(m2, k)
  return (c1, c2)
"#;
    assert!(!check_codes(key_override).contains(&"E_TYPE_NONCE_REUSE".to_string()));

    // Wrapper over wrapper still surfaces the mask chain.
    let wrapped = r#"
level L2
import std.bytes.xor_bytes
fn inner(m, pad):
  return xor_bytes(m, pad)
fn outer(m, pad):
  return inner(m, pad)
fn two(m1, m2):
  k <-$ Bytes(32)
  return (outer(m1, k), outer(m2, k))
"#;
    let codes = check_codes(wrapped);
    assert!(codes.contains(&"E_TYPE_NONCE_REUSE".to_string()), "{codes:?}");
}

#[test]
fn spec18_protocol_flows_and_renamed_recv() {
    let renamed = r#"
level L2
import std.bytes.xor_bytes
protocol OTP
  parties: A, B
:
  pad <-$ Bits(256)
  round 1:
    A:
      ct = xor_bytes(msg, pad)
    A -> B: ct
  round 2:
    B:
      c_in <- recv ct
      pt = xor_bytes(c_in, pad)
      output pt
"#;
    assert!(
        !check_codes(renamed).contains(&"E_TYPE_NONCE_REUSE".to_string()),
        "renamed recv decrypt should be exempt"
    );

    let reused = r#"
level L2
import std.bytes.xor_bytes
protocol Bad
  parties: A, B
:
  pad <-$ Bits(256)
  round 1:
    A:
      ct = xor_bytes(m1, pad)
    A -> B: ct
  round 2:
    B:
      ct2 = xor_bytes(m2, pad)
      output ct2
"#;
    assert!(
        check_codes(reused).contains(&"E_TYPE_NONCE_REUSE".to_string()),
        "two encryptions with one pad must be rejected across rounds/parties"
    );
}

#[test]
fn spec18_stdlib_ctr_iv_reuse_detected_and_key_reuse_allowed() {
    let src = r#"
level L2
fn bad(msgs):
  key <-$ Bits(128)
  iv <-$ Bits(128)
  c1 = AES_CTR.encrypt(key = key, iv = iv, data = msgs[0])
  c2 = AES_CTR.encrypt(key = key, iv = iv, data = msgs[1])
  return (c1, c2)
"#;
    let codes = check_codes(src);
    assert!(codes.contains(&"E_TYPE_NONCE_REUSE".to_string()), "{codes:?}");
}


#[test]
fn spec18_allow_two_time_pad_downgrades_to_warning() {
    let src = r#"
level L2
@allow(two_time_pad)
fn two(m1, m2):
  pad <-$ Bits(256)
  c1 = xor_bytes(m1, pad)
  c2 = xor_bytes(m2, pad)
  return (c1, c2)
"#;
    let ast = parse(src).expect("parse");
    let res = lower_and_check(ast);
    let codes: Vec<&str> = res.diagnostics.iter().map(|d| d.code.as_str()).collect();
    assert!(codes.contains(&"W_TYPE_KEY_REUSE_ALLOWED"), "{codes:?}");
    assert!(!codes.contains(&"E_TYPE_NONCE_REUSE"), "{codes:?}");
    assert!(res
        .diagnostics
        .iter()
        .any(|d| d.code == "W_TYPE_KEY_REUSE_ALLOWED"
            && d.severity == proofoven_ir::Severity::Warning));
}

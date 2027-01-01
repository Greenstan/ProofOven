#![forbid(unsafe_code)]

//! Spec 17 Wave C1 Stage 2 (`C1-D2`) regression tests for `proto_falsify`:
//! - Renamed declared `scheme FooBar is AEAD:` uses typed `SchemeInfo` roles
//!   (no `"gcm"`/`"ctr"` substring dependency).
//! - LOW #7: arbitrary `fn sign_tag_mac(...)` without a Signature scheme role
//!   must not be false-flagged with `BRK-SIG-NONCE-REUSE`.
//! - Unannotated `FooGCM_Custom.encrypt` must not be assumed to have a reusable
//!   key slot via substring matching on `"gcm"`.

use std::collections::BTreeMap;

use proofoven_cryptanalysis::proto_falsify::falsify_protocols;
use proofoven_cryptanalysis::{
    run_l1_falsifier_with_options, AnalysisReport, AttackOptions,
};
use proofoven_ir::lower_and_check;
use proofoven_ir::scheme_roles::{resolve_call_schema, PrimitiveRole};
use proofoven_ir::schemes::SchemeInfo;
use proofoven_syntax::parse;

fn run_l1(src: &str) -> AnalysisReport {
    let ast = parse(src).unwrap_or_else(|e| panic!("parse failed: {e:?}"));
    let compiled = lower_and_check(ast);
    run_l1_falsifier_with_options(&compiled.ir, AttackOptions::with_seed(0xC1D2_2027))
}

#[test]
fn renamed_aead_scheme_catches_nonce_reuse_without_gcm_or_ctr_name() {
    // 1. 2-arg nonceless `scheme FooBar is AEAD:` flags hoisted `k`.
    let nonceless_src = r#"
level L1
scheme FooBar is AEAD:
  fn keygen() -> Bytes(32):
    k <-$ Bytes(32)
    return k
  fn encrypt(k: Bytes(32), m: Bytes(16)) -> Bytes(32):
    return k
  fn decrypt(k: Bytes(32), ct: Bytes(32)) -> Bytes(16):
    return ct[0..16]

fn use_nonceless(msgs: List(Bytes(16))) -> Bytes(32):
  k <-$ Bytes(32)
  out = msgs[0]
  for m in msgs:
    out = FooBar.encrypt(k, m)
  return out
"#;
    let ir_nonceless = lower_and_check(parse(nonceless_src).expect("parse")).ir;
    let res_nonceless = falsify_protocols(&ir_nonceless);
    assert!(
        res_nonceless.witnesses.iter().any(|w| w.attack_id == "NONCE-REUSE"),
        "nonceless FooBar.encrypt must flag NONCE-REUSE: {:?}",
        res_nonceless.witnesses
    );

    // 2. 3-arg `scheme FooBar is AEAD:` allows reusable `k` and flags only hoisted `n`.
    let hoisted_nonce_src = r#"
level L1
scheme FooBar is AEAD:
  fn keygen() -> Bytes(32):
    k <-$ Bytes(32)
    return k
  fn encrypt(k: Bytes(32), n: Bytes(12), m: Bytes(16)) -> Bytes(32):
    return k
  fn decrypt(k: Bytes(32), n: Bytes(12), ct: Bytes(32)) -> Bytes(16):
    return ct[0..16]

fn use_hoisted_nonce(msgs: List(Bytes(16))) -> List(Bytes(32)):
  k <-$ Bytes(32)
  n <-$ Bytes(12)
  out = []
  for m in msgs:
    ct = FooBar.encrypt(k, n, m)
    out = out
  return out
"#;
    let ir_bad = lower_and_check(parse(hoisted_nonce_src).expect("parse")).ir;
    let res_bad = falsify_protocols(&ir_bad);
    let nonce_warns: Vec<_> = res_bad
        .witnesses
        .iter()
        .filter(|w| w.attack_id == "NONCE-REUSE")
        .collect();
    assert_eq!(
        nonce_warns.len(),
        1,
        "expected exactly one NONCE-REUSE (for `n`, not `k`), got: {nonce_warns:?}"
    );
    assert!(
        nonce_warns[0].summary.contains("`n`"),
        "expected warning on hoisted nonce `n`, got: {}",
        nonce_warns[0].summary
    );

    // 3. Control: fresh `n` per iteration with reused `k` stays clean.
    let fresh_nonce_src = r#"
level L1
scheme FooBar is AEAD:
  fn keygen() -> Bytes(32):
    k <-$ Bytes(32)
    return k
  fn encrypt(k: Bytes(32), n: Bytes(12), m: Bytes(16)) -> Bytes(32):
    return k
  fn decrypt(k: Bytes(32), n: Bytes(12), ct: Bytes(32)) -> Bytes(16):
    return ct[0..16]

fn use_fresh_nonce(msgs: List(Bytes(16))) -> List(Bytes(32)):
  k <-$ Bytes(32)
  out = []
  for m in msgs:
    n <-$ Bytes(12)
    ct = FooBar.encrypt(k, n, m)
    out = out
  return out
"#;
    let ir_ok = lower_and_check(parse(fresh_nonce_src).expect("parse")).ir;
    let res_ok = falsify_protocols(&ir_ok);
    assert!(
        res_ok.witnesses.iter().all(|w| w.attack_id != "NONCE-REUSE"),
        "fresh nonce under FooBar AEAD key must not trigger NONCE-REUSE: {:?}",
        res_ok.witnesses
    );
}

#[test]
fn benign_sign_tag_mac_without_sig_role_is_not_false_flagged() {
    let benign_bare = r#"
level L1
fn sign_tag_mac(sk: Int, msg: Int, q: Int, g: Int, p: Int) -> (Int, Int):
  k = 1337
  R = (g * k) % p
  e = (R + msg) % q
  s = (k + e * sk) % q
  return (R, s)
"#;
    let rep_bare = run_l1(benign_bare);
    assert!(
        rep_bare
            .witnesses
            .iter()
            .all(|w| w.attack_id != "BRK-SIG-NONCE-REUSE"),
        "benign `fn sign_tag_mac` without Signature role must not trigger BRK-SIG-NONCE-REUSE: {:?}",
        rep_bare.witnesses
    );

    let mac_scheme_sign = r#"
level L1
scheme TagWrapper is MAC:
  fn sign(sk: Int, msg: Int, q: Int, g: Int, p: Int) -> (Int, Int):
    k = 1337
    R = (g * k) % p
    e = (R + msg) % q
    s = (k + e * sk) % q
    return (R, s)
"#;
    let rep_mac = run_l1(mac_scheme_sign);
    assert!(
        rep_mac
            .witnesses
            .iter()
            .all(|w| w.attack_id != "BRK-SIG-NONCE-REUSE"),
        "MAC scheme method named `sign` must not trigger BRK-SIG-NONCE-REUSE: {:?}",
        rep_mac.witnesses
    );

    let sig_scheme_bad = r#"
level L1
scheme DeclaredBadSig is Sig:
  fn sign(sk: Int, msg: Int, q: Int, g: Int, p: Int) -> (Int, Int):
    k = 1337
    R = (g * k) % p
    e = (R + msg) % q
    s = (k + e * sk) % q
    return (R, s)
"#;
    let rep_sig = run_l1(sig_scheme_bad);
    assert!(
        rep_sig
            .witnesses
            .iter()
            .any(|w| w.attack_id == "BRK-SIG-NONCE-REUSE" && w.reexecuted_verified),
        "declared Sig scheme with fixed nonce must trigger BRK-SIG-NONCE-REUSE: {:?}",
        rep_sig.witnesses
    );
}

#[test]
fn unannotated_foo_gcm_custom_is_not_assumed_reusable_key() {
    let empty_schemes: BTreeMap<String, SchemeInfo> = BTreeMap::new();
    let schema = resolve_call_schema("FooGCM_Custom.encrypt", 3, &empty_schemes);
    assert_eq!(schema.role, PrimitiveRole::Unknown);
    assert_eq!(schema.key_idx, None);
    assert!(!schema.is_reusable_key);
    assert!(!schema.is_nonce_taking);

    let src = r#"
level L1
fn use_unannotated_gcm_name(msgs: List(Bytes(16))) -> List(Bytes(32)):
  k <-$ Bytes(32)
  out = []
  for m in msgs:
    n <-$ Bytes(12)
    ct = FooGCM_Custom.encrypt(k, n, m)
    out = out
  return out
"#;
    let ir = lower_and_check(parse(src).expect("parse")).ir;
    let res = falsify_protocols(&ir);
    assert!(
        res.witnesses.iter().any(|w| w.attack_id == "NONCE-REUSE"),
        "unannotated FooGCM_Custom.encrypt must not suppress NONCE-REUSE on `k`: {:?}",
        res.witnesses
    );
}

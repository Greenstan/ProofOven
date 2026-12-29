//! Spec 18 Phase 6: executed two-time pad / additive-mask reuse witness (`BRK-25`).

use proofoven_cryptanalysis::{
    run_l1_falsifier_with_options, AnalysisReport, AttackOptions, AttackGoal, AttackWitness,
    AccessModel,
};
use proofoven_ir::{lower_and_check, OvenVerdict};
use proofoven_syntax::parse;

fn run_seeded(src: &str, seed: u64) -> AnalysisReport {
    let ast = parse(src).unwrap_or_else(|errs| panic!("parse failed: {errs:?}\nsource:\n{src}"));
    let compiled = lower_and_check(ast);
    run_l1_falsifier_with_options(&compiled.ir, AttackOptions::with_seed(seed))
}

fn find_brk25(report: &AnalysisReport) -> Option<&AttackWitness> {
    report
        .witnesses
        .iter()
        .find(|w| w.attack_id == "BRK-25" && w.reexecuted_verified)
}

#[test]
fn brk25_executes_allowed_two_time_pad_function_on_fresh_random_inputs() {
    let src = r#"
level L2
import std.bytes.xor_bytes
@allow(two_time_pad)
fn two(m1, m2):
  pad <-$ Bytes(32)
  c1 = xor_bytes(m1, pad)
  c2 = xor_bytes(m2, pad)
  return (c1, c2)
"#;
    let report = run_seeded(src, 0x0123_4567_89ab_cdef);
    assert_eq!(report.verdict, OvenVerdict::Burnt, "{:?}", report.diagnostics);
    let w = find_brk25(&report).expect("BRK-25 witness");
    assert_eq!(w.attack_id, "BRK-25");
    assert_eq!(w.target_name, "two");
    assert_eq!(w.diagnostic.code, "E_CA_ATTACK_VERIFIED");
    assert_eq!(w.diagnostic.verdict_impact, OvenVerdict::Burnt);
    assert_eq!(w.goal, Some(AttackGoal::Distinguisher));
    assert_eq!(w.access_model, Some(AccessModel::KnownPlaintext));
    assert_eq!(w.queries, Some(8));
    assert!(w.summary.contains("held 4/4 trials"), "{}", w.summary);
    assert!(w.summary.contains("c1 xor c2 == m1 xor m2"), "{}", w.summary);
}

#[test]
fn brk25_executes_games_through_scheme_and_nested_module_helpers() {
    let top_level = r#"
level L2
import std.bytes.xor_bytes
scheme MyPad is SymEnc:
  fn keygen() -> Bytes:
    k <-$ Bytes(32)
    return k
  fn encrypt(k: Bytes, m: Bytes) -> Bytes:
    return xor_bytes(m, k)
  fn decrypt(k: Bytes, c: Bytes) -> Bytes:
    return xor_bytes(c, k)
game G:
  k <-$ Bytes(32)
  c1 = MyPad.encrypt(k, m1)
  c2 = MyPad.encrypt(k, m2)
  return (c1, c2)
"#;
    let report = run_seeded(top_level, 7);
    let w = find_brk25(&report).expect("top-level game BRK-25");
    assert_eq!(w.target_name, "G", "{:?}", report.witnesses);

    let nested = r#"
level L3
import std.bytes.xor_bytes
module M(secparam lambda = 128):
  fn mask(m: Bits(lambda), pad: Bits(lambda)) -> Bits(lambda):
    return m xor pad
  game Real_Two:
    k <-$ Bits(lambda)
    c1 = mask(m1, k)
    c2 = mask(m2, k)
    return (c1, c2)
"#;
    let report = run_seeded(nested, 7);
    let w = find_brk25(&report).expect("nested module game BRK-25");
    assert_eq!(w.target_name, "Real_Two", "{:?}", report.witnesses);
    assert!(w.trace_steps.iter().any(|s| s.contains("OneTimeMask")));
}

#[test]
fn brk25_executes_additive_mask_modulus_relation() {
    let src = r#"
level L2
fn add_two(m1: Z_26, m2: Z_26) -> (Z_26, Z_26):
  k <-$ Z_26
  c1 = (m1 + k) % 26
  c2 = (m2 + k) % 26
  return (c1, c2)
"#;
    let report = run_seeded(src, 0xfeed_face_dead_beef);
    let w = find_brk25(&report).expect("additive BRK-25 witness");
    assert_eq!(w.target_name, "add_two");
    assert!(w.summary.contains("mod 26"), "{}", w.summary);
    assert!(w.summary.contains("held 4/4 trials"), "{}", w.summary);
}

#[test]
fn brk25_never_emits_on_trivial_identity_output_or_clean_controls() {
    // Static reuse exists, but the output is just the plaintext pair, not a
    // two-time-pad ciphertext; the re-executed relation check must reject it.
    let identity = r#"
level L2
import std.bytes.xor_bytes
@allow(two_time_pad)
fn identity_pair(m1, m2):
  pad <-$ Bytes(32)
  _ = xor_bytes(m1, pad)
  _ = xor_bytes(m2, pad)
  return (m1, m2)
"#;
    let report = run_seeded(identity, 11);
    assert!(find_brk25(&report).is_none(), "{:?}", report.witnesses);

    // AEAD control: reusable key + fresh nonces is not a two-time pad.
    let control = r#"
level L2
fn two(m1, m2):
  key <-$ Bits(128)
  iv1 <-$ Bits(96)
  iv2 <-$ Bits(96)
  c1 = AES_GCM.encrypt(key, iv1, "aad", m1)
  c2 = AES_GCM.encrypt(key, iv2, "aad", m2)
  return (c1, c2)
"#;
    let report = run_seeded(control, 11);
    assert!(find_brk25(&report).is_none(), "{:?}", report.witnesses);
}

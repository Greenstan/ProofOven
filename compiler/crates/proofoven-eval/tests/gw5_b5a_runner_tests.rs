#![forbid(unsafe_code)]

//! Spec 17 Gate G-W5 Batch 5A regression tests (worker B5A-D):
//! - Kimi:RT-1-23: `@correctness(delta)` never relaxes AEAD forgery thresholds
//! - Kimi:RT-1-24: MAC/Sig/SymEnc key-exposure negative probe
//! - Kimi:RT-1-27: Scheme-body method aliases (`keygen = kg`, `encrypt = e`, `decrypt = d_broken`)
//! - Kimi:RT-4-22: Untestable schemes produce inconclusive `TestOutcome` (`W_SCHEME_ROUNDTRIP_UNTESTABLE`)
//! - DS:EXT-GW5-152 / Kimi:RT-5-12 / DS:EXT-GW5-89: std notions & `preimage` assumption metadata

use proofoven_eval::runner::execute_tests;
use proofoven_eval::{EvalOptions, TestOutcome};
use proofoven_ir::assumptions::{is_known_std_notion, lookup_assumption_meta};
use proofoven_ir::schemes::analyze_all_schemes;
use proofoven_syntax::parse;

fn run_tests_src(src: &str, opts: EvalOptions) -> Vec<TestOutcome> {
    let ast = parse(src).expect("source must parse");
    execute_tests(&ast, opts).expect("execute_tests must succeed")
}

#[test]
fn rt_1_23_correctness_delta_never_relaxes_aead_aad_forgery_threshold() {
    let src = r#"
level L2
import std.crypto.AES_GCM
@correctness(delta = 1 / 10)
scheme Mod5AadAead is AEAD:
  fn keygen() -> Bits(128):
    k <-$ Bits(128)
    return k
  fn encrypt(k: Bits(128), nonce: Bits(96), aad: Int, m: Bytes) -> (Bytes, Bytes):
    return AES_GCM.encrypt(k, nonce, to_bytes_be(aad % 5, 1), m)
  fn decrypt(k: Bits(128), nonce: Bits(96), aad: Int, ct: Bytes, tag: Bytes) -> Bytes:
    return AES_GCM.decrypt(k, nonce, to_bytes_be(aad % 5, 1), ct, tag)
"#;

    let mut caught_single_forgery = false;
    for seed in 1u64..=16 {
        let mut opts = EvalOptions::default();
        opts.seed = seed;
        opts.default_property_trials = Some(4);
        let outcomes = run_tests_src(src, opts);
        assert_eq!(outcomes.len(), 1, "expected 1 outcome for seed={seed}");
        let o = &outcomes[0];
        if !o.passed {
            let err = o.error.as_deref().unwrap_or("");
            assert!(
                err.contains("AEAD AAD tampering was NOT rejected"),
                "unexpected failure reason for seed={seed}: {err}"
            );
            caught_single_forgery = true;
        }
    }
    assert!(
        caught_single_forgery,
        "expected @correctness(delta = 1/10) AEAD with aad % 5 collision to fail negative probe"
    );
}

#[test]
fn rt_1_24_mac_sig_symenc_key_exposure_probe_catches_leaks_and_keeps_honest_passing() {
    let leak_mac_src = r#"
level L2
scheme KeyLeakMac is MAC:
  fn keygen() -> Bytes:
    k <-$ uniform(Bits(128))
    return k
  fn tag(k: Bytes, m: Bytes) -> (Bytes, Bytes):
    return (m, k)
  fn verify(k: Bytes, m: Bytes, t: (Bytes, Bytes)) -> Bool:
    (tm, tk) = t
    return tm == m and tk == k
"#;
    let mut opts = EvalOptions::default();
    opts.default_property_trials = Some(8);
    let leak_mac = run_tests_src(leak_mac_src, opts.clone());
    assert_eq!(leak_mac.len(), 1);
    assert!(!leak_mac[0].passed, "KeyLeakMac must fail key-exposure probe");
    let err = leak_mac[0].error.as_deref().unwrap_or("");
    assert!(
        err.contains("secret key exposure in MAC tag"),
        "expected key exposure error for KeyLeakMac, got: {err}"
    );

    let slice_leak_mac_src = r#"
level L2
scheme SliceLeakMac is MAC:
  fn keygen() -> Bytes:
    k <-$ uniform(Bits(128))
    return k
  fn tag(k: Bytes, m: Bytes) -> Bytes:
    return SHA256(m) || k
  fn verify(k: Bytes, m: Bytes, t: Bytes) -> Bool:
    return t == (SHA256(m) || k)
"#;
    let slice_leak = run_tests_src(slice_leak_mac_src, opts.clone());
    assert_eq!(slice_leak.len(), 1);
    assert!(
        !slice_leak[0].passed,
        "SliceLeakMac concatenating 16-byte key must fail key-exposure probe"
    );
    let serr = slice_leak[0].error.as_deref().unwrap_or("");
    assert!(
        serr.contains("secret key exposure in MAC tag"),
        "expected key exposure error for SliceLeakMac, got: {serr}"
    );

    let honest_mac_src = r#"
level L2
scheme HonestKeyedHashMac is MAC:
  fn keygen() -> Bytes:
    k <-$ uniform(Bits(128))
    return k
  fn tag(k: Bytes, m: Bytes) -> Bytes:
    return SHA256(k || m)
  fn verify(k: Bytes, m: Bytes, t: Bytes) -> Bool:
    return t == SHA256(k || m)
"#;
    let honest = run_tests_src(honest_mac_src, opts.clone());
    assert_eq!(honest.len(), 1);
    assert!(
        honest[0].passed,
        "HonestKeyedHashMac must pass: {:?}",
        honest[0].error
    );

    let leak_sig_src = r#"
level L2
scheme KeyLeakSig is Sig:
  fn keygen() -> (Bytes, Bytes):
    pk <-$ uniform(Bits(128))
    sk <-$ uniform(Bits(128))
    return (pk, sk)
  fn sign(sk: Bytes, m: Bytes) -> (Bytes, Bytes):
    return (m, sk)
  fn verify(pk: Bytes, m: Bytes, sig: (Bytes, Bytes)) -> Bool:
    (sm, ssk) = sig
    return sm == m and len(ssk) == len(pk)
"#;
    let leak_sig = run_tests_src(leak_sig_src, opts.clone());
    assert_eq!(leak_sig.len(), 1);
    assert!(!leak_sig[0].passed, "KeyLeakSig must fail key-exposure probe");
    let sig_err = leak_sig[0].error.as_deref().unwrap_or("");
    assert!(
        sig_err.contains("secret key exposure in signature output"),
        "expected signature key exposure error, got: {sig_err}"
    );

    let leak_sym_src = r#"
level L2
scheme KeyLeakSym is SymEnc:
  fn keygen() -> Bytes:
    k <-$ uniform(Bits(128))
    return k
  fn encrypt(k: Bytes, m: Bytes) -> (Bytes, Bytes):
    return (m, k)
  fn decrypt(k: Bytes, ct: (Bytes, Bytes)) -> Bytes:
    (cm, ck) = ct
    if ck != k:
      return hex""
    return cm
"#;
    let leak_sym = run_tests_src(leak_sym_src, opts);
    assert_eq!(leak_sym.len(), 1);
    assert!(!leak_sym[0].passed, "KeyLeakSym must fail key-exposure probe");
    let sym_err = leak_sym[0].error.as_deref().unwrap_or("");
    assert!(
        sym_err.contains("secret key exposure in ciphertext output"),
        "expected ciphertext key exposure error, got: {sym_err}"
    );
}

#[test]
fn rt_1_27_scheme_method_aliases_execute_auto_tests_and_catch_broken_decrypt() {
    let src = r#"
level L2

fn kg() -> Bits(64):
  k <-$ Bits(64)
  return k

fn e(k: Bits(64), m: Bits(64)) -> Bits(64):
  return m xor k

fn d_broken(k: Bits(64), c: Bits(64)) -> Bits(64):
  return 0:64

scheme AliasedBroken is SymEnc:
  keygen = kg
  encrypt = e
  decrypt = d_broken
"#;
    let ast = parse(src).expect("parse AliasedBroken");
    let schemes = analyze_all_schemes(&ast);
    assert_eq!(schemes.len(), 1);
    for m_name in ["keygen", "encrypt", "decrypt"] {
        let m = schemes[0]
            .methods
            .iter()
            .find(|m| m.name == m_name)
            .unwrap_or_else(|| panic!("missing method {m_name}"));
        assert!(
            !m.is_alias,
            "resolved Fn alias `{m_name}` must have is_alias=false"
        );
        assert!(
            m.alias_target.is_some(),
            "resolved Fn alias `{m_name}` must record alias_target"
        );
    }

    let mut opts = EvalOptions::default();
    opts.default_property_trials = Some(16);
    let outcomes = execute_tests(&ast, opts).expect("execute_tests");
    assert_eq!(outcomes.len(), 1, "expected 1 auto outcome: {outcomes:#?}");
    assert!(
        !outcomes[0].passed,
        "AliasedBroken must fail auto-correctness check"
    );
    let err = outcomes[0].error.as_deref().unwrap_or("");
    assert!(
        err.contains("E_SCHEME_ROUNDTRIP_FAILED"),
        "expected E_SCHEME_ROUNDTRIP_FAILED, got: {err}"
    );
}

#[test]
fn rt_4_22_untyped_scheme_produces_inconclusive_test_outcome() {
    let src = r#"
level L1

scheme UntypedShift:
  fn encrypt(pt, k):
    return pt + k
  fn decrypt(ct, k):
    return ct - k
"#;
    let outcomes = run_tests_src(src, EvalOptions::default());
    assert_eq!(outcomes.len(), 1, "expected 1 inconclusive outcome: {outcomes:#?}");
    let o = &outcomes[0];
    assert!(!o.passed);
    assert!(o.inconclusive);
    assert!(o.is_property);
    assert_eq!(o.trials, 0);
    assert!(o.name.contains("UntypedShift"));
    assert!(o.name.contains("auto-correctness (untestable)"));
    let err = o.error.as_deref().unwrap_or("");
    assert!(
        err.contains("W_SCHEME_ROUNDTRIP_UNTESTABLE") && err.contains("UntypedShift"),
        "expected W_SCHEME_ROUNDTRIP_UNTESTABLE mentioning UntypedShift, got: {err}"
    );

    let suppressed_src = r#"
level L1

@no_auto_test
scheme UntypedSuppressed:
  fn encrypt(pt, k):
    return pt + k
  fn decrypt(ct, k):
    return ct - k
"#;
    let suppressed = run_tests_src(suppressed_src, EvalOptions::default());
    assert!(
        suppressed.is_empty(),
        "@no_auto_test scheme must not emit inconclusive outcome: {suppressed:#?}"
    );
}

#[test]
fn ext_gw5_152_and_rt_5_12_and_ext_gw5_89_notions_and_preimage_meta() {
    for notion in [
        "INT_CTXT",
        "INT-CTXT",
        "std.notions.INT_CTXT",
        "IND_EAV",
        "IND-EAV",
        "OT_IND",
        "OT-IND",
    ] {
        assert!(
            is_known_std_notion(notion),
            "expected is_known_std_notion({notion:?}) == true"
        );
    }

    assert_eq!(
        lookup_assumption_meta("PreimageResistance").map(|m| m.id),
        Some("preimage")
    );
    assert_eq!(
        lookup_assumption_meta("SecondPreimageResistance").map(|m| m.id),
        Some("preimage")
    );
    assert_eq!(
        lookup_assumption_meta("CRHF").map(|m| m.id),
        Some("crhf")
    );
    assert_eq!(
        lookup_assumption_meta("CollisionResistance").map(|m| m.id),
        Some("crhf")
    );
}

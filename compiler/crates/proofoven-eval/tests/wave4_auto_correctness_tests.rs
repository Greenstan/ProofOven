#![forbid(unsafe_code)]

//! Wave 4 Stage B — Auto-Generated Scheme Correctness Properties Tests
//! (Spec 13 Step 3, §6.1–6.3; Spec 14 G04/G05/G10/EVL-07/TOOL-01).

use proofoven_eval::runner::{execute_scheme_auto_properties, execute_tests};
use proofoven_eval::{EvalOptions, TestOutcome};
use proofoven_syntax::parse;

fn run_tests_src(src: &str, opts: EvalOptions) -> Vec<TestOutcome> {
    let ast = parse(src).expect("source must parse");
    execute_tests(&ast, opts).expect("execute_tests must succeed")
}

fn run_auto_src(src: &str, opts: EvalOptions) -> (Vec<TestOutcome>, Vec<String>) {
    let ast = parse(src).expect("source must parse");
    execute_scheme_auto_properties(&ast, opts).expect("execute_scheme_auto_properties must succeed")
}

#[test]
fn all_eight_scheme_kinds_pass_auto_correctness() {
    let src = r#"
level L1

scheme MyShift is SymEnc:
  fn encrypt(pt: Z_26[*], k: Z_26) -> Z_26[*]:
    return [ c + k | c in pt ]
  fn decrypt(ct: Z_26[*], k: Z_26) -> Z_26[*]:
    return [ c - k | c in ct ]

scheme ToyBlock is BlockCipher:
  fn encrypt(pt: Byte[16], k: Byte[16]) -> Byte[16]:
    return [ pt[i] xor k[i] | i in 0..16 ]
  fn decrypt(ct: Byte[16], k: Byte[16]) -> Byte[16]:
    return [ ct[i] xor k[i] | i in 0..16 ]

scheme ToyPKE is PKE:
  fn keygen() -> (Int, Int):
    sk <-$ uniform(1..1024)
    pk = sk * 2
    return (pk, sk)
  fn encrypt(pk: Int, m: Int) -> (Int, Int):
    r <-$ uniform(0..1024)
    return (r, m xor (pk + r))
  fn decrypt(sk: Int, c1: Int, c2: Int) -> Int:
    return c2 xor ((sk * 2) + c1)

scheme ToyPKETuple is PKE:
  fn keygen() -> (Int, Int):
    sk <-$ uniform(1..1024)
    return (sk + 7, sk)
  fn encrypt(pk: Int, m: Int) -> (Int, Int):
    r <-$ uniform(0..1024)
    return (r, m xor (pk + r))
  fn decrypt(sk: Int, ct: (Int, Int)) -> Int:
    (c1, c2) = ct
    return c2 xor ((sk + 7) + c1)

scheme ToyKEM is KEM:
  fn keygen() -> (Int, Int):
    sk <-$ uniform(1..1024)
    return (sk + 11, sk)
  fn encapsulate(pk: Int) -> (Int, Int):
    r <-$ uniform(0..1024)
    return (r, pk xor r)
  fn decapsulate(sk: Int, ct: Int) -> Int:
    return (sk + 11) xor ct

scheme ToySig is Sig:
  fn keygen() -> (Bytes, Bytes):
    sk <-$ uniform(Bits(128))
    return (sk, sk)
  fn sign(sk: Bytes, m: Bytes) -> Bytes:
    return SHA256(sk || m)
  fn verify(pk: Bytes, m: Bytes, sig: Bytes) -> Bool:
    return sig == SHA256(pk || m)

scheme ToyMAC is MAC:
  fn keygen() -> Bytes:
    k <-$ uniform(Bits(128))
    return k
  fn tag(k: Bytes, m: Bytes) -> Bytes:
    return SHA256(k || m)
  fn verify(k: Bytes, m: Bytes, t: Bytes) -> Bool:
    return t == SHA256(k || m)

scheme ToyHash is Hash:
  fn hash(m: Bytes) -> Bits(256):
    return SHA256(m)

scheme ToyCodec is Codec:
  fn encode(x: Int) -> Bytes:
    return to_bytes_be(x, 8)
  fn decode(raw: Bytes) -> Int:
    return from_bytes_be(raw)
"#;

    let mut opts = EvalOptions::default();
    opts.default_property_trials = Some(32);
    let outcomes = run_tests_src(src, opts);

    let expected_names = [
        "MyShift: SymEnc correctness (auto)",
        "ToyBlock: BlockCipher correctness (auto)",
        "ToyPKE: PKE correctness (auto)",
        "ToyPKETuple: PKE correctness (auto)",
        "ToyKEM: KEM correctness (auto)",
        "ToySig: Sig correctness (auto)",
        "ToyMAC: MAC correctness (auto)",
        "ToyHash: Hash correctness (auto)",
        "ToyCodec: Codec correctness (auto)",
    ];
    assert_eq!(
        outcomes.len(),
        expected_names.len(),
        "expected {} auto outcomes, got: {outcomes:#?}",
        expected_names.len()
    );
    for expected in expected_names {
        let o = outcomes
            .iter()
            .find(|o| o.name == expected)
            .unwrap_or_else(|| panic!("missing outcome `{expected}` in {outcomes:#?}"));
        assert!(o.passed, "`{expected}` failed: {:?}", o.error);
        assert!(o.is_property, "`{expected}` must be marked is_property");
        assert_eq!(o.trials, 32, "`{expected}` trial count mismatch");
    }
}

#[test]
fn mutant_off_by_one_decrypt_caught_with_seed_and_counterexample() {
    let src = r#"
level L1

scheme BadShift is SymEnc:
  fn encrypt(pt: Z_26[*], k: Z_26) -> Z_26[*]:
    return [ c + k | c in pt ]
  fn decrypt(ct: Z_26[*], k: Z_26) -> Z_26[*]:
    return [ c - k + 1 | c in ct ]
"#;
    let outcomes = run_tests_src(src, EvalOptions::default());
    assert_eq!(outcomes.len(), 1);
    let o = &outcomes[0];
    assert_eq!(o.name, "BadShift: SymEnc correctness (auto)");
    assert!(!o.passed, "off-by-one decrypt must fail");
    let err = o.error.as_deref().expect("error string");
    assert!(
        err.contains("E_SCHEME_ROUNDTRIP_FAILED"),
        "expected E_SCHEME_ROUNDTRIP_FAILED in: {err}"
    );
    assert!(err.contains("--seed 0x"), "expected --seed 0x in: {err}");
    assert!(err.contains("pt = "), "expected bound pt in: {err}");
    assert!(err.contains("k = "), "expected bound k in: {err}");
    assert!(err.contains("ct = "), "expected bound ct in: {err}");
    assert!(err.contains("out = "), "expected bound out in: {err}");
    let ce = o
        .shrunk_counterexample
        .as_deref()
        .expect("counterexample string");
    assert!(ce.contains("--seed 0x") && ce.contains("ct = ") && ce.contains("out = "));
}

#[test]
fn mutant_type_cheating_decrypt_caught_by_strict_equality() {
    // J.7-7 / G05: decrypt returns Bytes instead of Int; loose `==` might confuse representations
    // or Byte vs Int, while `values_strict_equal` strictly rejects cross-type equality.
    let src = r#"
level L1

scheme TypeCheat:
  fn encrypt(m: Int, k: Int):
    return m xor k
  fn decrypt(ct, k):
    return to_bytes_be(ct xor k, 4)
"#;
    let outcomes = run_tests_src(src, EvalOptions::default());
    assert_eq!(outcomes.len(), 1);
    let o = &outcomes[0];
    assert!(!o.passed, "type-cheating decrypt returning Bytes for Int must fail strict equality");
    let err = o.error.as_deref().expect("error string");
    assert!(
        err.contains("E_SCHEME_ROUNDTRIP_FAILED"),
        "expected E_SCHEME_ROUNDTRIP_FAILED: {err}"
    );
    assert!(
        err.contains("(Int)") && err.contains("(Bytes)"),
        "expected Int vs Bytes type info in error: {err}"
    );
}

#[test]
fn mutant_randomized_encrypt_broken_decrypt_binds_exact_failing_ct() {
    let src = r#"
level L1

scheme RandBroken is SymEnc:
  fn keygen() -> Int:
    k <-$ uniform(1..1024)
    return k
  fn encrypt(k: Int, m: Int) -> (Int, Int):
    r <-$ uniform(1..1024)
    return (r, m xor k xor r)
  fn decrypt(k: Int, ct: (Int, Int)) -> Int:
    (r, body) = ct
    // Bug: forgets to XOR with r!
    return body xor k
"#;
    let outcomes = run_tests_src(src, EvalOptions::default());
    assert_eq!(outcomes.len(), 1);
    let o = &outcomes[0];
    assert!(!o.passed, "randomized encrypt with broken decrypt must fail");
    let err = o.error.as_deref().expect("error string");
    assert!(err.contains("E_SCHEME_ROUNDTRIP_FAILED"), "err: {err}");
    assert!(err.contains("--seed 0x"), "err: {err}");
    assert!(
        err.contains("ct = ("),
        "G04 counterexample must include bound tuple ciphertext `ct = (...)`: {err}"
    );
    assert!(err.contains("out = "), "err: {err}");

    // Extract `(r, body)` from `ct = (r, body)` and `k = ...`, `out = ...` and verify
    // `body ^ k == out`, proving `ct` is the EXACT ciphertext that produced `out`!
    let extract_int = |prefix: &str| -> i128 {
        let rest = err.split(prefix).nth(1).expect("prefix present");
        let tok: String = rest
            .chars()
            .take_while(|c| c.is_ascii_digit() || *c == '-')
            .collect();
        tok.parse::<i128>().expect("valid int")
    };
    let k_val = extract_int("k = ");
    let out_val = extract_int("out = ");
    let ct_rest = err.split("ct = (").nth(1).expect("ct tuple");
    let ct_inner = ct_rest.split(')').next().expect("closing paren");
    let ct_parts: Vec<i128> = ct_inner
        .split(',')
        .map(|s| s.trim().parse::<i128>().expect("tuple int"))
        .collect();
    assert_eq!(ct_parts.len(), 2);
    assert_eq!(
        ct_parts[1] ^ k_val,
        out_val,
        "bound `ct` must be the exact failing ciphertext whose decryption produced `out`"
    );
}

#[test]
fn mutant_broken_sig_and_mac_verify_caught() {
    let src = r#"
level L1

scheme BrokenSig is Sig:
  fn keygen() -> (Bytes, Bytes):
    sk <-$ uniform(Bits(128))
    return (sk, sk)
  fn sign(sk: Bytes, m: Bytes) -> Bytes:
    return SHA256(sk || m)
  fn verify(pk: Bytes, m: Bytes, sig: Bytes) -> Bool:
    return false

scheme BrokenMAC is MAC:
  fn tag(k: Bytes, m: Bytes) -> Bytes:
    return SHA256(k || m)
  fn verify(k: Bytes, m: Bytes, t: Bytes) -> Bool:
    return false
"#;
    let outcomes = run_tests_src(src, EvalOptions::default());
    assert_eq!(outcomes.len(), 2);
    for o in &outcomes {
        assert!(!o.passed, "`{}` must fail", o.name);
        let err = o.error.as_deref().expect("error");
        assert!(
            err.contains("E_SCHEME_ROUNDTRIP_FAILED") && err.contains("false (Bool)"),
            "unexpected error for `{}`: {err}",
            o.name
        );
    }
}

#[test]
fn mutant_nondeterministic_hash_caught() {
    let src = r#"
level L1

scheme BadHash:
  fn hash(m: Bytes) -> Bytes:
    r <-$ uniform(Bits(256))
    return r
"#;
    let outcomes = run_tests_src(src, EvalOptions::default());
    assert_eq!(outcomes.len(), 1);
    let o = &outcomes[0];
    assert_eq!(o.name, "BadHash: Hash correctness (auto)");
    assert!(!o.passed, "non-deterministic hash must fail");
    let err = o.error.as_deref().expect("error");
    assert!(
        err.contains("E_SCHEME_ROUNDTRIP_FAILED") && err.contains("non-deterministic"),
        "expected non-deterministic E_SCHEME_ROUNDTRIP_FAILED, got: {err}"
    );
    assert!(err.contains("h1 = ") && err.contains("h2 = "), "err: {err}");
}

#[test]
fn no_auto_test_suppresses_and_auto_test_trials_overrides() {
    let src = r#"
level L1

@no_auto_test
scheme SuppressedBroken is SymEnc:
  fn encrypt(pt: Int, k: Int) -> Int:
    return pt + k
  fn decrypt(ct: Int, k: Int) -> Int:
    return ct - k + 99

@auto_test(trials = 32)
scheme CustomTrials is SymEnc:
  fn encrypt(pt: Int, k: Int) -> Int:
    return pt xor k
  fn decrypt(ct: Int, k: Int) -> Int:
    return ct xor k
"#;
    let outcomes = run_tests_src(src, EvalOptions::default());
    assert_eq!(
        outcomes.len(),
        1,
        "@no_auto_test must suppress SuppressedBroken: {outcomes:#?}"
    );
    assert_eq!(outcomes[0].name, "CustomTrials: SymEnc correctness (auto)");
    assert!(outcomes[0].passed);
    assert_eq!(outcomes[0].trials, 32);
}

#[test]
fn probabilistic_correctness_delta_tolerates_ten_percent_and_rejects_fifty_percent() {
    // 10% failure rate <= 0.25 + 3*sqrt(0.25*0.75/200) (~0.342) -> PASSES
    let pass_src = r#"
level L1

@auto_test(trials = 200)
@correctness(delta = 1 / 4)
scheme NoisyPass is SymEnc:
  fn encrypt(m: Int, k: Int) -> Int:
    r <-$ uniform(0..10)
    if r == 0:
      return (m xor k) + 1
    return m xor k
  fn decrypt(ct: Int, k: Int) -> Int:
    return ct xor k
"#;
    let pass_outcomes = run_tests_src(pass_src, EvalOptions::default());
    assert_eq!(pass_outcomes.len(), 1);
    assert!(
        pass_outcomes[0].passed,
        "~10% failure rate must pass @correctness(delta = 1 / 4): {:?}",
        pass_outcomes[0].error
    );
    assert_eq!(pass_outcomes[0].trials, 200);

    // 50% failure rate > 0.25 + 3*sigma (~0.342) -> FAILS
    let fail_src = r#"
level L1

@auto_test(trials = 200)
@correctness(delta = 1 / 4)
scheme NoisyFail is SymEnc:
  fn encrypt(m: Int, k: Int) -> Int:
    r <-$ uniform(0..2)
    if r == 0:
      return (m xor k) + 1
    return m xor k
  fn decrypt(ct: Int, k: Int) -> Int:
    return ct xor k
"#;
    let fail_outcomes = run_tests_src(fail_src, EvalOptions::default());
    assert_eq!(fail_outcomes.len(), 1);
    assert!(
        !fail_outcomes[0].passed,
        "~50% failure rate must fail @correctness(delta = 1 / 4)"
    );
    let err = fail_outcomes[0].error.as_deref().expect("error");
    assert!(
        err.contains("E_SCHEME_ROUNDTRIP_FAILED") && err.contains("@correctness"),
        "unexpected delta failure message: {err}"
    );

    // Tiny delta (< 1e-6) with 0 failures emits explicit note in prints
    let tiny_delta_src = r#"
level L1

@auto_test(trials = 32)
@correctness(delta = 1 / 100000000)
scheme TinyDeltaClean is SymEnc:
  fn encrypt(m: Int, k: Int) -> Int:
    return m xor k
  fn decrypt(ct: Int, k: Int) -> Int:
    return ct xor k
"#;
    let tiny_outcomes = run_tests_src(tiny_delta_src, EvalOptions::default());
    assert_eq!(tiny_outcomes.len(), 1);
    assert!(tiny_outcomes[0].passed);
    assert!(
        tiny_outcomes[0]
            .prints
            .iter()
            .any(|p| p.contains("not empirically measured at tiny scale")),
        "expected tiny-scale note in prints: {:?}",
        tiny_outcomes[0].prints
    );
}

#[test]
fn untyped_and_abstract_schemes_skip_as_untestable_without_crashing() {
    let src = r#"
level L1

scheme UntypedShift:
  fn encrypt(pt, k):
    return pt + k
  fn decrypt(ct, k):
    return ct - k
"#;
    let (outcomes, notes) = run_auto_src(src, EvalOptions::default());
    assert!(
        outcomes.is_empty(),
        "untyped scheme must be skipped cleanly, got: {outcomes:#?}"
    );
    assert!(
        notes
            .iter()
            .any(|n| n.contains("W_SCHEME_ROUNDTRIP_UNTESTABLE") && n.contains("UntypedShift")),
        "expected W_SCHEME_ROUNDTRIP_UNTESTABLE note for UntypedShift, got: {notes:#?}"
    );

    // Also verify execute_tests reports untyped scheme as inconclusive (Kimi:RT-4-22)
    let test_outcomes = run_tests_src(src, EvalOptions::default());
    assert_eq!(test_outcomes.len(), 1, "expected 1 inconclusive outcome: {test_outcomes:#?}");
    assert!(!test_outcomes[0].passed);
    assert!(test_outcomes[0].inconclusive);
    assert!(
        test_outcomes[0]
            .error
            .as_deref()
            .is_some_and(|e| e.contains("W_SCHEME_ROUNDTRIP_UNTESTABLE") && e.contains("UntypedShift")),
        "unexpected error: {test_outcomes:#?}"
    );

    // Abstract L3 proof-only scheme (G.Elem) skips cleanly without failing
    let abstract_src = r#"
level L3

module ElGamalAbstract:
  algebra G : PrimeOrderGroup(secparam = 128)
  scheme MyElGamal is PKE:
    keygen() -> (G.Elem, G.Scalar):
      sk <-$ G.Scalar
      return (G.g ^ sk, sk)
    encrypt(pk: G.Elem, m: G.Elem) -> (G.Elem, G.Elem):
      r <-$ G.Scalar
      return (G.g ^ r, m * pk ^ r)
    decrypt(sk: G.Scalar, c: (G.Elem, G.Elem)) -> G.Elem:
      (c1, c2) = c
      return c2 * (c1 ^ sk)^-1
"#;
    let (abs_outcomes, abs_notes) = run_auto_src(abstract_src, EvalOptions::default());
    assert!(
        abs_outcomes.is_empty(),
        "abstract G.Elem PKE scheme must skip cleanly, got: {abs_outcomes:#?}"
    );
    assert!(
        abs_notes
            .iter()
            .any(|n| n.contains("W_SCHEME_ROUNDTRIP_UNTESTABLE")),
        "expected W_SCHEME_ROUNDTRIP_UNTESTABLE for abstract scheme, got: {abs_notes:#?}"
    );
}

#[test]
fn correctness_delta_ge_one_or_negative_fails_explicitly() {
    for (label, delta_expr) in [
        ("delta == 1", "1"),
        ("delta == 100", "100"),
        ("delta == 3 / 2", "3 / 2"),
        ("delta < 0", "-1 / 10"),
        ("delta float negative", "-0.1"),
    ] {
        let src = format!(
            r#"
level L2
@correctness(delta = {delta_expr})
scheme BrokenDecrypt is BlockCipher:
  fn keygen() -> Bits(128):
    k <-$ Bits(128)
    return k
  fn encrypt(k: Bits(128), m: Bits(128)) -> Bits(128):
    return m xor k
  fn decrypt(k: Bits(128), c: Bits(128)) -> Bits(128):
    return 0:128
"#
        );
        let outcomes = run_tests_src(&src, EvalOptions::default());
        assert_eq!(outcomes.len(), 1, "case `{label}` expected 1 outcome");
        assert!(
            !outcomes[0].passed,
            "case `{label}` must FAIL instead of clamping delta to 1.0"
        );
        let err = outcomes[0].error.as_deref().expect("error message");
        assert!(
            err.contains("E_ATTR_INVALID_ARG") && err.contains("@correctness"),
            "case `{label}` expected E_ATTR_INVALID_ARG mentioning @correctness, got: {err}"
        );
    }
}

#[test]
fn negative_probes_catch_broken_schemes_across_all_seven_kinds() {
    let cases: &[(&str, &str)] = &[
        (
            "AEAD ignoring AAD",
            r#"
level L2
import std.crypto.AES_GCM
scheme SilentAeadNoAad is AEAD:
  fn keygen() -> Bits(128):
    k <-$ Bits(128)
    return k
  fn encrypt(k: Bits(128), nonce: Bits(96), aad: Bytes, m: Bytes) -> (Bytes, Bytes):
    _unused = len(aad)
    return AES_GCM.encrypt(k, nonce, hex"00", m)
  fn decrypt(k: Bits(128), nonce: Bits(96), aad: Bytes, ct: Bytes, tag: Bytes) -> Bytes:
    _unused = len(aad)
    return AES_GCM.decrypt(k, nonce, hex"00", ct, tag)
"#,
        ),
        (
            "MAC always-true verify",
            r#"
level L2
scheme AlwaysTrueMac is MAC:
  fn keygen() -> Bits(128):
    k <-$ Bits(128)
    return k
  fn tag(k: Bits(128), m: Bytes) -> Bits(128):
    return 0:128
  fn verify(k: Bits(128), m: Bytes, t: Bits(128)) -> Bool:
    return true
"#,
        ),
        (
            "MAC ignoring key",
            r#"
level L2
scheme KeylessMac is MAC:
  fn keygen() -> Bytes:
    k <-$ uniform(Bits(128))
    return k
  fn tag(k: Bytes, m: Bytes) -> Bytes:
    return SHA256(m)
  fn verify(k: Bytes, m: Bytes, t: Bytes) -> Bool:
    return t == SHA256(m)
"#,
        ),
        (
            "Sig always-true verify",
            r#"
level L2
scheme AlwaysTrueSig is Sig:
  fn keygen() -> (Bytes, Bytes):
    sk <-$ uniform(Bits(128))
    return (sk, sk)
  fn sign(sk: Bytes, m: Bytes) -> Bytes:
    return SHA256(sk || m)
  fn verify(pk: Bytes, m: Bytes, sig: Bytes) -> Bool:
    return true
"#,
        ),
        (
            "SymEnc plaintext identity (key-independent)",
            r#"
level L2
scheme IdCipher is SymEnc:
  fn keygen() -> Int:
    k <-$ uniform(1..1024)
    return k
  fn encrypt(k: Int, m: Int) -> Int:
    return m
  fn decrypt(k: Int, c: Int) -> Int:
    return c
"#,
        ),
        (
            "PKE plaintext leak (key-independent)",
            r#"
level L2
scheme LeakPKE is PKE:
  fn keygen() -> (Int, Int):
    sk <-$ uniform(1..1024)
    return (sk * 2, sk)
  fn encrypt(pk: Int, m: Int) -> (Int, Int):
    r <-$ uniform(0..1024)
    return (r, m)
  fn decrypt(sk: Int, c1: Int, c2: Int) -> Int:
    return c2
"#,
        ),
        (
            "KEM constant shared secret",
            r#"
level L2
scheme ConstKEM is KEM:
  fn keygen() -> (Int, Int):
    sk <-$ uniform(1..1024)
    return (sk + 7, sk)
  fn encapsulate(pk: Int) -> (Int, Int):
    return (0, 42)
  fn decapsulate(sk: Int, ct: Int) -> Int:
    return 42
"#,
        ),
        (
            "Hash constant output",
            r#"
level L2
scheme ConstHash is Hash:
  fn hash(m: Bytes) -> Bits(256):
    return 0:256
"#,
        ),
    ];

    for (label, src) in cases {
        let mut opts = EvalOptions::default();
        opts.default_property_trials = Some(16);
        let outcomes = run_tests_src(src, opts);
        assert_eq!(outcomes.len(), 1, "case `{label}` expected 1 outcome");
        assert!(
            !outcomes[0].passed,
            "case `{label}` MUST fail negative probes, but passed!"
        );
        let err = outcomes[0].error.as_deref().expect("error message");
        assert!(
            err.contains("E_SCHEME_ROUNDTRIP_FAILED"),
            "case `{label}` expected E_SCHEME_ROUNDTRIP_FAILED, got: {err}"
        );
    }
}

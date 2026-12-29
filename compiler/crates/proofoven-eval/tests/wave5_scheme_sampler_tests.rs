#![forbid(unsafe_code)]

//! Wave 5 / Phase 11 Step 4 — Byte[n] sampler & AES-wrapper auto-correctness tests.

use proofoven_eval::runner::{execute_scheme_auto_properties, execute_tests};
use proofoven_eval::{roast_file, EvalOptions, Value};
use proofoven_syntax::parse;

fn run_tests_src(src: &str, opts: EvalOptions) -> Vec<proofoven_eval::TestOutcome> {
    let ast = parse(src).expect("source must parse");
    execute_tests(&ast, opts).expect("execute_tests must succeed")
}

#[test]
fn aes_wrapper_symenc_roundtrip_passes_with_bytes_sampler() {
    let src = r#"
level L1

scheme AESWrapper is SymEnc:
  keygen() -> Byte[16]:
    k <-$ uniform(Byte[16])
    return k
  encrypt(k: Byte[16], m: Byte[16]) -> Byte[16]:
    return AES128.encrypt(pt = m, key = k)
  decrypt(k: Byte[16], c: Byte[16]) -> Byte[16]:
    return AES128.decrypt(ct = c, key = k)
"#;
    let mut opts = EvalOptions::default();
    opts.default_property_trials = Some(32);
    let outcomes = run_tests_src(src, opts);
    assert_eq!(outcomes.len(), 1, "expected one auto property: {outcomes:#?}");
    let o = &outcomes[0];
    assert_eq!(o.name, "AESWrapper: SymEnc correctness (auto)");
    assert!(
        o.passed,
        "AES128 SymEnc wrapper must pass strict round-trip: {:?}",
        o.error
    );
    assert_eq!(o.trials, 32);

    let ast = parse(src).expect("parse");
    let (auto, notes) = execute_scheme_auto_properties(&ast, EvalOptions::default())
        .expect("auto properties must execute");
    assert_eq!(auto.len(), 1);
    assert!(auto[0].passed, "AES wrapper failed: {:?}", auto[0].error);
    assert!(notes.is_empty(), "unexpected untestable notes: {notes:?}");
}

#[test]
fn byte_array_samples_support_indexing_iteration_and_concat() {
    let src = r#"
level L1

test "byte samples are Bytes-compatible":
  bs <-$ uniform(Byte[16])
  assert(|bs| == 16)
  total = 0
  for b in bs:
    total = total + b
  assert(bs[0] == bs[0])
  joined = bs || bs[0..4]
  assert(|joined| == 20)
  assert(bs == bs[0..16])
"#;
    let ast = parse(src).expect("source must parse");
    let report = roast_file(&ast, EvalOptions::default()).expect("execution must succeed");
    assert_eq!(report.last_value, Value::Unit);
    for o in &report.test_outcomes {
        assert!(o.passed, "test `{}` failed: {:?}", o.name, o.error);
    }
}

#[test]
fn byte_array_typed_function_returns_normalize_to_bytes() {
    let src = r#"
level L1

fn build() -> Byte[4]:
  return [Byte(1), Byte(2), Byte(3), Byte(4)]

fn is_bytes_like() -> Bool:
  x = build()
  assert(len(x) == 4)
  assert(x[0] == Byte(1))
  assert(x || hex"05" == hex"0102030405")
  true

is_bytes_like()
"#;
    let ast = parse(src).expect("source must parse");
    let report = roast_file(&ast, EvalOptions::default()).expect("execution must succeed");
    assert_eq!(report.last_value, Value::Bool(true));
}

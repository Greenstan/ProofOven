#![cfg(test)]

use super::execute_tests;
use super::scheme_auto::correctness_delta_rejected;
use crate::value::EvalOptions;

#[test]
fn rt_w14_05_exact_binomial_and_all_fail_guard() {
    // 4/4 failures with delta = 1/2 MUST fail (no trials < 8 loophole).
    let (rej, p) = correctness_delta_rejected(4, 4, 0.5);
    assert!(rej, "4/4 failures at delta=0.5 must be rejected (p={p})");
    assert!((p - 0.0625).abs() < 1e-12, "expected exact p=0.0625, got {p}");

    // 1/1 failure for any delta < 1 MUST fail.
    assert!(correctness_delta_rejected(1, 1, 0.99).0);

    // delta = 0: 0 failures pass, any failure fails.
    assert!(!correctness_delta_rejected(0, 100, 0.0).0);
    assert!(correctness_delta_rejected(1, 100, 0.0).0);

    // Legitimate observed rates consistent with delta remain green.
    let (rej_50, p_50) = correctness_delta_rejected(50, 100, 0.5);
    assert!(!rej_50, "50/100 at delta=0.5 must pass (p={p_50})");
    let (rej_10, p_10) = correctness_delta_rejected(10, 100, 0.1);
    assert!(!rej_10, "10/100 at delta=0.1 must pass (p={p_10})");
    let (rej_tiny, p_tiny) = correctness_delta_rejected(1, 100, 1e-3);
    assert!(!rej_tiny, "1/100 at delta=1e-3 must pass (p={p_tiny})");

    // Statistically significant excess fails (exact p < 0.05).
    let (rej_60, p_60) = correctness_delta_rejected(60, 100, 0.5);
    assert!(rej_60 && p_60 < 0.05, "60/100 at delta=0.5 must fail (p={p_60})");
    let (rej_2, p_2) = correctness_delta_rejected(2, 100, 1e-3);
    assert!(rej_2 && p_2 < 0.05, "2/100 at delta=1e-3 must fail (p={p_2})");

    // End-to-end auto-property test matching RT-W14-05 repro.
    let src = r#"level L1
@correctness(delta = 1 / 2)
@auto_test(trials = 4)
scheme AlwaysFail is SymEnc:
  fn keygen() -> Bits(64):
    return <-$ Bits(64)
  fn encrypt(pt: Bits(64), key: Bits(64)) -> Bits(64):
    r <-$ Bits(64)
    return pt xor r
  fn decrypt(ct: Bits(64), key: Bits(64)) -> Bits(64):
    return 0:64
"#;
    let ast = proofoven_syntax::parse(src).expect("parse AlwaysFail");
    let outcomes = execute_tests(&ast, EvalOptions::default()).expect("execute_tests");
    assert_eq!(outcomes.len(), 1);
    assert!(
        !outcomes[0].passed,
        "AlwaysFail (4/4 failures) with @correctness(delta=1/2) must fail: {:?}",
        outcomes[0]
    );
    assert!(
        outcomes[0]
            .error
            .as_deref()
            .is_some_and(|e| e.contains("E_SCHEME_ROUNDTRIP_FAILED"))
    );
}

use proofoven_ir::{
    lookup_primitive, lower_and_check, DiagnosticEnvelope, OvenVerdict, PrimitiveStatus, Severity,
};

fn check_src(src: &str) -> Vec<DiagnosticEnvelope> {
    let ast = proofoven_syntax::parse(src)
        .unwrap_or_else(|e| panic!("failed to parse:\n{src}\nerr: {e:?}"));
    lower_and_check(ast).diagnostics
}

fn linear_errors(diags: &[DiagnosticEnvelope]) -> Vec<&DiagnosticEnvelope> {
    diags
        .iter()
        .filter(|d| d.code == "E_TYPE_LINEAR_USE_AFTER_MOVE")
        .collect()
}

// ---------------------------------------------------------------------------
// Test 1: Cloning a Qubit in a tuple `(q, q)` or call `f(q, q)` emits
//         E_TYPE_LINEAR_USE_AFTER_MOVE (OvenVerdict::Raw, Severity::Error).
// ---------------------------------------------------------------------------

#[test]
fn test_qubit_tuple_and_call_cloning_rejected() {
    let tuple_clone = r#"
fn bad_clone_tuple():
  q = qalloc(1)
  pair = (q, q)
  return pair
"#;
    let diags = check_src(tuple_clone);
    let errs = linear_errors(&diags);
    assert!(
        !errs.is_empty(),
        "cloning qubit via `(q, q)` must emit E_TYPE_LINEAR_USE_AFTER_MOVE, got: {diags:?}"
    );
    assert_eq!(errs[0].severity, Severity::Error);
    assert_eq!(errs[0].verdict_impact, OvenVerdict::Raw);
    assert!(
        errs[0]
            .repair_recipe
            .iter()
            .any(|r| r.contains("No-Cloning")),
        "expected no-cloning repair hint, got: {:?}",
        errs[0].repair_recipe
    );

    let call_clone = r#"
fn bad_clone_call(q: Qubit):
  res = CNOT(q, q)
  return res
"#;
    let diags_call = check_src(call_clone);
    let errs_call = linear_errors(&diags_call);
    assert!(
        !errs_call.is_empty(),
        "passing linear qubit twice to `CNOT(q, q)` must emit E_TYPE_LINEAR_USE_AFTER_MOVE, got: {diags_call:?}"
    );
    assert_eq!(errs_call[0].verdict_impact, OvenVerdict::Raw);
}

// ---------------------------------------------------------------------------
// Test 2: Double measurement / use-after-move on Qubit and QReg emits
//         E_TYPE_LINEAR_USE_AFTER_MOVE.
// ---------------------------------------------------------------------------

#[test]
fn test_double_measure_and_copy_rejected() {
    let double_measure = r#"
fn bad_double_measure():
  q = qalloc(1)
  m1 = measure(q)
  m2 = measure(q)
  return (m1, m2)
"#;
    let diags = check_src(double_measure);
    let errs = linear_errors(&diags);
    assert_eq!(
        errs.len(),
        1,
        "second `measure(q)` must emit exactly one E_TYPE_LINEAR_USE_AFTER_MOVE, got: {diags:?}"
    );
    assert_eq!(errs[0].severity, Severity::Error);
    assert_eq!(errs[0].verdict_impact, OvenVerdict::Raw);

    let qreg_copy = r#"
fn bad_qreg_copy():
  reg = QReg.alloc(4)
  reg2 = copy(reg)
  m = q_measure(reg)
  return (reg2, m)
"#;
    let diags_copy = check_src(qreg_copy);
    assert!(
        !linear_errors(&diags_copy).is_empty(),
        "calling `copy(reg)` on QReg must emit E_TYPE_LINEAR_USE_AFTER_MOVE, got: {diags_copy:?}"
    );
}

// ---------------------------------------------------------------------------
// Test 3: Protocol double-send of a Qubit from the same party emits
//         E_TYPE_LINEAR_USE_AFTER_MOVE.
// ---------------------------------------------------------------------------

#[test]
fn test_protocol_qubit_double_send_rejected() {
    let double_send = r#"
protocol BadQuantumBroadcast:
  round 1:
    A:
      q = qalloc(1)
    A -> B: q
    A -> C: q
"#;
    let diags = check_src(double_send);
    let errs = linear_errors(&diags);
    assert!(
        !errs.is_empty(),
        "sending the same qubit `q` to both B and C must emit E_TYPE_LINEAR_USE_AFTER_MOVE, got: {diags:?}"
    );
    assert_eq!(errs[0].verdict_impact, OvenVerdict::Raw);
}

// ---------------------------------------------------------------------------
// Test 4: Valid single-use BB84 / QReg measurement & transfer passes with 0 errors.
// ---------------------------------------------------------------------------

#[test]
fn test_valid_single_use_bb84_and_qreg_passes() {
    let bb84 = r#"
protocol BB84SingleUse:
  round 1:
    A:
      q = qalloc(1)
      H(q)
    A -> B: q
  round 2:
    B:
      m = measure(q)
      output m
"#;
    let diags = check_src(bb84);
    assert!(
        linear_errors(&diags).is_empty(),
        "valid single-use BB84 transfer and measurement must have 0 linear errors, got: {diags:?}"
    );
    assert!(
        diags.iter().all(|d| d.severity != Severity::Error),
        "valid BB84 should have 0 errors, got: {diags:?}"
    );

    let single_use_fn = r#"
fn bell_measure():
  (q1, q2) = bell_pair()
  H(q1)
  m1 = measure(q1)
  m2 = measure(q2)
  return (m1, m2)
"#;
    let diags_fn = check_src(single_use_fn);
    assert!(
        linear_errors(&diags_fn).is_empty(),
        "measuring distinct Bell-pair qubits q1 and q2 once each must pass, got: {diags_fn:?}"
    );

    let qreg_fn = r#"
fn qreg_single_use():
  reg = QReg.alloc(8)
  m = q_measure(reg)
  return (m, m)
"#;
    let diags_qreg = check_src(qreg_fn);
    assert!(
        linear_errors(&diags_qreg).is_empty(),
        "classical measurement outcome `m` may be freely reused after consuming `reg`, got: {diags_qreg:?}"
    );
}

// ---------------------------------------------------------------------------
// Test 5: Classical variables (Int, Bytes, Bits) remain freely reusable
//         (zero false positives!).
// ---------------------------------------------------------------------------

#[test]
fn test_classical_variables_freely_reusable() {
    let classical_src = r#"
fn classical_reuse(x: Int, b: Bits(128), data: Bytes):
  p1 = (x, x)
  p2 = (b, b)
  p3 = (data, data)
  h1 = SHA256(data)
  h2 = SHA256(data)
  return (p1, p2, p3, h1, h2)
"#;
    let diags = check_src(classical_src);
    assert!(
        linear_errors(&diags).is_empty(),
        "classical Int/Bits/Bytes variables must never trigger E_TYPE_LINEAR_USE_AFTER_MOVE, got: {diags:?}"
    );
    assert!(
        diags.is_empty(),
        "clean classical function should have zero diagnostics, got: {diags:?}"
    );
}

// ---------------------------------------------------------------------------
// Test 6: BLS12_381 and SigmaBullets metadata are concrete (no longer mock).
// ---------------------------------------------------------------------------

#[test]
fn test_bls12_381_and_sigmabullets_concrete_metadata() {
    let bls = lookup_primitive("BLS12_381").expect("BLS12_381 must be registered");
    assert_eq!(bls.status, PrimitiveStatus::Recommended);
    assert!(
        !bls.category.contains("Idealized") && !bls.category.contains("Mock"),
        "BLS12_381 category must no longer be labeled mock, got: {}",
        bls.category
    );
    assert!(
        !bls.known_attacks.contains("Symbolic Mock") && !bls.classical_bits.contains("symbolic mock"),
        "BLS12_381 metadata must reflect concrete pairing implementation, got: {:?}",
        bls
    );

    let sb = lookup_primitive("SigmaBullets").expect("SigmaBullets must be registered");
    assert_eq!(sb.status, PrimitiveStatus::Recommended);
    assert!(
        !sb.category.contains("Idealized") && !sb.category.contains("Mock"),
        "SigmaBullets category must no longer be labeled mock, got: {}",
        sb.category
    );
    assert!(
        !sb.known_attacks.contains("Symbolic Mock") && !sb.classical_bits.contains("symbolic mock"),
        "SigmaBullets metadata must reflect concrete Sigma + Bulletproofs IPA, got: {:?}",
        sb
    );
}

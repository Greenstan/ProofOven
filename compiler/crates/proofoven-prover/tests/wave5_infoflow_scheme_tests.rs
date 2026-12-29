#![forbid(unsafe_code)]

//! Wave 5 / Phase 11 Step 4 — Scheme-kind-aware information-flow hiding tests.

use proofoven_ir::lower_and_check;
use proofoven_prover::check_infoflow;

fn parse_and_lower(src: &str) -> (proofoven_syntax::SourceFile, proofoven_ir::TypedIr) {
    let ast = proofoven_syntax::parse(src).unwrap_or_else(|errs| {
        panic!("parse failed: {errs:?}\nsource:\n{src}");
    });
    let compiled = lower_and_check(ast.clone());
    (ast, compiled.ir)
}

#[test]
fn user_symenc_encrypt_output_is_hidden_from_infoflow() {
    // Uses the `enc` synonym so the name-based heuristic (`encrypt*`) does not
    // fire; only scheme-kind lookup can recognize this as hiding.
    let src = r#"
level L2

module Crypto:
  scheme Cipher is SymEnc:
    keygen() -> Byte[16]:
      k <-$ uniform(Byte[16])
      return k
    enc(k: Byte[16], m: Byte[16]) -> Byte[16]:
      return AES128.encrypt(pt = m, key = k)
    dec(k: Byte[16], c: Byte[16]) -> Byte[16]:
      return AES128.decrypt(ct = c, key = k)

protocol HiddenCiphertext:
  round 1:
    P:
      k <-$ uniform(Byte[16])
      sk <-$ uniform(Byte[16])
      ct = Crypto.Cipher.enc(k, sk)
    P -> V: ct
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);
    assert!(
        report.ok,
        "user SymEnc ciphertext send must not raise E_INFOFLOW_SECRET_LEAK, got: {:?}",
        report.findings
    );
}

#[test]
fn user_kem_encapsulate_output_is_hidden_from_infoflow() {
    let src = r#"
level L2

scheme ToyKEM is KEM:
  keygen() -> (Byte[32], Byte[32]):
    sk <-$ uniform(Byte[32])
    return (sk, sk)
  encapsulate(pk: Byte[32]) -> (Byte[32], Byte[32]):
    r <-$ uniform(Byte[32])
    return (xor_bytes(pk, r), r)
  decapsulate(sk: Byte[32], ct: Byte[32]) -> Byte[32]:
    return xor_bytes(ct, sk)

protocol KemHidden:
  round 1:
    P:
      seed <-$ uniform(Byte[32])
      (ct, ss) = ToyKEM.encapsulate(seed)
    P -> V: ct
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);
    assert!(
        report.ok,
        "user KEM encapsulation output must not raise E_INFOFLOW_SECRET_LEAK, got: {:?}",
        report.findings
    );
}

#[test]
fn raw_secret_send_still_raises_infoflow_leak() {
    let src = r#"
level L2

scheme Cipher is SymEnc:
  keygen() -> Byte[16]:
    k <-$ uniform(Byte[16])
    return k
  encrypt(k: Byte[16], m: Byte[16]) -> Byte[16]:
    return AES128.encrypt(pt = m, key = k)
  decrypt(k: Byte[16], c: Byte[16]) -> Byte[16]:
    return AES128.decrypt(ct = c, key = k)

protocol MixedFlow:
  round 1:
    P:
      k <-$ uniform(Byte[16])
      sk <-$ uniform(Byte[16])
      ct = Cipher.encrypt(k, sk)
    P -> V: ct
    P -> V: sk
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);
    assert!(!report.ok, "raw secret send must still fail infoflow");
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.code == "E_INFOFLOW_SECRET_LEAK" && f.variable == "sk"),
        "expected E_INFOFLOW_SECRET_LEAK for raw secret `sk`, got: {:?}",
        report.findings
    );
    assert!(
        !report
            .findings
            .iter()
            .any(|f| f.code == "E_INFOFLOW_SECRET_LEAK" && f.variable == "ct"),
        "encrypted ciphertext `ct` must not leak, got: {:?}",
        report.findings
    );
}

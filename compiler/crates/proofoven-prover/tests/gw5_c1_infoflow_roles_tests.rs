#![forbid(unsafe_code)]

//! Spec 17 Wave C1 Stage 2 — Typed scheme-role classification in `infoflow.rs`.
//!
//! Verifies that:
//! 1. Declared schemes (`AEAD`, `MAC`, `SymEnc`) with opaque names and explicit
//!    `@roles(...)` parameter orderings are classified strictly from `SchemeInfo`
//!    metadata (both for hiding checks and key-slot secret-parameter inference).
//! 2. Unannotated user identifiers (`aes_fake`, `hmac_evil`, `mac_machine`,
//!    `Machine.verify`, and open-ended `commit_*`/`prove_*`/`partial_dec_*`/
//!    `combine_dlog_*`/`rerand_*`/`hom_*`/`sha256_*`/`kdf_*`/`prf_*` names) fail
//!    closed: they never grant hiding, OTP-pad derivation, or key-slot privilege.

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
fn renamed_aead_with_roles_uses_declared_key_slot_and_hiding() {
    let src = r#"
level L3

scheme FooBar is AEAD:
  keygen() -> Bits(128):
    k <-$ uniform(Bits(128))
    return k
  @roles(key = "pepper", msg = "payload")
  encrypt(payload: Bits(128), pepper: Bits(128)) -> Bits(128):
    return AES128.encrypt(pt = payload, key = pepper)
  @roles(key = "pepper", ct = ["blob"])
  decrypt(blob: Bits(128), pepper: Bits(128)) -> Bits(128):
    return AES128.decrypt(ct = blob, key = pepper)

protocol AeadRolesCheck(arg_msg: Bits(128), arg_key: Bits(128)):
  parties: A, B
  round 1:
    A:
      k <-$ uniform(Bits(128))
      s <-$ uniform(Bits(128))
      ok_pos = FooBar.encrypt(s, k)
      ok_named = FooBar.encrypt(payload = s, pepper = k)
      bad_zero_pos = FooBar.encrypt(s, 0:128)
      bad_zero_named = FooBar.encrypt(payload = s, pepper = 0:128)
      bad_dec = FooBar.decrypt(s, k)
      _ = FooBar.encrypt(arg_msg, arg_key)
    A -> B: ok_pos
    A -> B: ok_named
    A -> B: bad_zero_pos
    A -> B: bad_zero_named
    A -> B: bad_dec
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(
        report
            .secret_vars
            .iter()
            .any(|v| v == "arg_key"),
        "@roles(key = \"pepper\") must mark slot 1 (`arg_key`) secret, got: {:?}",
        report.secret_vars
    );
    assert!(
        !report
            .secret_vars
            .iter()
            .any(|v| v == "arg_msg"),
        "@roles(msg = \"payload\") must not mark slot 0 (`arg_msg`) secret, got: {:?}",
        report.secret_vars
    );

    for clean in ["ok_pos", "ok_named"] {
        assert!(
            !report.findings.iter().any(|f| f.variable == clean),
            "valid FooBar AEAD call `{clean}` must hide secret, got: {:?}",
            report.findings
        );
    }
    for leaked in ["bad_zero_pos", "bad_zero_named", "bad_dec"] {
        assert!(
            report
                .findings
                .iter()
                .any(|f| f.code == "E_INFOFLOW_SECRET_LEAK" && f.variable == leaked),
            "expected E_INFOFLOW_SECRET_LEAK for `{leaked}`, got: {:?}",
            report.findings
        );
    }
}

#[test]
fn renamed_mac_and_symenc_schemes_classified_by_declared_kind() {
    let src = r#"
level L2

scheme TagBox is MAC:
  keygen() -> Bits(128):
    k <-$ uniform(Bits(128))
    return k
  tag(k: Bits(128), m: Bits(128)) -> Bits(128):
    return HMAC_SHA256(k, m)
  verify(k: Bits(128), m: Bits(128), t: Bits(128)) -> Bool:
    return m == t

scheme CipherZ is SymEnc:
  keygen() -> Bits(128):
    k <-$ uniform(Bits(128))
    return k
  enc(k: Bits(128), m: Bits(128)) -> Bits(128):
    return AES128.encrypt(pt = m, key = k)
  dec(k: Bits(128), c: Bits(128)) -> Bits(128):
    return AES128.decrypt(ct = c, key = k)

protocol OpaqueSchemesCheck:
  parties: A, B
  round 1:
    A:
      k <-$ uniform(Bits(128))
      s <-$ uniform(Bits(128))
      ok_tag = TagBox.tag(k, s)
      bad_tag_zero = TagBox.tag(0:128, s)
      bad_tag_verify = TagBox.verify(k, s, 1:128)
      ok_enc = CipherZ.enc(k, s)
      bad_enc_zero = CipherZ.enc(0:128, s)
      bad_dec = CipherZ.dec(k, s)
    A -> B: ok_tag
    A -> B: bad_tag_zero
    A -> B: bad_tag_verify
    A -> B: ok_enc
    A -> B: bad_enc_zero
    A -> B: bad_dec
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    for clean in ["ok_tag", "ok_enc"] {
        assert!(
            !report.findings.iter().any(|f| f.variable == clean),
            "declared scheme hiding call `{clean}` must stay clean, got: {:?}",
            report.findings
        );
    }
    for leaked in ["bad_tag_zero", "bad_tag_verify", "bad_enc_zero", "bad_dec"] {
        assert!(
            report
                .findings
                .iter()
                .any(|f| f.code == "E_INFOFLOW_SECRET_LEAK" && f.variable == leaked),
            "expected E_INFOFLOW_SECRET_LEAK for `{leaked}`, got: {:?}",
            report.findings
        );
    }
}

#[test]
fn unannotated_lookalike_names_get_no_hiding_or_key_slot_privilege() {
    let src = r#"
level L2

protocol UnannotatedFailClosed(
  alpha_aes: Bits(128),
  alpha_hmac: Bits(128),
  alpha_mac: Bits(128),
  alpha_verify: Bits(128),
  sec: Secret(Bits(128))
):
  parties: A, B
  round 1:
    A:
      k <-$ uniform(Bits(128))
      r <-$ uniform(Bits(128))
      s <-$ uniform(Bits(128))
      u_aes = aes_fake(k, s)
      u_hmac = hmac_evil(k, s)
      u_mac = mac_machine(k, s)
      u_verify = Machine.verify(k, s, 1:128)
      u_otp = hmac_evil(r) xor sec
      u_qual_otp = HMAC_SHA256.unwrap(r) xor sec
      u_commit = commit_evil(s)
      u_prove = prove_evil(s)
      u_pdec = partial_dec_evil(k, s)
      u_comb = combine_dlog_evil(k, s)
      u_rerand = rerand_evil(s)
      u_hom = hom_evil(s)
      u_sha = sha256_evil(s)
      u_kdf = kdf_evil(k, s)
      u_prf = prf_evil(k, s)
      _ = aes_fake(alpha_aes, 1:128)
      _ = hmac_evil(alpha_hmac, 1:128)
      _ = mac_machine(alpha_mac, 1:128)
      _ = Machine.verify(alpha_verify, 1:128, 2:128)
    A -> B: u_aes
    A -> B: u_hmac
    A -> B: u_mac
    A -> B: u_verify
    A -> B: u_otp
    A -> B: u_qual_otp
    A -> B: u_commit
    A -> B: u_prove
    A -> B: u_pdec
    A -> B: u_comb
    A -> B: u_rerand
    A -> B: u_hom
    A -> B: u_sha
    A -> B: u_kdf
    A -> B: u_prf
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok, "unannotated lookalike calls must fail closed");
    for param in ["alpha_aes", "alpha_hmac", "alpha_mac", "alpha_verify"] {
        assert!(
            !report.secret_vars.iter().any(|v| v == param),
            "unannotated call must not grant key-slot privilege to `{param}`, got secret_vars: {:?}",
            report.secret_vars
        );
    }
    for leaked in [
        "u_aes",
        "u_hmac",
        "u_mac",
        "u_verify",
        "u_otp",
        "u_qual_otp",
        "u_commit",
        "u_prove",
        "u_pdec",
        "u_comb",
        "u_rerand",
        "u_hom",
        "u_sha",
        "u_kdf",
        "u_prf",
    ] {
        assert!(
            report
                .findings
                .iter()
                .any(|f| f.code == "E_INFOFLOW_SECRET_LEAK" && f.variable == leaked),
            "unannotated `{leaked}` must leak secret, got: {:?}",
            report.findings
        );
    }
}

#![forbid(unsafe_code)]

//! Wave 5 / Phase 11 Step 4 — Scheme-kind-aware Abadi-Needham analyzer tests.
//!
//! User-declared schemes must be classified by their declared/inferred
//! `SchemeKind` (never by method/owner name strings): SymEnc/PKE `encrypt`
//! counts as encryption, Sig `sign` as signing, and MAC/AEAD schemes provide
//! integrity protection.

use proofoven_ir::{lower_and_check, CompileResult};

fn check_src(src: &str) -> CompileResult {
    let ast = proofoven_syntax::parse(src)
        .unwrap_or_else(|e| panic!("failed to parse test snippet:\n{src}\nerrors: {e:?}"));
    lower_and_check(ast)
}

fn codes(res: &CompileResult) -> Vec<&str> {
    res.diagnostics.iter().map(|d| d.code.as_str()).collect()
}

const SYMENC_SCHEME: &str = r#"
scheme StreamCipher is SymEnc:
  keygen() -> Byte[16]:
    k <-$ uniform(Byte[16])
    return k
  encrypt(k: Byte[16], pt: Byte[16]) -> Byte[16]:
    return AES128.encrypt(pt = pt, key = k)
  decrypt(k: Byte[16], ct: Byte[16]) -> Byte[16]:
    return AES128.decrypt(ct = ct, key = k)
"#;

#[test]
fn user_symenc_encrypt_without_mac_emits_w_an_enc_without_mac() {
    let src = format!(
        r#"
level L1
{SYMENC_SCHEME}

protocol UnauthChannel:
  round 1:
    A:
      k <-$ uniform(Byte[16])
      pt <-$ uniform(Byte[16])
      ct = StreamCipher.encrypt(k, pt)
    A -> B: ct
"#
    );
    let res = check_src(&src);
    assert!(
        codes(&res).contains(&"W_AN_ENC_WITHOUT_MAC"),
        "expected W_AN_ENC_WITHOUT_MAC for user SymEnc scheme, got: {:?}",
        res.diagnostics
    );
}

#[test]
fn user_aead_scheme_clears_w_an_enc_without_mac() {
    let src = r#"
level L1

scheme BoxAead is SymEnc + Aead:
  keygen() -> Byte[16]:
    k <-$ uniform(Byte[16])
    return k
  encrypt(k: Byte[16], pt: Byte[16]) -> Byte[16]:
    return AES128.encrypt(pt = pt, key = k)
  decrypt(k: Byte[16], ct: Byte[16]) -> Byte[16]:
    return AES128.decrypt(ct = ct, key = k)

protocol AuthChannel:
  round 1:
    A:
      k <-$ uniform(Byte[16])
      pt <-$ uniform(Byte[16])
      ct = BoxAead.encrypt(k, pt)
    A -> B: ct
"#;
    let res = check_src(src);
    assert!(
        !codes(&res).contains(&"W_AN_ENC_WITHOUT_MAC"),
        "user AEAD scheme must clear W_AN_ENC_WITHOUT_MAC, got: {:?}",
        res.diagnostics
    );
}

#[test]
fn user_mac_scheme_clears_w_an_enc_without_mac() {
    let src = format!(
        r#"
level L1
{SYMENC_SCHEME}

scheme MacScheme is MAC:
  keygen() -> Byte[16]:
    k <-$ uniform(Byte[16])
    return k
  tag(k: Byte[16], m: Byte[16]) -> Byte[16]:
    return AES128.encrypt(pt = m, key = k)
  verify(k: Byte[16], m: Byte[16], t: Byte[16]) -> Bool:
    return t == AES128.encrypt(pt = m, key = k)

protocol EtMChannel:
  round 1:
    A:
      k_enc <-$ uniform(Byte[16])
      k_mac <-$ uniform(Byte[16])
      pt <-$ uniform(Byte[16])
      ct = StreamCipher.encrypt(k_enc, pt)
      tag = MacScheme.tag(k_mac, ct)
    A -> B: ct
"#
    );
    let res = check_src(&src);
    assert!(
        !codes(&res).contains(&"W_AN_ENC_WITHOUT_MAC"),
        "user MAC scheme must clear W_AN_ENC_WITHOUT_MAC, got: {:?}",
        res.diagnostics
    );
}

#[test]
fn module_qualified_scheme_and_synonym_method_are_classified_by_kind() {
    let src = r#"
level L1

module Crypto:
  scheme WrappedCipher is SymEnc:
    keygen() -> Byte[16]:
      k <-$ uniform(Byte[16])
      return k
    enc(k: Byte[16], pt: Byte[16]) -> Byte[16]:
      return AES128.encrypt(pt = pt, key = k)
    dec(k: Byte[16], ct: Byte[16]) -> Byte[16]:
      return AES128.decrypt(ct = ct, key = k)

protocol QualChannel:
  round 1:
    A:
      k <-$ uniform(Byte[16])
      pt <-$ uniform(Byte[16])
      ct = Crypto.WrappedCipher.enc(k, pt)
    A -> B: ct
"#;
    let res = check_src(src);
    assert!(
        codes(&res).contains(&"W_AN_ENC_WITHOUT_MAC"),
        "module-qualified user SymEnc scheme with `enc` synonym must emit W_AN_ENC_WITHOUT_MAC, got: {:?}",
        res.diagnostics
    );
}

#[test]
fn user_sig_sign_is_classified_as_auth_call() {
    let src = r#"
level L1

scheme MySig is Sig:
  keygen() -> (Bytes, Bytes):
    sk <-$ uniform(Bits(128))
    return (sk, sk)
  sign(sk: Bytes, m: Bytes) -> Bytes:
    return SHA256(sk || m)
  verify(pk: Bytes, m: Bytes, sig: Bytes) -> Bool:
    return sig == SHA256(pk || m)

protocol SignedKex:
  round 1:
    A:
      nonce <-$ Bits(128)
      k_ab <-$ Bits(128)
      s = MySig.sign(sk, (nonce, k_ab))
    A -> B: s
"#;
    let res = check_src(src);
    assert!(
        codes(&res).contains(&"W_AN_MISSING_IDENTITY"),
        "user Sig sign must be classified as an auth/sign call and trigger W_AN_MISSING_IDENTITY, got: {:?}",
        res.diagnostics
    );
}

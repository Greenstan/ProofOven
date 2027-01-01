#![forbid(unsafe_code)]

//! Wave C1 / C1-C tests for `proofoven_ir::scheme_roles`, exact `call_schema`
//! classification, and type-driven role inference (including `A09`).

use std::collections::BTreeMap;

use proofoven_ir::call_schema::{
    classify_verify_owner, classify_verify_owner_with_schemes, VerifyKind,
};
use proofoven_ir::scheme_roles::{
    classify_stdlib_bare_fn, classify_stdlib_owner, resolve_call_schema, resolve_owner_role,
    scheme_kind_to_role, PrimitiveRole,
};
use proofoven_ir::schemes::{analyze_all_schemes, SchemeInfo, SchemeKind};
use proofoven_ir::lower_and_check;

fn scheme_map(src: &str) -> BTreeMap<String, SchemeInfo> {
    let ast = proofoven_syntax::parse(src)
        .unwrap_or_else(|e| panic!("failed to parse snippet:\n{src}\nerrors: {e:?}"));
    analyze_all_schemes(&ast)
        .into_iter()
        .map(|s| (s.name.clone(), s))
        .collect()
}

fn kind_map(src: &str) -> BTreeMap<String, SchemeKind> {
    scheme_map(src)
        .into_iter()
        .filter_map(|(name, info)| info.effective_kind.map(|k| (name, k)))
        .collect()
}

#[test]
fn exact_stdlib_classification_and_no_substring_heuristics() {
    assert_eq!(classify_verify_owner("Machine.verify"), VerifyKind::Unknown);
    assert_eq!(classify_verify_owner("Stage.verify"), VerifyKind::Unknown);
    assert_eq!(classify_verify_owner("Foo_tag.verify"), VerifyKind::Unknown);
    assert_eq!(classify_verify_owner("MyMacWrapper.verify"), VerifyKind::Unknown);
    assert_eq!(classify_verify_owner("HMAC_SHA256.verify"), VerifyKind::Mac);
    assert_eq!(classify_verify_owner("std.crypto.HMAC_SHA256.verify"), VerifyKind::Mac);
    assert_eq!(classify_verify_owner("Ed25519.verify"), VerifyKind::Signature);

    assert_eq!(classify_stdlib_owner("aes_custom"), PrimitiveRole::Unknown);
    assert_eq!(classify_stdlib_owner("hmac_evil"), PrimitiveRole::Unknown);
    assert_eq!(classify_stdlib_owner("Foo_tag"), PrimitiveRole::Unknown);
    assert_eq!(classify_stdlib_owner("AES_GCM"), PrimitiveRole::Aead);
    assert_eq!(classify_stdlib_owner("ChaCha20_Poly1305"), PrimitiveRole::Aead);
    assert_eq!(classify_stdlib_owner("XChaCha20_Poly1305"), PrimitiveRole::Aead);
    assert_eq!(classify_stdlib_owner("AES_CTR"), PrimitiveRole::SymEnc);
    assert_eq!(classify_stdlib_owner("AES_CMAC"), PrimitiveRole::Mac);
    assert_eq!(classify_stdlib_owner("HKDF"), PrimitiveRole::Kdf);
    assert_eq!(classify_stdlib_owner("SHA256"), PrimitiveRole::Hash);
    assert_eq!(classify_stdlib_owner("RSA_OAEP"), PrimitiveRole::Pke);
    assert_eq!(classify_stdlib_owner("ML_KEM"), PrimitiveRole::Kem);
    assert_eq!(classify_stdlib_owner("ML_DSA"), PrimitiveRole::Signature);
    assert_eq!(classify_stdlib_owner("PRF"), PrimitiveRole::Prf);
    assert_eq!(classify_stdlib_owner("OTP"), PrimitiveRole::Otp);

    assert_eq!(classify_stdlib_bare_fn("hmac_evil"), PrimitiveRole::Unknown);
    assert_eq!(classify_stdlib_bare_fn("custom_mac"), PrimitiveRole::Unknown);
    assert_eq!(classify_stdlib_bare_fn("verify"), PrimitiveRole::Unknown);
    assert_eq!(classify_stdlib_bare_fn("senc"), PrimitiveRole::SymEnc);
    assert_eq!(classify_stdlib_bare_fn("aead_encrypt"), PrimitiveRole::Aead);
    assert_eq!(classify_stdlib_bare_fn("hmac_sha256"), PrimitiveRole::Mac);
    assert_eq!(classify_stdlib_bare_fn("verify_sig"), PrimitiveRole::Signature);

    assert_eq!(scheme_kind_to_role(SchemeKind::MAC), PrimitiveRole::Mac);
    assert_eq!(scheme_kind_to_role(SchemeKind::Sig), PrimitiveRole::Signature);
    assert_eq!(scheme_kind_to_role(SchemeKind::SymEnc), PrimitiveRole::SymEnc);
    assert_eq!(scheme_kind_to_role(SchemeKind::BlockCipher), PrimitiveRole::SymEnc);
    assert_eq!(scheme_kind_to_role(SchemeKind::PKE), PrimitiveRole::Pke);
    assert_eq!(scheme_kind_to_role(SchemeKind::KEM), PrimitiveRole::Kem);
    assert_eq!(scheme_kind_to_role(SchemeKind::Hash), PrimitiveRole::Hash);
    assert_eq!(scheme_kind_to_role(SchemeKind::Codec), PrimitiveRole::Unknown);
    assert_eq!(scheme_kind_to_role(SchemeKind::Commitment), PrimitiveRole::Unknown);
}

#[test]
fn declared_schemes_override_opaque_names() {
    let src = r#"
level L3

scheme BoxAlpha is AEAD:
  keygen() -> Bits(128):
    k <-$ Bits(128)
    return k
  encrypt(k: Bits(128), n: Bits(96), ad: Bytes, pt: Bytes) -> Bytes:
    return pt
  decrypt(k: Bits(128), n: Bits(96), ad: Bytes, ct: Bytes) -> Bytes:
    return ct

scheme Foo is MAC:
  keygen() -> Bits(128):
    k <-$ Bits(128)
    return k
  tag(k: Bits(128), m: Bytes) -> Bits(128):
    return k
  verify(k: Bits(128), m: Bytes, t: Bits(128)) -> Bool:
    return true

scheme OpaqueSig is Sig:
  keygen() -> (Bits(128), Bits(128)):
    sk <-$ Bits(128)
    return (sk, sk)
  sign(sk: Bits(128), m: Bytes) -> Bytes:
    return m
  verify(pk: Bits(128), m: Bytes, sig: Bytes) -> Bool:
    return true
"#;
    let kinds = kind_map(src);
    assert_eq!(resolve_owner_role("BoxAlpha", &kinds), PrimitiveRole::SymEnc);
    assert_eq!(resolve_owner_role("Foo", &kinds), PrimitiveRole::Mac);
    assert_eq!(resolve_owner_role("Mod.OpaqueSig", &kinds), PrimitiveRole::Signature);
    assert_eq!(classify_verify_owner_with_schemes("Foo.verify", &kinds), VerifyKind::Mac);
    assert_eq!(
        classify_verify_owner_with_schemes("OpaqueSig.verify", &kinds),
        VerifyKind::Signature
    );
    assert_eq!(
        classify_verify_owner_with_schemes("MyMacWrapper.verify", &kinds),
        VerifyKind::Unknown
    );

    let schemes = scheme_map(src);
    let aead_schema = resolve_call_schema("BoxAlpha.encrypt", 4, &schemes);
    assert_eq!(aead_schema.role, PrimitiveRole::Aead);
    assert_eq!(aead_schema.key_idx, Some(0));
    assert_eq!(aead_schema.nonce_idx, Some(1));
    assert_eq!(aead_schema.aad_idx, Some(2));
    assert_eq!(aead_schema.msg_idx, Some(3));
    assert!(aead_schema.is_nonce_taking);
    assert!(aead_schema.is_reusable_key);
}

#[test]
fn a09_renamed_mac_infers_roles_by_exact_type_without_ambiguity() {
    let src = r#"
level L3
module RenamedPrfMacMod(secparam lambda = 128):
  stub CorePrf: (Bits(128), Bytes) -> Bits(128)

  scheme TagSchemeAlpha is MAC:
    keygen() -> Bits(128):
      material <-$ Bits(128)
      return material
    tag(material: Bits(128), msg: Bytes) -> Bits(128):
      return CorePrf(material, msg)
    verify(material: Bits(128), msg: Bytes, sig: Bits(128)) -> Bool:
      return sig == CorePrf(material, msg)
"#;
    let ast = proofoven_syntax::parse(src).expect("parse A09 snippet");
    let res = lower_and_check(ast);
    assert!(
        !res.diagnostics
            .iter()
            .any(|d| d.code == "E_SCHEME_ROLE_AMBIGUOUS"),
        "A09 renamed MAC must infer roles by type without E_SCHEME_ROLE_AMBIGUOUS, got: {:?}",
        res.diagnostics
    );

    let schemes = scheme_map(src);
    let alpha = schemes.get("TagSchemeAlpha").expect("TagSchemeAlpha present");
    assert!(
        !alpha
            .contract_diags
            .iter()
            .any(|d| d.code == "E_SCHEME_ROLE_AMBIGUOUS"),
        "unexpected contract diagnostics: {:?}",
        alpha.contract_diags
    );
    let roles = alpha.roles.as_ref().expect("inferred roles present");
    assert_eq!(roles.key.as_deref(), Some("material"));
    assert_eq!(roles.msg.as_deref(), Some("msg"));
    assert_eq!(roles.tag.as_deref(), Some("sig"));

    let tag_schema = resolve_call_schema("TagSchemeAlpha.tag", 2, &schemes);
    assert_eq!(tag_schema.role, PrimitiveRole::Mac);
    assert_eq!(tag_schema.key_idx, Some(0));
    assert_eq!(tag_schema.msg_idx, Some(1));
    assert_eq!(tag_schema.tag_idx, None);

    let verify_schema = resolve_call_schema("TagSchemeAlpha.verify", 3, &schemes);
    assert_eq!(verify_schema.role, PrimitiveRole::Mac);
    assert_eq!(verify_schema.key_idx, Some(0));
    assert_eq!(verify_schema.msg_idx, Some(1));
    assert_eq!(verify_schema.tag_idx, Some(2));
}

#[test]
fn truly_ambiguous_mac_params_still_emit_e_scheme_role_ambiguous() {
    let src = r#"
level L3
scheme AmbigMac is MAC:
  keygen() -> Bits(128):
    s <-$ Bits(128)
    return s
  tag(a: Bits(128), b: Bits(128)) -> Bits(128):
    return a
  verify(a: Bits(128), b: Bits(128), t: Bits(128)) -> Bool:
    return t == a
"#;
    let schemes = scheme_map(src);
    let ambig = schemes.get("AmbigMac").expect("AmbigMac present");
    assert!(
        ambig
            .contract_diags
            .iter()
            .any(|d| d.code == "E_SCHEME_ROLE_AMBIGUOUS" && d.is_error),
        "expected E_SCHEME_ROLE_AMBIGUOUS for two Bits(128) params without @roles, got: {:?}",
        ambig.contract_diags
    );
}

//! Spec 17 Wave C1 Stage 2 tests for structural role & secrecy lowering in
//! `proofoven_engines::ir_model`.
//!
//! Verifies:
//! 1. Alpha-invariance of derived secrecy and keystream-uniqueness obligations
//!    (renaming `k_session` / `ptk` -> `banana` / `avocado` and `ks1` -> `mango`
//!    produces identical obligations when structurally derived / used in a key slot).
//! 2. Unrelated public variables named `k_public_id`, `ptk`, `k_public_tag`, or
//!    `ks_public_label` are NOT spuriously treated as secret keys or keystreams.
//! 3. `ks_not_stream` bound to a secret-derived term and NOT used as a keystream
//!    is still given a secrecy obligation (no `starts_with("ks")` suppression).
//! 4. Exact stdlib owner resolution (`std.crypto.AES_GCM`) and declared `scheme`
//!    resolution (`WrapAEAD is AEAD`) drive lowering & key-position detection,
//!    while undeclared lookalike owners (`MyApp.AES_GCM`) fail closed.

use std::collections::BTreeSet;

use proofoven_engines::ir_model::{
    lower_to_symbolic_model, ModelError, SecurityObligation, SymbolicFragment,
    SymbolicProtocolModel,
};

fn try_lower_src(src: &str) -> Result<SymbolicProtocolModel, ModelError> {
    let ast = proofoven_syntax::parse(src).unwrap_or_else(|e| panic!("parse failed: {e:?}\n{src}"));
    let ir = proofoven_ir::lower_and_check(ast.clone()).ir;
    lower_to_symbolic_model(&ast, &ir)
}

fn lower_src(src: &str) -> SymbolicProtocolModel {
    try_lower_src(src).expect("lower_to_symbolic_model")
}

fn secrecy_vars(model: &SymbolicProtocolModel) -> BTreeSet<&str> {
    model
        .obligations
        .iter()
        .filter_map(|o| match o {
            SecurityObligation::Secrecy { var, .. } => Some(var.as_str()),
            _ => None,
        })
        .collect()
}

fn keystream_keys(model: &SymbolicProtocolModel) -> BTreeSet<&str> {
    model
        .obligations
        .iter()
        .filter_map(|o| match o {
            SecurityObligation::KeystreamUnique { key_var, .. } => Some(key_var.as_str()),
            _ => None,
        })
        .collect()
}

#[test]
fn alpha_invariance_of_derived_session_key_and_keystream_obligations() {
    let named_src = r#"
level L1
protocol NamedKeyProto
  threat malicious static (1-of-2, PPT)
  parties: AP, Supplicant
:
  round 1:
    AP:
      anonce <-$ Bits(128)
    AP -> Supplicant: anonce

  round 2:
    Supplicant:
      snonce <-$ Bits(128)
      k_session = HMAC_SHA256(root_secret, anonce || snonce)
      mic = HMAC_SHA256(k_session, snonce)
    Supplicant -> AP: (snonce, mic)

  round 3:
    AP:
      ptk = HMAC_SHA256(root_secret, anonce || snonce)
      mic_ap = HMAC_SHA256(ptk, anonce)
    AP -> Supplicant: (anonce, mic_ap)

  round 4:
    Supplicant:
      pn = 0
      ks1 = SHA256(k_session || pn)
      c1 = msg1 xor ks1
      output c1
"#;

    let renamed_src = r#"
level L1
protocol RenamedKeyProto
  threat malicious static (1-of-2, PPT)
  parties: AP, Supplicant
:
  round 1:
    AP:
      anonce <-$ Bits(128)
    AP -> Supplicant: anonce

  round 2:
    Supplicant:
      snonce <-$ Bits(128)
      banana = HMAC_SHA256(root_secret, anonce || snonce)
      mic = HMAC_SHA256(banana, snonce)
    Supplicant -> AP: (snonce, mic)

  round 3:
    AP:
      avocado = HMAC_SHA256(root_secret, anonce || snonce)
      mic_ap = HMAC_SHA256(avocado, anonce)
    AP -> Supplicant: (anonce, mic_ap)

  round 4:
    Supplicant:
      pn = 0
      mango = SHA256(banana || pn)
      c1 = msg1 xor mango
      output c1
"#;

    let m_named = lower_src(named_src);
    let m_renamed = lower_src(renamed_src);

    assert!(m_named.shared_keys.contains(&"root_secret".to_string()));
    assert!(m_renamed.shared_keys.contains(&"root_secret".to_string()));

    let sec_named = secrecy_vars(&m_named);
    let sec_renamed = secrecy_vars(&m_renamed);

    assert_eq!(
        sec_named,
        BTreeSet::from(["anonce", "snonce", "k_session", "ptk"]),
        "named secrecy obligations mismatch: {sec_named:?}"
    );
    assert_eq!(
        sec_renamed,
        BTreeSet::from(["anonce", "snonce", "banana", "avocado"]),
        "renamed secrecy obligations mismatch: {sec_renamed:?}"
    );

    assert_eq!(keystream_keys(&m_named), BTreeSet::from(["k_session"]));
    assert_eq!(keystream_keys(&m_renamed), BTreeSet::from(["banana"]));
    assert!(!sec_named.contains("mic") && !sec_named.contains("mic_ap"));
    assert!(!sec_renamed.contains("mic") && !sec_renamed.contains("mic_ap"));
    assert!(!sec_named.contains("ks1") && !sec_renamed.contains("mango"));
}

#[test]
fn public_vars_named_k_or_ks_are_not_spuriously_secret_or_keystream() {
    let src = r#"
level L1
protocol MisleadingNamesProto
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      anonce <-$ Bits(128)
      k_public_id = "pub_id"
      ptk = "not_a_key"
      ks_public_label = "pub_label"
      k_public_tag = HMAC_SHA256(master, anonce)
      ks_not_stream = HMAC_SHA256(master, "internal_only")
    Alice -> Bob: (anonce, k_public_id, ptk, ks_public_label, k_public_tag)
"#;

    let model = lower_src(src);
    let sec = secrecy_vars(&model);

    assert!(
        !sec.contains("k_public_id"),
        "public const `k_public_id` must not be secret: {sec:?}"
    );
    assert!(
        !sec.contains("ptk"),
        "public const `ptk` must not be secret: {sec:?}"
    );
    assert!(
        !sec.contains("ks_public_label"),
        "public const `ks_public_label` must not be secret: {sec:?}"
    );
    assert!(
        !sec.contains("k_public_tag"),
        "wire-exposed MAC tag `k_public_tag` must not be secret: {sec:?}"
    );
    assert!(
        sec.contains("ks_not_stream"),
        "internal secret-derived binding `ks_not_stream` not used in XOR must remain secret: {sec:?}"
    );
    assert!(
        keystream_keys(&model).is_empty(),
        "no KeystreamUnique obligation should be emitted without a KeystreamUse: {:?}",
        model.obligations
    );
}

#[test]
fn declared_aead_scheme_and_stdlib_namespace_drive_lowering_and_key_pos() {
    let stdlib_src = r#"
level L2
protocol StdlibAeadProto
  threat active adversary (PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      nonce <-$ Bits(96)
      (ct, tag) = std.crypto.AES_GCM.encrypt(shared_aead, nonce, "hdr", payload)
    Alice -> Bob: (nonce, ct, tag)
"#;
    let m_std = lower_src(stdlib_src);
    assert!(
        !matches!(m_std.fragment, SymbolicFragment::Unsupported(_)),
        "std.crypto.AES_GCM.encrypt must lower cleanly, got {:?}",
        m_std.fragment
    );
    assert!(
        m_std.shared_keys.contains(&"shared_aead".to_string()),
        "key slot of std.crypto.AES_GCM.encrypt must populate shared_keys: {:?}",
        m_std.shared_keys
    );

    let fake_ns_src = r#"
level L2
protocol FakeNamespaceAeadProto
  threat active adversary (PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      nonce <-$ Bits(96)
      (ct, tag) = MyApp.AES_GCM.encrypt(not_stdlib_key, nonce, "hdr", payload)
    Alice -> Bob: (nonce, ct, tag)
"#;
    match try_lower_src(fake_ns_src) {
        Err(ModelError::UnsupportedConstruct(_)) => {}
        Ok(m_fake) => {
            assert!(
                matches!(m_fake.fragment, SymbolicFragment::Unsupported(_)),
                "undeclared MyApp.AES_GCM.encrypt must fail closed, got {:?}",
                m_fake.fragment
            );
            assert!(
                !m_fake.shared_keys.contains(&"not_stdlib_key".to_string()),
                "undeclared MyApp.AES_GCM.encrypt must not classify args as keys: {:?}",
                m_fake.shared_keys
            );
        }
        Err(other) => {
            panic!("undeclared MyApp.AES_GCM.encrypt failed with unexpected error: {other:?}")
        }
    }

    let declared_src = r#"
level L2
scheme WrapAEAD is AEAD:
  keygen() -> Bytes:
    k <-$ Bits(128)
    return k
  encrypt(k: Bytes, n: Bytes, ad: Bytes, m: Bytes) -> (Bytes, Bytes):
    return AES_GCM.encrypt(k, n, ad, m)
  decrypt(k: Bytes, n: Bytes, ad: Bytes, c: Bytes, tag: Bytes) -> Bytes:
    return AES_GCM.decrypt(k, n, ad, c, tag)

protocol DeclaredAeadProto
  threat active adversary (PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      nonce <-$ Bits(96)
      (ct, tag) = WrapAEAD.encrypt(wrap_key, nonce, "hdr", payload)
    Alice -> Bob: (nonce, ct, tag)
"#;
    let m_decl = lower_src(declared_src);
    assert!(
        !matches!(m_decl.fragment, SymbolicFragment::Unsupported(_)),
        "declared `scheme WrapAEAD is AEAD` must lower cleanly, got {:?}",
        m_decl.fragment
    );
    assert!(
        m_decl.shared_keys.contains(&"wrap_key".to_string()),
        "key slot of declared AEAD scheme must populate shared_keys: {:?}",
        m_decl.shared_keys
    );
}

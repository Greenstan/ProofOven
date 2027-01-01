#![cfg(test)]

use super::ast_scan::match_key_owner;
use super::*;

#[test]
fn sanitize_ident_blocks_injection_and_prefixes_keywords() {
    assert!(sanitize_ident("a */ restriction Fake: \"true\" /*").is_err());
    assert!(sanitize_ident("x\nlemma bad: \"true\"").is_err());
    assert!(sanitize_ident("foo(bar)").is_err());
    assert_eq!(sanitize_ident("axiom").unwrap(), "ov_k_axiom");
    assert_eq!(sanitize_ident("last").unwrap(), "ov_k_last");
    assert_eq!(sanitize_ident("restriction").unwrap(), "ov_k_restriction");
    assert_eq!(sanitize_ident("na_rec").unwrap(), "na_rec");
    let esc = escape_string_tag("*/ axiom fake /*");
    assert!(esc.starts_with("str_"));
    assert!(esc.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_'));
}

#[test]
fn rt_w5_09_match_key_owner_exact_or_single_initial_only() {
    let parties = vec!["A".to_string(), "Authenticator".to_string(), "Bob".to_string()];
    assert_eq!(match_key_owner("pk_auth", "pk_", &parties), None);
    assert_eq!(match_key_owner("pk_Au", "pk_", &parties), None);
    assert_eq!(
        match_key_owner("pk_A", "pk_", &parties),
        Some("A".to_string())
    );
    assert_eq!(
        match_key_owner("pk_B", "pk_", &parties),
        Some("Bob".to_string())
    );
    assert_eq!(
        match_key_owner("pk_Authenticator", "pk_", &parties),
        Some("Authenticator".to_string())
    );
    let ambig = vec!["Alice".to_string(), "Attacker".to_string()];
    assert_eq!(match_key_owner("pk_A", "pk_", &ambig), None);
}

#[test]
fn rt_w5_09_symmetric_and_aead_arg_order_and_context_binding() {
    let src = r#"
level L1
protocol SymOrderTest
  threat active adversary (PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      k <-$ Bits(128)
      n <-$ Bits(128)
      m <-$ Bits(128)
      ad = "hdr"
      c_senc = senc(m, k)
      p_sdec = sdec(c_senc, k)
      c_enc2 = encrypt(k, m)
      p_dec2 = decrypt(k, c_enc2)
      c_aead3 = AEAD_Enc(k, n, m)
      c_aead4 = AEAD_Enc(k, n, ad, m)
      c_aead4_other = AEAD_Enc(k, n, "other", m)
      p_aead4 = AEAD_Dec(k, n, ad, c_aead4)
    Alice -> Bob: c_senc
"#;
    let ast = proofoven_syntax::parse(src).expect("parse SymOrderTest");
    let ir = proofoven_ir::lower_and_check(ast.clone()).ir;
    let model = lower_to_symbolic_model(&ast, &ir).expect("lower SymOrderTest");
    let find_bind = |name: &str| -> &SymTerm {
        model.roles[0]
            .steps
            .iter()
            .find_map(|s| match s {
                RoleStep::Bind { var, term } if var == name => Some(term),
                _ => None,
            })
            .unwrap_or_else(|| panic!("missing bind {name}"))
    };
    assert_eq!(
        find_bind("c_senc"),
        &SymTerm::Senc {
            msg: Box::new(SymTerm::Var("m".to_string())),
            key: Box::new(SymTerm::Var("ov_k_k".to_string())),
        }
    );
    assert_eq!(
        find_bind("p_sdec"),
        &SymTerm::Sdec {
            ct: Box::new(SymTerm::Var("c_senc".to_string())),
            key: Box::new(SymTerm::Var("ov_k_k".to_string())),
        }
    );
    assert_eq!(
        find_bind("c_enc2"),
        &SymTerm::Senc {
            msg: Box::new(SymTerm::Var("m".to_string())),
            key: Box::new(SymTerm::Var("ov_k_k".to_string())),
        }
    );
    assert_eq!(
        find_bind("p_dec2"),
        &SymTerm::Sdec {
            ct: Box::new(SymTerm::Var("c_enc2".to_string())),
            key: Box::new(SymTerm::Var("ov_k_k".to_string())),
        }
    );
    match find_bind("c_aead3") {
        SymTerm::Senc { msg, key } => {
            assert_eq!(msg.as_ref(), &SymTerm::Var("m".to_string()));
            assert!(matches!(key.as_ref(), SymTerm::Hmac { .. }));
        }
        other => panic!("expected contextual Senc for AEAD_Enc/3, got {other:?}"),
    }
    let k4 = match find_bind("c_aead4") {
        SymTerm::Senc { key, .. } => key.clone(),
        other => panic!("expected contextual Senc for AEAD_Enc/4, got {other:?}"),
    };
    let k4_other = match find_bind("c_aead4_other") {
        SymTerm::Senc { key, .. } => key.clone(),
        other => panic!("expected contextual Senc for AEAD_Enc/4, got {other:?}"),
    };
    assert_ne!(k4, k4_other, "different AAD must derive distinct key context");
    match find_bind("p_aead4") {
        SymTerm::Sdec { key, .. } => assert_eq!(key, &k4),
        other => panic!("expected contextual Sdec for AEAD_Dec/4, got {other:?}"),
    }
}

#[test]
fn rt_w5_01_if_and_unlowered_verify_classified_unsupported() {
    let with_if = r#"
level L1
protocol IfProto
  threat active adversary (PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      x <-$ Bits(128)
      if x == x:
        y = x
    Alice -> Bob: x
"#;
    let ast = proofoven_syntax::parse(with_if).expect("parse IfProto");
    let ir = proofoven_ir::lower_and_check(ast.clone()).ir;
    let model = lower_to_symbolic_model(&ast, &ir).expect("lower IfProto");
    assert!(
        matches!(model.fragment, SymbolicFragment::Unsupported(_)),
        "RoleStep::If must be Unsupported, got {:?}",
        model.fragment
    );

    let with_verify = r#"
level L1
protocol VerifyProto
  threat active adversary (PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      x <-$ Bits(128)
      assert(x)
    Alice -> Bob: x
"#;
    let ast_v = proofoven_syntax::parse(with_verify).expect("parse VerifyProto");
    let ir_v = proofoven_ir::lower_and_check(ast_v.clone()).ir;
    let model_v = lower_to_symbolic_model(&ast_v, &ir_v).expect("lower VerifyProto");
    assert!(
        matches!(model_v.fragment, SymbolicFragment::Unsupported(_)),
        "unlowered RoleStep::Verify must be Unsupported, got {:?}",
        model_v.fragment
    );
}

#[test]
fn aead_encrypt_two_tuple_destructuring_lowers_ct_and_tag() {
    let src = r#"
level L2
protocol AeadTupleProto
  threat active adversary (PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      k <-$ Bits(256)
      nonce <-$ Bits(96)
      aad = "hdr"
      (ct, tag) = AES_GCM.encrypt(k, nonce, aad, payload)
    Alice -> Bob: (nonce, ct, tag)
"#;
    let ast = proofoven_syntax::parse(src).expect("parse AeadTupleProto");
    let ir = proofoven_ir::lower_and_check(ast.clone()).ir;
    let model = lower_to_symbolic_model(&ast, &ir)
        .expect("2-tuple destructuring of AES_GCM.encrypt should lower cleanly");
    assert!(
        !matches!(model.fragment, SymbolicFragment::Unsupported(_)),
        "unexpected Unsupported fragment: {:?}",
        model.fragment
    );
}

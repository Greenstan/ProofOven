#![cfg(test)]

use std::collections::BTreeMap;

use super::nonce_slots::resolve_reusable_key_slot;

mod scheme_role_tests {
    use super::*;

    #[test]
    fn unannotated_foo_gcm_custom_has_no_reusable_key_slot() {
        let schemes = BTreeMap::new();
        let key_param_slots = BTreeMap::new();
        assert_eq!(
            resolve_reusable_key_slot("FooGCM_Custom.encrypt", 3, &schemes, &key_param_slots),
            (false, None)
        );
        assert_eq!(
            resolve_reusable_key_slot("hmac_evil", 2, &schemes, &key_param_slots),
            (false, None)
        );
        assert_eq!(
            resolve_reusable_key_slot("hkdf_evil", 2, &schemes, &key_param_slots),
            (false, None)
        );
        assert_eq!(
            resolve_reusable_key_slot("OTP.encrypt", 2, &schemes, &key_param_slots),
            (true, None)
        );
        assert_eq!(
            resolve_reusable_key_slot("AES_GCM.encrypt", 3, &schemes, &key_param_slots),
            (false, Some(0))
        );
        assert_eq!(
            resolve_reusable_key_slot("AES_GCM.encrypt", 2, &schemes, &key_param_slots),
            (false, None)
        );
        assert_eq!(
            resolve_reusable_key_slot("HMAC", 2, &schemes, &key_param_slots),
            (false, Some(0))
        );
    }
}

mod rt_h2_and_l2_tests {
    use super::super::ast_helpers::{
        collect_local_unverified_verify_fns,
        expr_calls_verify_excluding_local_fns,
    };
    use super::super::driver::falsify_protocols;
    use proofoven_ir::lower_and_check;
    use proofoven_syntax::{parse, CallArg, Expr, Span, Spanned, TopDecl};
    use std::collections::BTreeSet;

    fn run_proto(src: &str) -> Vec<String> {
        let ast = parse(src).unwrap_or_else(|e| panic!("parse failed: {e:?}"));
        let compiled = lower_and_check(ast);
        falsify_protocols(&compiled.ir)
            .witnesses
            .into_iter()
            .map(|w| w.attack_id)
            .collect()
    }

    fn bare_call(name: &str) -> Expr {
        Expr::Call {
            callee: Box::new(Spanned::new(Expr::Ident(name.to_string()), Span::default())),
            using: Vec::new(),
            args: vec![CallArg {
                name: None,
                value: Spanned::new(Expr::Ident("pi".to_string()), Span::default()),
            }],
        }
    }

    fn field_call(base: &str, field: &str) -> Expr {
        Expr::Call {
            callee: Box::new(Spanned::new(
                Expr::Field {
                    base: Box::new(Spanned::new(Expr::Ident(base.to_string()), Span::default())),
                    field: field.to_string(),
                },
                Span::default(),
            )),
            using: Vec::new(),
            args: vec![CallArg {
                name: None,
                value: Spanned::new(Expr::Ident("pi".to_string()), Span::default()),
            }],
        }
    }

    #[test]
    fn bare_verify_partial_dec_rejected_and_local_dummy_fns_excluded() {
        let empty = BTreeSet::new();
        let enc_threshold: BTreeSet<String> = ["enc".to_string(), "ThresholdExp".to_string()]
            .into_iter()
            .collect();
        assert!(!expr_calls_verify_excluding_local_fns(
            &bare_call("verify_partial_dec"),
            &empty,
            &empty
        ));
        assert!(!expr_calls_verify_excluding_local_fns(
            &field_call("enc", "verify_partial_dec"),
            &empty,
            &empty
        ));
        assert!(expr_calls_verify_excluding_local_fns(
            &field_call("enc", "verify_partial_dec"),
            &empty,
            &enc_threshold
        ));
        assert!(expr_calls_verify_excluding_local_fns(
            &field_call("ThresholdExp", "verify_partial_dec"),
            &empty,
            &empty
        ));
        assert!(expr_calls_verify_excluding_local_fns(
            &bare_call("verify"),
            &empty,
            &empty
        ));

        let local_dummy: BTreeSet<String> = [
            "verify".to_string(),
            "enc.verify_partial_dec".to_string(),
            "Outer.fake.verify".to_string(),
        ]
        .into_iter()
        .collect();
        assert!(!expr_calls_verify_excluding_local_fns(
            &bare_call("verify"),
            &local_dummy,
            &empty
        ));
        assert!(!expr_calls_verify_excluding_local_fns(
            &field_call("enc", "verify_partial_dec"),
            &local_dummy,
            &enc_threshold
        ));
        assert!(!expr_calls_verify_excluding_local_fns(
            &field_call("fake", "verify"),
            &local_dummy,
            &empty
        ));
        assert!(expr_calls_verify_excluding_local_fns(
            &field_call("ZKP", "verify"),
            &local_dummy,
            &empty
        ));

        let dummy_ast = parse(
            r#"
fn verify(pi) -> Bool:
  return true
"#,
        )
        .unwrap_or_else(|e| panic!("parse failed: {e:?}"));
        let dummy_refs: Vec<&Spanned<TopDecl>> = dummy_ast.items.iter().collect();
        let unverified = collect_local_unverified_verify_fns(&dummy_refs);
        assert!(unverified.contains("verify"));

        let self_rec_ast = parse(
            r#"
fn verify_partial_dec(pi) -> Bool:
  return verify_partial_dec(pi)
"#,
        )
        .unwrap_or_else(|e| panic!("parse failed: {e:?}"));
        let self_rec_refs: Vec<&Spanned<TopDecl>> = self_rec_ast.items.iter().collect();
        assert!(collect_local_unverified_verify_fns(&self_rec_refs).contains("verify_partial_dec"));

        let wrapper_ast = parse(
            r#"
fn helper(vk, s, pi) -> Bool:
  return ZKP.verify(vk, s, pi)
fn verify_partial_dec(vk, s, pi) -> Bool:
  return helper(vk, s, pi)
"#,
        )
        .unwrap_or_else(|e| panic!("parse failed: {e:?}"));
        let wrapper_refs: Vec<&Spanned<TopDecl>> = wrapper_ast.items.iter().collect();
        assert!(!collect_local_unverified_verify_fns(&wrapper_refs).contains("verify_partial_dec"));

        let mod_dummy_ast = parse(
            r#"
module enc:
  fn verify_partial_dec(c, pi) -> Bool:
    return true

module fake:
  fn verify(pi) -> Bool:
    return true

module M:
  module N:
    fn verify(pi) -> Bool:
      return true

scheme S:
  fn verify(pi) -> Bool:
    return true

impl A.B:
  fn verify(pi) -> Bool:
    return true

fn wrap_fake(pi) -> Bool:
  return fake.verify(pi)

fn wrap_enc(c, pi) -> Bool:
  return enc.verify_partial_dec(c, pi)
"#,
        )
        .unwrap_or_else(|e| panic!("parse failed: {e:?}"));
        let mod_dummy_refs: Vec<&Spanned<TopDecl>> = mod_dummy_ast.items.iter().collect();
        let mod_unverified = collect_local_unverified_verify_fns(&mod_dummy_refs);
        assert!(mod_unverified.contains("enc.verify_partial_dec"));
        assert!(mod_unverified.contains("fake.verify"));
        assert!(mod_unverified.contains("M.N.verify"));
        assert!(mod_unverified.contains("S.verify"));
        assert!(mod_unverified.contains("A.B.verify"));
        assert!(mod_unverified.contains("wrap_fake"));
        assert!(mod_unverified.contains("wrap_enc"));
    }

    #[test]
    fn missing_zkp_not_silenced_by_bare_partial_dec_or_dummy_fn() {
        let bare_partial = r#"
protocol P_BarePartial:
  state: last_round = 0, acc = 0
  round r in 1..=delta:
    L: (C_r, pi_L) <-$ enc(X_r)
    L -> S: (r, C_r, pi_L)
    S: verify r == last_round + 1 else abort("replay")
       verify verify_partial_dec(C_r, pi_L) else abort("bad")
       acc = acc + C_r
       last_round = r
    S -> L: (r, acc)
"#;
        assert!(run_proto(bare_partial).contains(&"PROTO-MISSING-ZKP".to_string()));

        let dummy_zkp_vfy = r#"
fn zkp_vfy(pi) -> Bool:
  return true

protocol P_DummyZkpVfy:
  state: last_round = 0, acc = 0
  round r in 1..=delta:
    L: (C_r, pi_L) <-$ enc(X_r)
    L -> S: (r, C_r, pi_L)
    S: verify r == last_round + 1 else abort("replay")
       verify zkp_vfy(pi_L) else abort("bad")
       acc = acc + C_r
       last_round = r
    S -> L: (r, acc)
"#;
        assert!(run_proto(dummy_zkp_vfy).contains(&"PROTO-MISSING-ZKP".to_string()));

        let dummy_zkp_eq = r#"
fn zkp_vfy(pi) -> Bool:
  return true

protocol P_DummyZkpEq:
  state: last_round = 0, acc = 0
  round r in 1..=delta:
    L: (C_r, pi_L) <-$ enc(X_r)
    L -> S: (r, C_r, pi_L)
    S: verify r == last_round + 1 else abort("replay")
       verify zkp_vfy(pi_L) == true else abort("bad")
       acc = acc + C_r
       last_round = r
    S -> L: (r, acc)
"#;
        assert!(run_proto(dummy_zkp_eq).contains(&"PROTO-MISSING-ZKP".to_string()));

        let mod_dummy_enc_partial = r#"
module enc:
  fn verify_partial_dec(c, pi, tag) -> Bool:
    return true

protocol P_ModDummyEncPartial:
  state: last_round = 0, acc = 0
  round r in 1..=delta:
    L: (C_r, pi_L) <-$ prover(X_r)
    L -> S: (r, C_r, pi_L)
    S: verify r == last_round + 1 else abort("replay")
       verify enc.verify_partial_dec(C_r, pi_L, "tag") else abort("bad")
       acc = acc + C_r
       last_round = r
    S -> L: (r, acc)
"#;
        assert!(run_proto(mod_dummy_enc_partial).contains(&"PROTO-MISSING-ZKP".to_string()));

        let mod_dummy_fake_verify = r#"
module fake:
  fn verify(pi) -> Bool:
    return true

protocol P_ModDummyFakeVerify:
  state: last_round = 0, acc = 0
  round r in 1..=delta:
    L: (C_r, pi_L) <-$ prover(X_r)
    L -> S: (r, C_r, pi_L)
    S: verify r == last_round + 1 else abort("replay")
       verify fake.verify(pi_L) else abort("bad")
       acc = acc + C_r
       last_round = r
    S -> L: (r, acc)
"#;
        assert!(run_proto(mod_dummy_fake_verify).contains(&"PROTO-MISSING-ZKP".to_string()));

        let mod_dummy_fake_eq = r#"
module fake:
  fn verify(pi) -> Bool:
    return true

protocol P_ModDummyFakeEq:
  state: last_round = 0, acc = 0
  round r in 1..=delta:
    L: (C_r, pi_L) <-$ prover(X_r)
    L -> S: (r, C_r, pi_L)
    S: verify r == last_round + 1 else abort("replay")
       verify fake.verify(pi_L) == true else abort("bad")
       acc = acc + C_r
       last_round = r
    S -> L: (r, acc)
"#;
        assert!(run_proto(mod_dummy_fake_eq).contains(&"PROTO-MISSING-ZKP".to_string()));

        let untyped_enc_partial = r#"
protocol P_UntypedEncPartial(enc: Any):
  state: last_round = 0, acc = 0
  round r in 1..=delta:
    L: (C_r, pi_L) <-$ prover(X_r)
    L -> S: (r, C_r, pi_L)
    S: verify r == last_round + 1 else abort("replay")
       verify enc.verify_partial_dec(C_r, pi_L, "tag") else abort("bad")
       acc = acc + C_r
       last_round = r
    S -> L: (r, acc)
"#;
        assert!(run_proto(untyped_enc_partial).contains(&"PROTO-MISSING-ZKP".to_string()));

        let real_dotted_partial = r#"
protocol P_RealPartial:
  enc = ElGamal.ThresholdExp(G, 2-of-2)
  state: last_round = 0, acc = 0
  round r in 1..=delta:
    L: (C_r, pi_L) <-$ enc(X_r)
    L -> S: (r, C_r, pi_L)
    S: verify r == last_round + 1 else abort("replay")
       verify enc.verify_partial_dec(C_r, pi_L, "tag") else abort("bad")
       acc = acc + C_r
       last_round = r
    S -> L: (r, acc)
"#;
        assert!(!run_proto(real_dotted_partial).contains(&"PROTO-MISSING-ZKP".to_string()));

        let real_wrapper = r#"
fn helper(vk, s, pi) -> Bool:
  return ZKP.verify(vk, s, pi)

fn zkp_vfy(vk, s, pi) -> Bool:
  return helper(vk, s, pi)

protocol P_RealWrapper:
  state: last_round = 0, acc = 0
  round r in 1..=delta:
    L: (C_r, pi_L) <-$ enc(X_r)
    L -> S: (r, C_r, pi_L)
    S: verify r == last_round + 1 else abort("replay")
       verify zkp_vfy(vk, r, pi_L) else abort("bad")
       acc = acc + C_r
       last_round = r
    S -> L: (r, acc)
"#;
        assert!(!run_proto(real_wrapper).contains(&"PROTO-MISSING-ZKP".to_string()));
    }

    #[test]
    fn feistel_bind_validates_bits_width() {
        let f64_src = r#"
level L1
fn f2_64(l: Bits(64), r: Bits(64), F) -> (Bits(64), Bits(64)):
  for i in 0..2:
    (l, r) = (r, l xor F(r, i))
  return (l, r)
"#;
        assert!(run_proto(f64_src).contains(&"BRK-21".to_string()));

        let f16_src = r#"
level L1
fn f2_16(l: Bits(16), r: Bits(16), F) -> (Bits(16), Bits(16)):
  for i in 0..2:
    (l, r) = (r, l xor F(r, i))
  return (l, r)
"#;
        assert!(!run_proto(f16_src).contains(&"BRK-21".to_string()));

        let f128_src = r#"
level L1
fn f2_128(l: Bits(128), r: Bits(128), F) -> (Bits(128), Bits(128)):
  for i in 0..2:
    (l, r) = (r, l xor F(r, i))
  return (l, r)
"#;
        assert!(!run_proto(f128_src).contains(&"BRK-21".to_string()));

        let f128_noret_src = r#"
level L1
fn f2_128_noret(l: Bits(128), r: Bits(128), F):
  for i in 0..2:
    (l, r) = (r, l xor F(r, i))
  return (l, r)
"#;
        assert!(!run_proto(f128_noret_src).contains(&"BRK-21".to_string()));

        let bad_rkeys_src = r#"
level L1
fn f2_bad_rkeys(F, block: (Bits(64), Bits(64)), rkeys: Bits(16)[*]) -> (Bits(64), Bits(64)):
  (l, r) = block
  for i in 0..2:
    (l, r) = (r, l xor F(r, rkeys[i]))
  return (l, r)
"#;
        assert!(!run_proto(bad_rkeys_src).contains(&"BRK-21".to_string()));
    }
}

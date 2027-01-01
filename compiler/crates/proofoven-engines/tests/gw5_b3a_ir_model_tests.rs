//! Gate G-W5 Batch 3-A tests for `proofoven_engines::ir_model`.
//!
//! Covers all 6 architectural fixes:
//! 1. Schema-driven named-arg resolution (`resolve_call_args`, `gw5_05`).
//! 2. Provably injective `sanitize_ident`, case-colliding parties, injective
//!    obligation IDs (`gw5_07`, `gw5_08`), distinct `recv_item_{pos}`, and
//!    exact decryption dataflow without `_rec` stem heuristics.
//! 3. Structured `ThreatMode` parsing via `proofoven_ir::threat::parse_structured_threat` (`gw5_09`).
//! 4. Additive `diff` and `KeystreamUnique` obligations (`gw5_06`).
//! 5. Usage-based key/secret/PSK classification, derived-key secrecy, DH
//!    session-key agreement, public constants, and `is_dh_exp` usage check (`gw5_10`).
//! 6. User `fn` inlining / fail-closed rejection, `xor_bytes`, `declassify`,
//!    prelude rejection, `has_unframed_concat`, module-nested protocols, and
//!    `send`-in-`if`/`while`/`match` (`gw5_11`).

use std::collections::BTreeSet;
use std::path::PathBuf;

use proofoven_engines::ir_model::{
    lower_named_protocol, lower_to_symbolic_model, resolve_call_args, sanitize_ident,
    RecvExpect, RecvPatternItem, RoleStep, SecurityObligation, SymTerm, SymbolicFragment,
    SymbolicProtocolModel, ThreatModel,
};
use proofoven_syntax::{CallArg, Expr, Span, Spanned};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn lower_src(src: &str) -> SymbolicProtocolModel {
    let ast = proofoven_syntax::parse(src).unwrap_or_else(|e| panic!("parse failed: {e:?}\n{src}"));
    let ir = proofoven_ir::lower_and_check(ast.clone()).ir;
    lower_to_symbolic_model(&ast, &ir).expect("lower_to_symbolic_model")
}

fn lower_file(rel: &str) -> SymbolicProtocolModel {
    let path = repo_root().join(rel);
    let src = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("read {path:?}: {e}"));
    lower_src(&src)
}

fn sp(e: Expr) -> Spanned<Expr> {
    Spanned {
        node: e,
        span: Span::new(0, 0, 1, 1),
    }
}

fn named(name: &str, e: Expr) -> CallArg {
    CallArg {
        name: Some(name.to_string()),
        value: sp(e),
    }
}

fn pos(e: Expr) -> CallArg {
    CallArg {
        name: None,
        value: sp(e),
    }
}

// =========================================================================
// 1. Schema-driven named-arg resolver (FAM-10, Q4:EXT-GW5-01, gw5_05)
// =========================================================================

#[test]
fn b3a_fix1_resolve_call_args_canonical_order_and_errors() {
    let m = Expr::Ident("m".into());
    let k = Expr::Ident("k".into());
    let n = Expr::Ident("n".into());
    let ad = Expr::Ident("ad".into());
    let ct = Expr::Ident("ct".into());
    let pk = Expr::Ident("pk".into());
    let sk = Expr::Ident("sk".into());
    let sig = Expr::Ident("sig".into());
    let zero = Expr::Int(0);

    // senc: (msg, key)
    assert_eq!(
        resolve_call_args("senc", &[named("key", zero.clone()), named("msg", m.clone())]).unwrap(),
        vec![&m, &zero]
    );
    assert_eq!(
        resolve_call_args("senc", &[named("k", k.clone()), named("pt", m.clone())]).unwrap(),
        vec![&m, &k]
    );
    assert_eq!(
        resolve_call_args("senc", &[named("plaintext", m.clone()), named("key", k.clone())]).unwrap(),
        vec![&m, &k]
    );
    assert_eq!(
        resolve_call_args("senc", &[pos(m.clone()), named("k", k.clone())]).unwrap(),
        vec![&m, &k]
    );

    // sdec: (ct, key)
    assert_eq!(
        resolve_call_args("sdec", &[named("k", k.clone()), named("ciphertext", ct.clone())]).unwrap(),
        vec![&ct, &k]
    );

    // AEAD_Enc / aead_enc / AES_GCM_Enc: (key, nonce, [ad], msg)
    for fname in ["AEAD_Enc", "aead_enc", "AES_GCM_Enc"] {
        assert_eq!(
            resolve_call_args(
                fname,
                &[named("pt", m.clone()), named("iv", n.clone()), named("k", k.clone())]
            )
            .unwrap(),
            vec![&k, &n, &m]
        );
        assert_eq!(
            resolve_call_args(
                fname,
                &[
                    named("msg", m.clone()),
                    named("aad", ad.clone()),
                    named("nonce", n.clone()),
                    named("key", k.clone()),
                ]
            )
            .unwrap(),
            vec![&k, &n, &ad, &m]
        );
    }

    // AEAD_Dec / aead_dec / AES_GCM_Dec: (key, nonce, [ad], ct)
    for fname in ["AEAD_Dec", "aead_dec", "AES_GCM_Dec"] {
        assert_eq!(
            resolve_call_args(
                fname,
                &[
                    named("c", ct.clone()),
                    named("ad", ad.clone()),
                    named("n", n.clone()),
                    named("k", k.clone()),
                ]
            )
            .unwrap(),
            vec![&k, &n, &ad, &ct]
        );
    }

    // PKE_Enc / aenc, PKE_Dec / adec
    assert_eq!(
        resolve_call_args("PKE_Enc", &[named("plaintext", m.clone()), named("pubkey", pk.clone())]).unwrap(),
        vec![&pk, &m]
    );
    assert_eq!(
        resolve_call_args("adec", &[named("ciphertext", ct.clone()), named("seckey", sk.clone())]).unwrap(),
        vec![&sk, &ct]
    );

    // HMAC / HMAC_SHA256 / KDF / hmac / kdf
    for fname in ["HMAC", "HMAC_SHA256", "KDF", "hmac", "kdf"] {
        assert_eq!(
            resolve_call_args(fname, &[named("data", m.clone()), named("k", k.clone())]).unwrap(),
            vec![&k, &m]
        );
    }

    // Sign / sign & VerifySig / verify_sig
    assert_eq!(
        resolve_call_args("Sign", &[named("m", m.clone()), named("key", sk.clone())]).unwrap(),
        vec![&sk, &m]
    );
    assert_eq!(
        resolve_call_args(
            "VerifySig",
            &[
                named("signature", sig.clone()),
                named("m", m.clone()),
                named("vk", pk.clone()),
            ]
        )
        .unwrap(),
        vec![&pk, &m, &sig]
    );

    // diff
    assert_eq!(
        resolve_call_args("diff", &[named("right", k.clone()), named("left", m.clone())]).unwrap(),
        vec![&m, &k]
    );

    // Fail-closed errors
    assert!(resolve_call_args("senc", &[named("key", k.clone()), named("k", zero.clone())]).is_err());
    assert!(resolve_call_args("senc", &[named("key", k.clone()), named("key", zero.clone())]).is_err());
    assert!(resolve_call_args("senc", &[named("unknown", m.clone()), named("key", k.clone())]).is_err());
    assert!(resolve_call_args("AEAD_Enc", &[named("key", k.clone()), named("msg", m.clone())]).is_err());
    assert!(resolve_call_args("senc", &[named("key", k.clone()), pos(m.clone())]).is_err());
    assert!(resolve_call_args("senc", &[pos(m.clone()), named("msg", k.clone())]).is_err());
}

#[test]
fn b3a_fix1_gw5_05_named_arg_senc_swap() {
    let model = lower_file("specs/17-verified-reliability/oracles/fixtures/gw5/gw5_05_named_arg_senc_swap.oven");
    let ct_term = model.roles[0]
        .steps
        .iter()
        .find_map(|s| match s {
            RoleStep::Bind { var, term } if var == "ct" => Some(term),
            _ => None,
        })
        .expect("ct binding");
    assert_eq!(
        ct_term,
        &SymTerm::Senc {
            msg: Box::new(SymTerm::Var("m".into())),
            key: Box::new(SymTerm::Const("c_0".into())),
        }
    );
}

// =========================================================================
// 2. Injective sanitize_ident, case-colliding parties, obligation IDs,
//    distinct recv_item_{pos}, exact dataflow (gw5_07, gw5_08)
// =========================================================================

#[test]
fn b3a_fix2_sanitize_ident_injective_and_expanded_keywords() {
    let samples = [
        "k",
        "ov_k",
        "ov_k_k",
        "ov_u_ov_k",
        "0x",
        "ov_d_0x",
        "secret",
        "c",
        "ov_net_ch",
        "query",
        "event",
        "inj",
        "free",
        "const",
        "fun",
        "reduc",
        "equation",
        "channel",
        "table",
        "process",
        "new",
        "let",
        "in",
        "out",
        "if",
        "then",
        "else",
        "not",
        "forall",
        "exists",
        "phase",
        "choice",
        "diff",
        "axiom",
        "restriction",
        "lemma",
        "rule",
        "theory",
        "begin",
        "end",
        "builtins",
        "functions",
        "equations",
        "predicates",
        "last",
        "fr",
        "ku",
        "bitstring",
        "host",
        "skey",
        "pkey",
        "exponent",
        "g",
        "true",
        "false",
        "normal_var",
        "OV_mixed",
    ];
    let mut outputs = BTreeSet::new();
    for s in samples {
        let out = sanitize_ident(s).unwrap_or_else(|e| panic!("failed {s}: {e}"));
        assert!(
            outputs.insert(out.clone()),
            "collision detected: {s} -> {out}"
        );
    }
    assert_eq!(sanitize_ident("0x").unwrap(), "ov_d_0x");
    assert_eq!(sanitize_ident("ov_k").unwrap(), "ov_u_ov_k");
    assert_eq!(sanitize_ident("OV_mixed").unwrap(), "ov_u_OV_mixed");
    assert_eq!(sanitize_ident("k").unwrap(), "ov_k_k");
    assert_eq!(sanitize_ident("secret").unwrap(), "ov_k_secret");
    assert_eq!(sanitize_ident("c").unwrap(), "ov_k_c");
    assert_eq!(sanitize_ident("ov_net_ch").unwrap(), "ov_u_ov_net_ch");
    assert_eq!(sanitize_ident("normal_var").unwrap(), "normal_var");
}

#[test]
fn b3a_fix2_gw5_08_ov_ident_no_collision() {
    let model = lower_file("specs/17-verified-reliability/oracles/fixtures/gw5/gw5_08_ov_ident_collision.oven");
    assert!(model.public_msgs.contains(&"ov_k_k".to_string()));
    let sampled_var = model.roles[0].steps.iter().find_map(|s| match s {
        RoleStep::FreshNonce { var, .. } => Some(var.clone()),
        _ => None,
    });
    assert_eq!(sampled_var.as_deref(), Some("ov_u_ov_k"));
    assert!(!model.public_msgs.contains(&"ov_u_ov_k".to_string()));
}

#[test]
fn b3a_fix2_case_colliding_party_names_disambiguated() {
    let src = r#"
level L1
protocol CaseParties
  threat malicious static (1-of-2, PPT)
  parties: Alice, ALICE
:
  round 1:
    Alice:
      na <-$ Bits(128)
      m1 = PKE_Enc(pk_ALICE, (na, Alice))
    Alice -> ALICE: m1
  round 2:
    ALICE:
      nb <-$ Bits(128)
      m2 = PKE_Enc(pk_Alice, (nb, ALICE))
    ALICE -> Alice: m2
"#;
    let model = lower_src(src);
    assert_eq!(model.roles[0].safe_name, "p0_Alice");
    assert_eq!(model.roles[1].safe_name, "p1_ALICE");
    let m1 = model.roles[0].steps.iter().find_map(|s| match s {
        RoleStep::Bind { var, term } if var == "m1" => Some(term),
        _ => None,
    });
    assert!(matches!(
        m1,
        Some(SymTerm::Aenc { pk, .. }) if pk.as_ref() == &SymTerm::PubKey { role: "ALICE".into() }
    ));
    let m2 = model.roles[1].steps.iter().find_map(|s| match s {
        RoleStep::Bind { var, term } if var == "m2" => Some(term),
        _ => None,
    });
    assert!(matches!(
        m2,
        Some(SymTerm::Aenc { pk, .. }) if pk.as_ref() == &SymTerm::PubKey { role: "Alice".into() }
    ));
}

#[test]
fn b3a_fix2_gw5_07_obligation_id_collision_preserved() {
    let model = lower_file("specs/17-verified-reliability/oracles/fixtures/gw5/gw5_07_obligation_id_collision.oven");
    let sec_ids: BTreeSet<&str> = model
        .obligations
        .iter()
        .filter_map(|o| match o {
            SecurityObligation::Secrecy { id, .. } => Some(id.as_str()),
            _ => None,
        })
        .collect();
    assert!(sec_ids.contains("sec_r0_a_b_nb"), "got {sec_ids:?}");
    assert!(sec_ids.contains("sec_r1_a_b_nb"), "got {sec_ids:?}");
    assert!(!sec_ids.iter().any(|id| id.ends_with("_kp")), "kp=H(\"pub\") must not have secrecy: {sec_ids:?}");

    // Every obligation ID is globally unique (case-insensitively).
    let all_ids: Vec<String> = model
        .obligations
        .iter()
        .map(|o| o.id().to_ascii_lowercase())
        .collect();
    let unique_ids: BTreeSet<String> = all_ids.iter().cloned().collect();
    assert_eq!(all_ids.len(), unique_ids.len());
}

#[test]
fn b3a_fix2_distinct_recv_item_indices() {
    let src = r#"
level L1
protocol MultiHashTuple
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      a <-$ Bits(128)
      b <-$ Bits(128)
    Alice -> Bob: (H(a), H(b))
  round 2:
    Bob:
      x = 1
"#;
    let model = lower_src(src);
    let recv = model.roles[1].steps.iter().find_map(|s| match s {
        RoleStep::Recv { expect, .. } => Some(expect),
        _ => None,
    });
    assert_eq!(
        recv,
        Some(&RecvExpect::PlainTuple {
            items: vec![
                RecvPatternItem::BindVar("recv_item_0".into()),
                RecvPatternItem::BindVar("recv_item_1".into()),
            ]
        })
    );
}

#[test]
fn b3a_fix2_exact_dataflow_replaces_rec_heuristic() {
    // Renamed variables (`echoed`, `resp_nonce`, `done_tok`) must still match exact CheckVar!
    let renamed = r#"
level L1
protocol NSLPK_RenamedVars
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      na <-$ Bits(128)
      m1 = PKE_Enc(pk_B, (na, Alice))
    Alice -> Bob: m1
  round 2:
    Bob:
      echoed = PKE_Dec(sk_B, m1)
      nb <-$ Bits(128)
      m2 = PKE_Enc(pk_A, (echoed, nb, Bob))
    Bob -> Alice: m2
  round 3:
    Alice:
      resp_nonce = PKE_Dec(sk_A, m2)
      m3 = PKE_Enc(pk_B, resp_nonce)
    Alice -> Bob: m3
    Bob:
      done_tok = PKE_Dec(sk_B, m3)
      output (echoed, done_tok)
"#;
    let model = lower_src(renamed);
    let alice_recv = model.roles[0].steps.iter().find_map(|s| match s {
        RoleStep::Recv { expect, .. } => Some(expect),
        _ => None,
    });
    assert_eq!(
        alice_recv,
        Some(&RecvExpect::AencTuple {
            items: vec![
                RecvPatternItem::CheckVar("na".into()),
                RecvPatternItem::BindVar("nb".into()),
                RecvPatternItem::CheckPeer,
            ]
        })
    );
    let bob_recvs: Vec<&RecvExpect> = model.roles[1]
        .steps
        .iter()
        .filter_map(|s| match s {
            RoleStep::Recv { expect, .. } => Some(expect),
            _ => None,
        })
        .collect();
    assert_eq!(
        bob_recvs[0],
        &RecvExpect::AencTuple {
            items: vec![RecvPatternItem::BindVar("na".into()), RecvPatternItem::BindPeer]
        }
    );
    assert_eq!(
        bob_recvs[1],
        &RecvExpect::AencSingle {
            item: RecvPatternItem::CheckVar("nb".into())
        }
    );

    // Without decryption dataflow, literal `na_rec` must NOT falsely match `na`.
    let fake_stem = r#"
level L1
protocol FakeStem
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      na <-$ Bits(128)
      m1 = PKE_Enc(pk_B, (na, Alice))
    Alice -> Bob: m1
  round 2:
    Bob:
      nb <-$ Bits(128)
      m2 = PKE_Enc(pk_A, (na_rec, nb, Bob))
    Bob -> Alice: m2
  round 3:
    Alice:
      x = PKE_Dec(sk_A, m2)
"#;
    let fake_model = lower_src(fake_stem);
    let alice_recv_fake = fake_model.roles[0].steps.iter().find_map(|s| match s {
        RoleStep::Recv { expect, .. } => Some(expect),
        _ => None,
    });
    assert_eq!(
        alice_recv_fake,
        Some(&RecvExpect::AencTuple {
            items: vec![
                RecvPatternItem::BindVar("recv_item_0".into()),
                RecvPatternItem::BindVar("nb".into()),
                RecvPatternItem::CheckPeer,
            ]
        })
    );

    // Even when `na_rec` is a real sampled variable without decryption dataflow,
    // it must NOT falsely match `na`.
    let fake_stem_var = r#"
level L1
protocol FakeStemVar
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      na <-$ Bits(128)
      m1 = PKE_Enc(pk_B, (na, Alice))
    Alice -> Bob: m1
  round 2:
    Bob:
      na_rec <-$ Bits(128)
      nb <-$ Bits(128)
      m2 = PKE_Enc(pk_A, (na_rec, nb, Bob))
    Bob -> Alice: m2
  round 3:
    Alice:
      x = PKE_Dec(sk_A, m2)
"#;
    let fake_var_model = lower_src(fake_stem_var);
    let alice_recv_fake_var = fake_var_model.roles[0].steps.iter().find_map(|s| match s {
        RoleStep::Recv { expect, .. } => Some(expect),
        _ => None,
    });
    assert_eq!(
        alice_recv_fake_var,
        Some(&RecvExpect::AencTuple {
            items: vec![
                RecvPatternItem::BindVar("na_rec".into()),
                RecvPatternItem::BindVar("nb".into()),
                RecvPatternItem::CheckPeer,
            ]
        })
    );

    // Sender freshly sampling its OWN `na` must NOT become `CheckVar("na")` for Alice.
    let same_name = r#"
level L1
protocol SameNameFresh
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      na <-$ Bits(128)
      m1 = PKE_Enc(pk_B, (na, Alice))
    Alice -> Bob: m1
  round 2:
    Bob:
      na <-$ Bits(128)
      m2 = PKE_Enc(pk_A, (na, Bob))
    Bob -> Alice: m2
  round 3:
    Alice:
      x = PKE_Dec(sk_A, m2)
"#;
    let same_model = lower_src(same_name);
    let alice_recv_same = same_model.roles[0].steps.iter().find_map(|s| match s {
        RoleStep::Recv { expect, .. } => Some(expect),
        _ => None,
    });
    assert_eq!(
        alice_recv_same,
        Some(&RecvExpect::AencTuple {
            items: vec![
                RecvPatternItem::BindVar("na".into()),
                RecvPatternItem::CheckPeer,
            ]
        })
    );

    // Tuple destructuring `(echoed, peer_id) = PKE_Dec(sk_B, m1)`
    let destruct = r#"
level L1
protocol TupleDestruct
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      na <-$ Bits(128)
      m1 = PKE_Enc(pk_B, (na, Alice))
    Alice -> Bob: m1
  round 2:
    Bob:
      (echoed, peer_id) = PKE_Dec(sk_B, m1)
      nb <-$ Bits(128)
      m2 = PKE_Enc(pk_A, (echoed, nb, Bob))
    Bob -> Alice: m2
  round 3:
    Alice:
      (n_check, resp_n, _) = PKE_Dec(sk_A, m2)
"#;
    let dmodel = lower_src(destruct);
    let d_alice_recv = dmodel.roles[0].steps.iter().find_map(|s| match s {
        RoleStep::Recv { expect, .. } => Some(expect),
        _ => None,
    });
    assert_eq!(
        d_alice_recv,
        Some(&RecvExpect::AencTuple {
            items: vec![
                RecvPatternItem::CheckVar("na".into()),
                RecvPatternItem::BindVar("nb".into()),
                RecvPatternItem::CheckPeer,
            ]
        })
    );
}

// =========================================================================
// 3. Structured ThreatMode (FAM-13, Opus:RT-1-3, gw5_09)
// =========================================================================

#[test]
fn b3a_fix3_gw5_09_structured_threat_parsing() {
    let gw5_09 = lower_file("specs/17-verified-reliability/oracles/fixtures/gw5/gw5_09_threat_label_passive.oven");
    assert_eq!(gw5_09.threat, ThreatModel::MaliciousActive);

    let passive_src = r#"
level L1
protocol SemiHonestProto
  threat semi-honest (PPT)
  parties: A, B
:
  round 1:
    A:
      n <-$ Bits(128)
    A -> B: n
"#;
    assert_eq!(lower_src(passive_src).threat, ThreatModel::PassiveSemiHonest);

    let passive_adv = passive_src.replace("semi-honest (PPT)", "passive adversary (PPT)");
    assert_eq!(lower_src(&passive_adv).threat, ThreatModel::PassiveSemiHonest);

    let mixed_quantum = passive_src.replace("semi-honest (PPT)", "semi-honest quantum (QPT)");
    assert_eq!(lower_src(&mixed_quantum).threat, ThreatModel::MaliciousActive);

    let contradictory = passive_src.replace("semi-honest (PPT)", "malicious semi-honest");
    assert_eq!(lower_src(&contradictory).threat, ThreatModel::MaliciousActive);
}

// =========================================================================
// 4. Additive diff & KeystreamUnique (FAM-11, gw5_06)
// =========================================================================

#[test]
fn b3a_fix4_gw5_06_dead_diff_and_keystream_additive() {
    let gw5_06 = lower_file("specs/17-verified-reliability/oracles/fixtures/gw5/gw5_06_dead_diff_suppresses.oven");
    let ids: BTreeSet<&str> = gw5_06.obligations.iter().map(|o| o.id()).collect();
    assert!(ids.contains("sec_a_na"), "got {ids:?}");
    assert!(ids.contains("sec_a_kp"), "got {ids:?}");
    assert!(ids.contains("Observational_equivalence"), "got {ids:?}");

    let ks_src = r#"
level L1
protocol KsAndAgree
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
      pn = 0
      ks = SHA256(pmk || pn)
      ct = msg xor ks
    Supplicant -> AP: (snonce, ct)
"#;
    let ks_model = lower_src(ks_src);
    assert!(
        ks_model
            .obligations
            .iter()
            .any(|o| matches!(o, SecurityObligation::KeystreamUnique { .. }))
    );
    assert!(
        ks_model
            .obligations
            .iter()
            .any(|o| matches!(o, SecurityObligation::InjectiveAgreement { .. }))
    );
}

// =========================================================================
// 5. Usage-based key/secret/PSK classification & is_dh_exp (FAM-14, gw5_10)
// =========================================================================

#[test]
fn b3a_fix5_gw5_10_psk_classification_and_leak_obligations() {
    let gw5_10 = lower_file("specs/17-verified-reliability/oracles/fixtures/gw5/gw5_10_psk_name_false_burnt.oven");
    assert!(gw5_10.shared_keys.contains(&"shared_key".to_string()));
    assert!(!gw5_10.public_msgs.contains(&"shared_key".to_string()));

    // Named-arg key position + protocol param + direct send of shared key
    let param_leak = r#"
level L1
protocol ParamKeyLeak(password: Bits(128))
  threat malicious static (1-of-2, PPT)
  parties: A, B
:
  round 1:
    A:
      m <-$ Bits(128)
      ct = senc(msg = m, key = password)
      t = HMAC_SHA256(key = master_secret, msg = m)
    A -> B: (ct, t, password)
"#;
    let model = lower_src(param_leak);
    assert!(model.shared_keys.contains(&"password".to_string()));
    assert!(model.shared_keys.contains(&"master_secret".to_string()));
    assert!(model.obligations.iter().any(|o| matches!(
        o,
        SecurityObligation::Secrecy { var, .. } if var == "password"
    )));
    assert!(!model.obligations.iter().any(|o| matches!(
        o,
        SecurityObligation::Secrecy { var, .. } if var == "master_secret"
    )));
}

#[test]
fn b3a_fix5_derived_key_secrecy_dh_agree_public_const_and_is_dh_exp() {
    let dh_src = r#"
level L1
protocol UnauthDH_CustomNames
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      a <-$ Z_q
      ga = g^a
    Alice -> Bob: ga
  round 2:
    Bob:
      b <-$ Z_q
      gb = g^b
      shared_b = H(ga^b)
    Bob -> Alice: gb
  round 3:
    Alice:
      shared_a = H(gb^a)
      k_ctx = "ctx"
      k_zero = 0
      pub_h = H("label")
      dk = HMAC(shared_a, "derive")
"#;
    let model = lower_src(dh_src);
    let sec_vars: BTreeSet<&str> = model
        .obligations
        .iter()
        .filter_map(|o| match o {
            SecurityObligation::Secrecy { var, .. } => Some(var.as_str()),
            _ => None,
        })
        .collect();
    assert!(sec_vars.contains("shared_a"), "got {sec_vars:?}");
    assert!(sec_vars.contains("shared_b"), "got {sec_vars:?}");
    assert!(sec_vars.contains("dk"), "got {sec_vars:?}");
    assert!(!sec_vars.contains("k_ctx"), "public const must not be secret: {sec_vars:?}");
    assert!(!sec_vars.contains("k_zero"), "public const must not be secret: {sec_vars:?}");
    assert!(!sec_vars.contains("pub_h"), "public hash must not be secret: {sec_vars:?}");
    assert!(!sec_vars.contains("ga"), "DH public share must not be secret: {sec_vars:?}");
    assert!(!sec_vars.contains("gb"), "DH public share must not be secret: {sec_vars:?}");
    assert!(!sec_vars.contains("a"), "DH exponent only used in Pow: {sec_vars:?}");
    assert!(!sec_vars.contains("b"), "DH exponent only used in Pow: {sec_vars:?}");

    assert!(model.obligations.iter().any(|o| matches!(
        o,
        SecurityObligation::InjectiveAgreement {
            commit_role,
            running_role,
            agree_vars,
            running_agree_vars,
            ..
        } if commit_role == "Alice"
            && running_role == "Bob"
            && agree_vars == &vec!["shared_a".to_string()]
            && running_agree_vars == &vec!["shared_b".to_string()]
    )));

    // DS:EXT-GW5-117: Z_q not used in exponent position OR directly leaked on wire
    let zq_non_dh = r#"
level L1
protocol ZqNonDh
  threat malicious static (1-of-2, PPT)
  parties: A, B
:
  round 1:
    A:
      unused_exp <-$ Z_q
      leaked_exp <-$ Z_q
      pub = g^leaked_exp
      m <-$ Bits(128)
      ct = senc(m, unused_exp)
    A -> B: (ct, pub, leaked_exp)
"#;
    let zm = lower_src(zq_non_dh);
    let nonces: Vec<(&str, bool)> = zm.roles[0]
        .steps
        .iter()
        .filter_map(|s| match s {
            RoleStep::FreshNonce { var, is_dh_exp } => Some((var.as_str(), *is_dh_exp)),
            _ => None,
        })
        .collect();
    assert!(nonces.contains(&("unused_exp", false)), "got {nonces:?}");
    assert!(nonces.contains(&("leaked_exp", false)), "got {nonces:?}");
    let z_sec: BTreeSet<&str> = zm
        .obligations
        .iter()
        .filter_map(|o| match o {
            SecurityObligation::Secrecy { var, .. } => Some(var.as_str()),
            _ => None,
        })
        .collect();
    assert!(z_sec.contains("unused_exp"), "got {z_sec:?}");
    assert!(z_sec.contains("leaked_exp"), "got {z_sec:?}");
}

// =========================================================================
// 6. User fn inlining, builtins, declassify, concat, modules, send-in-if
// =========================================================================

#[test]
fn b3a_fix6_gw5_11_user_fn_inlining_and_fail_closed() {
    let gw5_11 = lower_file("specs/17-verified-reliability/oracles/fixtures/gw5/gw5_11_user_fn_opaque_leak.oven");
    assert_eq!(gw5_11.fragment, SymbolicFragment::SharedSubterm);
    assert!(gw5_11.extra_functions.is_empty());
    let ct = gw5_11.roles[0].steps.iter().find_map(|s| match s {
        RoleStep::Bind { var, term } if var == "ct" => Some(term),
        _ => None,
    });
    assert_eq!(ct, Some(&SymTerm::Var("x".into())));

    // Constant-returning user fn
    let zero_src = r#"
level L1
fn zero(x: Bits(128)) -> Bits(128):
  return 0
protocol ZeroFn
  threat active adversary (PPT)
  parties: A, B
:
  round 1:
    A:
      x <-$ Bits(128)
      ct = zero(x)
    A -> B: ct
"#;
    let zm = lower_src(zero_src);
    assert!(zm.extra_functions.is_empty());
    let zct = zm.roles[0].steps.iter().find_map(|s| match s {
        RoleStep::Bind { var, term } if var == "ct" => Some(term),
        _ => None,
    });
    assert_eq!(zct, Some(&SymTerm::Const("c_0".into())));

    // Branching user fn -> fail closed Unsupported (never FuncApp)
    let branch_src = r#"
level L1
fn branchy(x: Bits(128)) -> Bits(128):
  if x == 0:
    return 0
  else:
    return x
protocol BranchFn
  threat active adversary (PPT)
  parties: A, B
:
  round 1:
    A:
      x <-$ Bits(128)
      ct = branchy(x)
    A -> B: ct
"#;
    let bm = lower_src(branch_src);
    assert!(matches!(bm.fragment, SymbolicFragment::Unsupported(_)));
    assert!(bm.extra_functions.is_empty());

    // Recursive user fn -> fail closed Unsupported
    let rec_src = r#"
level L1
fn rec(x: Bits(128)) -> Bits(128):
  return rec(x)
protocol RecFn
  threat active adversary (PPT)
  parties: A, B
:
  round 1:
    A:
      x <-$ Bits(128)
      ct = rec(x)
    A -> B: ct
"#;
    let rm = lower_src(rec_src);
    assert!(matches!(rm.fragment, SymbolicFragment::Unsupported(_)));
    assert!(rm.extra_functions.is_empty());
}

#[test]
fn b3a_fix6_xor_bytes_declassify_prelude_and_unknown_callables() {
    let xor_declass = r#"
level L1
protocol XorDeclass
  threat active adversary (PPT)
  parties: A, B
:
  round 1:
    A:
      x <-$ Bits(128)
      y <-$ Bits(128)
      z = xor_bytes(x, y)
      output declassify(x)
    A -> B: z
"#;
    let xm = lower_src(xor_declass);
    assert_eq!(xm.fragment, SymbolicFragment::TamarinOnlyXorOrPairing);
    assert!(xm.has_xor);
    let z = xm.roles[0].steps.iter().find_map(|s| match s {
        RoleStep::Bind { var, term } if var == "z" => Some(term),
        _ => None,
    });
    assert_eq!(
        z,
        Some(&SymTerm::Xor {
            lhs: Box::new(SymTerm::Var("x".into())),
            rhs: Box::new(SymTerm::Var("y".into())),
        })
    );
    assert!(xm.roles[0].steps.iter().any(|s| matches!(
        s,
        RoleStep::Send { msg, .. } if msg == &SymTerm::Var("x".into())
    )));

    // Prelude non-injective builtins and unknown callables must fail closed.
    for call in [
        "len(x)",
        "str(x)",
        "int(x)",
        "bytes(x)",
        "hex(x)",
        "slice(x, 0, 1)",
        "repr(x)",
        "format(x)",
        "parse_int(x)",
        "opaque_unknown(x)",
    ] {
        let src = format!(
            r#"
level L1
protocol RejectCall
  threat active adversary (PPT)
  parties: A, B
:
  round 1:
    A:
      x <-$ Bits(128)
      y = {call}
    A -> B: y
"#
        );
        let m = lower_src(&src);
        assert!(
            matches!(m.fragment, SymbolicFragment::Unsupported(_)),
            "{call} must be Unsupported, got {:?}",
            m.fragment
        );
        assert!(m.extra_functions.is_empty(), "{call} leaked into extra_functions");
    }
}

#[test]
fn b3a_fix6_unframed_concat_modules_and_send_in_if() {
    let framed = r#"
level L1
protocol FramedConcat
  threat active adversary (PPT)
  parties: A, B
:
  round 1:
    A:
      n1 <-$ Bits(128)
      n2 <-$ Bits(128)
      h = H(n1 || n2)
    A -> B: h
"#;
    assert!(!lower_src(framed).has_unframed_concat);

    let unframed = r#"
level L1
protocol UnframedConcat
  threat active adversary (PPT)
  parties: A, B
:
  round 1:
    A:
      n1 <-$ Bits(128)
      h = H("hdr" || n1)
    A -> B: h
"#;
    assert!(lower_src(unframed).has_unframed_concat);

    let nested = r#"
level L1
module Outer:
  fn id(v: Bits(128)) -> Bits(128):
    return v
  protocol InnerProto
    threat active adversary (PPT)
    parties: A, B
  :
    round 1:
      A:
        x <-$ Bits(128)
        y = id(x)
      A -> B: y
"#;
    let ast = proofoven_syntax::parse(nested).expect("parse nested");
    let ir = proofoven_ir::lower_and_check(ast.clone()).ir;
    let m1 = lower_to_symbolic_model(&ast, &ir).expect("lower first nested");
    let m2 = lower_named_protocol(&ast, &ir, "InnerProto").expect("lower named nested");
    assert_eq!(m1.name, "InnerProto");
    assert_eq!(m2.name, "InnerProto");
    assert_eq!(m1.fragment, SymbolicFragment::SharedSubterm);
    assert!(m1.extra_functions.is_empty());

    let send_in_if = r#"
level L1
protocol SendInIf
  threat active adversary (PPT)
  parties: A, B
:
  round 1:
    A:
      x <-$ Z_q
      y = g^x
      if y == y:
        send x to B
"#;
    let sm = lower_src(send_in_if);
    assert!(matches!(sm.fragment, SymbolicFragment::Unsupported(_)));
    let x_is_dh = sm.roles[0].steps.iter().find_map(|s| match s {
        RoleStep::FreshNonce { var, is_dh_exp } if var == "x" => Some(*is_dh_exp),
        _ => None,
    });
    assert_eq!(x_is_dh, Some(false), "send(x) inside `if` must clear is_dh_exp");
}

// =========================================================================
// 7. Read-only corpus sanity (G05, G07, G11, C13)
// =========================================================================

#[test]
fn b3a_corpus_sanity_g05_g07_g11_c13() {
    let g05 = lower_file("specs/17-verified-reliability/corpus/G_literature/G05_nslpk_fixed_standing.oven");
    assert_eq!(g05.fragment, SymbolicFragment::SharedSubterm);
    assert_eq!(g05.threat, ThreatModel::MaliciousActive);
    let g05_ids: BTreeSet<&str> = g05.obligations.iter().map(|o| o.id()).collect();
    assert!(g05_ids.contains("sec_alice_na"));
    assert!(g05_ids.contains("sec_bob_nb"));
    assert!(g05_ids.contains("inj_agree_bob"));
    assert!(g05_ids.contains("inj_agree_alice"));
    let g05_alice_recv = g05.roles[0].steps.iter().find_map(|s| match s {
        RoleStep::Recv { expect, .. } => Some(expect),
        _ => None,
    });
    assert_eq!(
        g05_alice_recv,
        Some(&RecvExpect::AencTuple {
            items: vec![
                RecvPatternItem::CheckVar("na".into()),
                RecvPatternItem::BindVar("nb".into()),
                RecvPatternItem::CheckPeer,
            ]
        })
    );

    let g07 = lower_file("specs/17-verified-reliability/corpus/G_literature/G07_nspk_lowe_attack.oven");
    assert_eq!(g07.fragment, SymbolicFragment::SharedSubterm);
    assert_eq!(g07.threat, ThreatModel::MaliciousActive);
    let g07_init_recv = g07.roles[0].steps.iter().find_map(|s| match s {
        RoleStep::Recv { expect, .. } => Some(expect),
        _ => None,
    });
    assert_eq!(
        g07_init_recv,
        Some(&RecvExpect::AencTuple {
            items: vec![
                RecvPatternItem::CheckVar("n_i".into()),
                RecvPatternItem::BindVar("n_r".into()),
            ]
        })
    );

    let g11 = lower_file("specs/17-verified-reliability/corpus/G_literature/G11_krack_wpa2_nonce_reset.oven");
    assert_eq!(g11.fragment, SymbolicFragment::TamarinOnlyXorOrPairing);
    assert!(g11.shared_keys.contains(&"pmk".to_string()));
    assert!(g11.obligations.iter().any(|o| matches!(o, SecurityObligation::KeystreamUnique { .. })));
    assert!(g11.obligations.iter().any(|o| matches!(o, SecurityObligation::InjectiveAgreement { .. })));
    let g11_sec: BTreeSet<&str> = g11
        .obligations
        .iter()
        .filter_map(|o| match o {
            SecurityObligation::Secrecy { var, .. } => Some(var.as_str()),
            _ => None,
        })
        .collect();
    assert!(g11_sec.contains("ptk"), "got {g11_sec:?}");
    assert!(g11_sec.contains("ptk_ap"), "got {g11_sec:?}");
    assert!(!g11_sec.contains("mic2"), "wire MAC must not be marked secret: {g11_sec:?}");
    assert!(!g11_sec.contains("mic3"), "wire MAC must not be marked secret: {g11_sec:?}");

    let c13 = lower_file("specs/17-verified-reliability/corpus/C_structural/C13_missing_replay_guard.oven");
    assert_eq!(c13.fragment, SymbolicFragment::SharedSubterm);
    assert!(c13.shared_keys.contains(&"k_bs".to_string()));
    assert!(c13.session_keys.contains(&"k_ab".to_string()));
    let c13_bob_recv = c13.roles[1].steps.iter().find_map(|s| match s {
        RoleStep::Recv { expect, .. } => Some(expect),
        _ => None,
    });
    assert_eq!(
        c13_bob_recv,
        Some(&RecvExpect::PlainTuple {
            items: vec![
                RecvPatternItem::BindVar("k_ab".into()),
                RecvPatternItem::BindPeer,
                RecvPatternItem::BindVar("ticket".into()),
            ]
        })
    );
}

// =========================================================================
// 8. Batch 3 independent review remediations (M2, M3, M7, M8, M10)
// =========================================================================

#[test]
fn b3r3_m2_sanitize_ident_proverif_internals() {
    let internals = [
        ("self_h", "ov_k_self_h"),
        ("peer_h", "ov_k_peer_h"),
        ("sk_self", "ov_k_sk_self"),
        ("pk_peer", "ov_k_pk_peer"),
        ("dishI", "ov_k_dishI"),
        ("skI", "ov_k_skI"),
        ("g2b", "ov_k_g2b"),
        ("pkTable", "ov_k_pkTable"),
    ];
    for (raw, expected) in internals {
        assert_eq!(
            sanitize_ident(raw).unwrap_or_else(|e| panic!("failed {raw}: {e}")),
            expected,
            "unexpected sanitization for ProVerif internal `{raw}`"
        );
    }
}

#[test]
fn b3r3_m3_reassignment_clears_stale_state_and_bits_requires_literal() {
    // Reassigning a fixed-width Bits(128) sample to an attacker variable-length value
    // must clear `fixed_width_by_role` so `x || y` flags `has_unframed_concat`.
    let reassign_fw = r#"
level L1
protocol ReassignFw
  threat malicious static (1-of-2, PPT)
  parties: A, B
:
  round 1:
    A:
      x <-$ Bits(128)
      x = attacker_varlen
      m = x || y
    A -> B: m
"#;
    assert!(
        lower_src(reassign_fw).has_unframed_concat,
        "reassigning Bits(128) variable must clear fixed-width tracking"
    );

    // Tuple destructuring reassignment must also clear `fixed_width_by_role`.
    let tuple_reassign_fw = r#"
level L1
protocol TupleReassignFw
  threat malicious static (1-of-2, PPT)
  parties: A, B
:
  round 1:
    A:
      x <-$ Bits(128)
      (x, z) = (attacker_varlen, y)
      m = x || y
    A -> B: m
"#;
    assert!(
        lower_src(tuple_reassign_fw).has_unframed_concat,
        "tuple reassignment must clear fixed-width tracking"
    );

    // Non-literal `Bits(n)` must NOT be treated as fixed-width.
    let non_lit_bits = r#"
level L1
protocol NonLitBits
  threat malicious static (1-of-2, PPT)
  parties: A, B
:
  round 1:
    A:
      x <-$ Bits(n)
      m = x || y
    A -> B: m
"#;
    assert!(
        lower_src(non_lit_bits).has_unframed_concat,
        "non-literal Bits(n) must not be treated as fixed-width"
    );

    // Reassigning a `PKE_Dec`-bound variable must clear its `adec_alias`.
    let clear_adec = r#"
level L1
protocol ClearAdecAlias
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      na <-$ Bits(128)
      m1 = PKE_Enc(pk_B, (na, Alice))
    Alice -> Bob: m1
  round 2:
    Bob:
      echoed = PKE_Dec(sk_B, m1)
      echoed = attacker_varlen
      output echoed
"#;
    let model = lower_src(clear_adec);
    let bob_out = model.roles[1].steps.iter().find_map(|s| match s {
        RoleStep::Output { term } => Some(term),
        _ => None,
    });
    assert_eq!(
        bob_out,
        Some(&SymTerm::Var("echoed".into())),
        "reassigned PKE_Dec variable must not keep stale adec_alias"
    );
}

#[test]
fn b3r3_m7_user_fn_total_expansion_budget() {
    let src = r#"
level L1
fn f5(x: Bits(128)) -> Bits(128):
  return x
fn f4(x: Bits(128)) -> Bits(128):
  return (f5(x), f5(x), f5(x), f5(x))
fn f3(x: Bits(128)) -> Bits(128):
  return (f4(x), f4(x), f4(x), f4(x))
fn f2(x: Bits(128)) -> Bits(128):
  return (f3(x), f3(x), f3(x), f3(x))
fn f1(x: Bits(128)) -> Bits(128):
  return (f2(x), f2(x), f2(x), f2(x))
fn f0(x: Bits(128)) -> Bits(128):
  return (f1(x), f1(x), f1(x), f1(x))
protocol ExpBudget
  threat active adversary (PPT)
  parties: A, B
:
  round 1:
    A:
      x <-$ Bits(128)
      y = f0(x)
    A -> B: y
"#;
    let model = lower_src(src);
    match &model.fragment {
        SymbolicFragment::Unsupported(msg) => {
            assert!(
                msg.contains("budget"),
                "expected expansion budget message, got: {msg}"
            );
        }
        other => panic!("expected Unsupported on exponential user fn chain, got {other:?}"),
    }
    assert!(model.extra_functions.is_empty());
}

#[test]
fn b3r3_m8_nested_containers_and_lexical_fn_scope() {
    let src = r#"
level L1
module ModOuter:
  fn mod_helper(v: Bits(128)) -> Bits(128):
    return v
  protocol ModProto
    threat active adversary (PPT)
    parties: A, B
  :
    round 1:
      A:
        x <-$ Bits(128)
        y = mod_helper(x)
      A -> B: y

impl DummyScheme for Int:
  fn impl_helper(v: Bits(128)) -> Bits(128):
    return v
  protocol ImplProto
    threat active adversary (PPT)
    parties: A, B
  :
    round 1:
      A:
        x <-$ Bits(128)
        y = impl_helper(x)
      A -> B: y

impl OtherScheme for Int:
  protocol LeakCheckProto
    threat active adversary (PPT)
    parties: A, B
  :
    round 1:
      A:
        x <-$ Bits(128)
        y = mod_helper(x)
      A -> B: y
"#;
    let ast = proofoven_syntax::parse(src).expect("parse nested containers");
    let ir = proofoven_ir::lower_and_check(ast.clone()).ir;

    let mod_model = lower_named_protocol(&ast, &ir, "ModProto").expect("lower ModProto");
    assert_eq!(mod_model.fragment, SymbolicFragment::SharedSubterm);
    assert!(mod_model.extra_functions.is_empty());

    let impl_model = lower_named_protocol(&ast, &ir, "ImplProto").expect("lower ImplProto");
    assert_eq!(impl_model.fragment, SymbolicFragment::SharedSubterm);
    assert!(impl_model.extra_functions.is_empty());

    let leak_model =
        lower_named_protocol(&ast, &ir, "LeakCheckProto").expect("lower LeakCheckProto");
    assert!(
        matches!(leak_model.fragment, SymbolicFragment::Unsupported(_)),
        "sibling container fn must not leak out of lexical scope, got {:?}",
        leak_model.fragment
    );
}

#[test]
fn b3r3_m10_inline_tuple_send_destructuring() {
    let aenc_src = r#"
level L1
protocol InlineTupleSend
  threat malicious static (1-of-2, PPT)
  parties: A, B
:
  round 1:
    A:
      na <-$ Bits(128)
    A -> B: PKE_Enc(pk_B, (A, na))
  round 2:
    B:
      (sender, na_r) = PKE_Dec(sk_B, in_msg_0)
      output sender
"#;
    let model = lower_src(aenc_src);
    assert!(
        !model.public_msgs.contains(&"in_msg_0".to_string()),
        "synthetic wire var in_msg_0 must not become public_msg: {:?}",
        model.public_msgs
    );
    let bob_out = model.roles[1].steps.iter().find_map(|s| match s {
        RoleStep::Output { term } => Some(term),
        _ => None,
    });
    assert_eq!(bob_out, Some(&SymTerm::PartyId("A".into())));

    let sdec_src = r#"
level L1
protocol InlineTupleSdec
  threat malicious static (1-of-2, PPT)
  parties: A, B
:
  round 1:
    A:
      na <-$ Bits(128)
    A -> B: senc((A, na), k_ab)
  round 2:
    B:
      (sender, na_r) = sdec(in_msg_0, k_ab)
      output sender
"#;
    let sdec_model = lower_src(sdec_src);
    assert!(!sdec_model.public_msgs.contains(&"in_msg_0".to_string()));
    let sdec_sender = sdec_model.roles[1].steps.iter().find_map(|s| match s {
        RoleStep::Bind { var, term } if var == "sender" => Some(term),
        _ => None,
    });
    assert_eq!(sdec_sender, Some(&SymTerm::PartyId("A".into())));
}

#[test]
fn b3r3_m10_reserved_wire_var_no_double_sanitize_and_m3_recv_clears_state() {
    // 1. Sending reserved keyword wire variable `c` must stay `ov_k_c` (never `ov_u_ov_k_c`)
    //    across `Recv` and `PKE_Dec` tuple destructuring.
    let src_reserved = r#"
level L1
protocol ReservedWireVar
  threat malicious static (1-of-2, PPT)
  parties: A, B
:
  round 1:
    A:
      na <-$ Bits(128)
      c = PKE_Enc(pk_B, (na, A))
    A -> B: c
  round 2:
    B:
      (na_r, id_a) = PKE_Dec(sk_B, c)
      output id_a
"#;
    let m1 = lower_src(src_reserved);
    let recv_var = m1.roles[1].steps.iter().find_map(|s| match s {
        RoleStep::Recv { msg_var, .. } => Some(msg_var.as_str()),
        _ => None,
    });
    assert_eq!(recv_var, Some("ov_k_c"), "must not double-sanitize wire var `c`");
    let bob_out = m1.roles[1].steps.iter().find_map(|s| match s {
        RoleStep::Output { term } => Some(term),
        _ => None,
    });
    assert_eq!(bob_out, Some(&SymTerm::PartyId("A".into())));

    // 2. Receiving a fresh `RawVar` into `m` after binding `m = SHA256(x)` must clear
    //    stale `fixed_width_by_role` so a subsequent `m || y` sets `has_unframed_concat`.
    let src_recv_clear = r#"
level L1
protocol RecvClearsFixedWidth
  threat malicious static (1-of-2, PPT)
  parties: A, B
:
  round 1:
    A:
      x <-$ Bits(128)
      m = SHA256(x)
    B -> A: m
  round 2:
    A:
      y <-$ Bits(128)
      z = m || y
      output z
"#;
    let m2 = lower_src(src_recv_clear);
    assert!(
        m2.has_unframed_concat,
        "Recv overwriting `m` must clear stale fixed-width metadata"
    );
}

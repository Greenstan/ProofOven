#![forbid(unsafe_code)]

use proofoven_cryptanalysis::symbolic_msr::{
    analyze_ir_symbolic, lower_ir_to_msr_models, verify_msr_protocol, MsrBudget, MsrFact,
    MsrInitialState, MsrRule, MsrVerdict, Term, TraceProperty,
};
use proofoven_ir::lower_and_check;
use proofoven_syntax::parse;

fn run_symbolic(src: &str) -> proofoven_cryptanalysis::symbolic_msr::SymbolicProtocolReport {
    let ast = parse(src).expect("parse .oven source");
    let ir = lower_and_check(ast).ir;
    let mut reports = analyze_ir_symbolic(&ir, &MsrBudget::default());
    assert_eq!(reports.len(), 1, "expected exactly 1 protocol report");
    reports.remove(0)
}

fn first_out_term(src: &str) -> Term {
    let ast = parse(src).expect("parse .oven source");
    let ir = lower_and_check(ast).ir;
    let models = lower_ir_to_msr_models(&ir);
    assert_eq!(models.len(), 1);
    models[0]
        .rules
        .iter()
        .flat_map(|r| r.conclusions.iter())
        .find_map(|f| match f {
            MsrFact::Out(t) => Some(t.clone()),
            _ => None,
        })
        .expect("expected Out fact")
}

// ============================================================================
// 1. Qwen3.8:EXT-GW5-14 — Shared named-arg resolution + fail-closed on Err
// ============================================================================

#[test]
fn ext_gw5_14_named_arg_resolution_and_fail_closed() {
    let canonical = r#"
level L1
protocol NamedCanonical:
  parties: Alice, Bob
  round 1:
    Alice:
      k <-$ Bits(128)
      ct = AES128.encrypt(key = c0, pt = k)
    Alice -> Bob: ct
"#;
    let reordered = r#"
level L1
protocol NamedReordered:
  parties: Alice, Bob
  round 1:
    Alice:
      k <-$ Bits(128)
      ct = AES128.encrypt(pt = k, key = c0)
    Alice -> Bob: ct
"#;
    let senc_pos = r#"
level L1
protocol SencPos:
  parties: Alice, Bob
  round 1:
    Alice:
      secret <-$ Bits(128)
      ct = senc(secret, c0)
    Alice -> Bob: ct
"#;
    let senc_named_rev = r#"
level L1
protocol SencNamedRev:
  parties: Alice, Bob
  round 1:
    Alice:
      secret <-$ Bits(128)
      ct = senc(key = c0, msg = secret)
    Alice -> Bob: ct
"#;

    assert_eq!(first_out_term(canonical), first_out_term(reordered));
    assert_eq!(first_out_term(senc_pos), first_out_term(senc_named_rev));

    for (label, src) in [
        ("canonical", canonical),
        ("reordered", reordered),
        ("senc_pos", senc_pos),
        ("senc_named_rev", senc_named_rev),
    ] {
        let rep = run_symbolic(src);
        assert!(
            matches!(rep.overall_verdict, MsrVerdict::AttackFound { .. }),
            "{label} must detect secret encrypted under public key: {:?}",
            rep.overall_verdict
        );
    }

    let invalid_named = r#"
level L1
protocol InvalidNamed:
  parties: Alice, Bob
  round 1:
    Alice:
      k <-$ Bits(128)
      ct = AES128.encrypt(bogus = k, key = c0)
    Alice -> Bob: ct
"#;
    let dup_named = r#"
level L1
protocol DupNamed:
  parties: Alice, Bob
  round 1:
    Alice:
      k <-$ Bits(128)
      ct = senc(key = c0, key = k)
    Alice -> Bob: ct
"#;
    let ast = parse(invalid_named).expect("parse");
    let ir = lower_and_check(ast).ir;
    let models = lower_ir_to_msr_models(&ir);
    assert!(
        models[0].lowering_incomplete,
        "invalid_named must set lowering_incomplete"
    );
    let rep = run_symbolic(invalid_named);
    assert!(
        matches!(rep.overall_verdict, MsrVerdict::BudgetExhausted { .. }),
        "invalid_named must fail closed as BudgetExhausted (never Verified): {:?}",
        rep.overall_verdict
    );
    assert!(
        parse(dup_named).is_err(),
        "dup_named must fail closed at parse time"
    );
}

// ============================================================================
// 2. DS:EXT-GW5-10 — 4-arg AEAD KDF parity with hmac(k, (n, ad))
// ============================================================================

#[test]
fn ext_gw5_10_four_arg_aead_hmac_kdf_parity() {
    let leak_src = r#"
level L1
protocol SymHmacAead:
  round 1:
    Alice:
      k <-$ Bits(128)
      n <-$ Bits(128)
      secret_msg <-$ Bits(128)
      ct = encrypt(k, n, ad, secret_msg)
      tag = hmac(k, (n, ad))
    Alice -> Bob: (ct, tag)
"#;
    let rep_leak = run_symbolic(leak_src);
    assert!(
        matches!(rep_leak.overall_verdict, MsrVerdict::AttackFound { .. }),
        "publishing hmac(k, (n, ad)) matching 4-arg AEAD derived key must be AttackFound: {:?}",
        rep_leak.overall_verdict
    );

    // Control: mismatched AAD tag must not expose the AEAD encryption key.
    let safe_src = r#"
level L1
protocol SymHmacAeadSafe:
  round 1:
    Alice:
      k <-$ Bits(128)
      n <-$ Bits(128)
      secret_msg <-$ Bits(128)
      ct = encrypt(k, n, ad1, secret_msg)
      tag = hmac(k, (n, ad2))
    Alice -> Bob: (ct, tag)
"#;
    let rep_safe = run_symbolic(safe_src);
    assert!(
        matches!(rep_safe.overall_verdict, MsrVerdict::Verified { .. }),
        "mismatched AAD tag must remain Verified: {:?}",
        rep_safe.overall_verdict
    );

    // Verify canonical 4-arg derived key shape across encrypt, senc, and AEAD_Enc.
    let shapes_src = r#"
level L1
protocol AeadShapes:
  round 1:
    Alice:
      k <-$ Bits(128)
      c1 = encrypt(k, n1, ad1, m1)
      c2 = senc(k, n1, ad1, m1)
      c3 = AEAD_Enc(k, n1, ad1, m1)
      t1 = hmac(k, (n1, ad1))
    Alice -> Bob: (c1, c2, c3, t1)
"#;
    let out = first_out_term(shapes_src);
    let mut parts = Vec::new();
    let mut cur = &out;
    while let Term::Pair(a, b) = cur {
        parts.push(a.as_ref());
        cur = b.as_ref();
    }
    parts.push(cur);
    assert_eq!(parts.len(), 4);
    assert_eq!(parts[0], parts[1]);
    assert_eq!(parts[1], parts[2]);
    let expected_key = Term::kdf(vec![
        Term::var("k"),
        Term::pair(Term::pub_const("n1"), Term::pub_const("ad1")),
    ]);
    assert_eq!(parts[3], &expected_key);
    assert_eq!(
        parts[0],
        &Term::senc(Term::pub_const("m1"), expected_key)
    );
}

// ============================================================================
// 3. DS:EXT-GW5-13 — synthesize_rec depth cutoff fails closed
// ============================================================================

#[test]
fn ext_gw5_13_synthesis_depth_cutoff_fails_closed() {
    let make_deep = |pairs: usize| -> Term {
        let mut t = Term::var("x");
        for i in (0..pairs).rev() {
            t = Term::pair(Term::pub_const(format!("c{i}")), t);
        }
        t
    };

    let props = vec![TraceProperty::Secrecy {
        label: "Secret".to_string(),
        allow_compromise_before_heal: false,
    }];
    let init = MsrInitialState {
        linear_facts: vec![MsrFact::linear("Step", vec![Term::pub_const("0")])],
        persist_facts: vec![],
        initial_knowledge: vec![Term::pub_const("sec")],
    };

    for pairs in [4usize, 5] {
        let rules = vec![MsrRule::new(
            "leak",
            vec![
                MsrFact::linear("Step", vec![Term::pub_const("0")]),
                MsrFact::inp(make_deep(pairs)),
            ],
            vec![MsrFact::action("Secret", vec![Term::pub_const("sec")])],
            vec![MsrFact::out(Term::pub_const("sec"))],
        )];
        let v = verify_msr_protocol(&init, &rules, &props, &MsrBudget::default());
        assert!(
            matches!(v, MsrVerdict::AttackFound { .. }),
            "pairs={pairs} should find AttackFound, got {v:?}"
        );
    }

    for pairs in [6usize, 7, 8] {
        let rules = vec![MsrRule::new(
            "leak",
            vec![
                MsrFact::linear("Step", vec![Term::pub_const("0")]),
                MsrFact::inp(make_deep(pairs)),
            ],
            vec![MsrFact::action("Secret", vec![Term::pub_const("sec")])],
            vec![MsrFact::out(Term::pub_const("sec"))],
        )];
        let v = verify_msr_protocol(&init, &rules, &props, &MsrBudget::default());
        assert!(
            matches!(v, MsrVerdict::BudgetExhausted { .. }),
            "pairs={pairs} hitting synthesis depth cap must fail closed as BudgetExhausted (never Verified), got {v:?}"
        );
    }
}

// ============================================================================
// 4. DS:EXT-GW5-52 + Kimi:RT-1-9 — Bare-sent secrets & no vacuous Verified
// ============================================================================

#[test]
fn ext_gw5_52_and_rt_1_9_bare_secrets_and_no_vacuous_verified() {
    let leak_plain = r#"
level L1
protocol LeakPlain:
  parties: A, B
  round 1:
    A:
      sk <-$ Bits(128)
    A -> B: sk
"#;
    let leak_sk_prefix = r#"
level L1
protocol LeakSkPrefix:
  parties: Alice, Bob
  round 1:
    Alice:
      sk_device <-$ Bits(128)
    Alice -> Bob: sk_device
"#;
    let leak_k_prefix = r#"
level L1
protocol LeakKPrefix:
  parties: Alice, Bob
  round 1:
    Alice:
      k_master <-$ Bits(128)
    Alice -> Bob: k_master
"#;
    let leak_arbitrary = r#"
level L1
protocol LeakArbitrary:
  parties: A, B
  round 1:
    A:
      foo_val <-$ Bits(128)
    A -> B: foo_val
"#;

    for (label, src) in [
        ("leak_plain", leak_plain),
        ("leak_sk_prefix", leak_sk_prefix),
        ("leak_k_prefix", leak_k_prefix),
        ("leak_arbitrary", leak_arbitrary),
    ] {
        let rep = run_symbolic(src);
        assert!(
            matches!(rep.overall_verdict, MsrVerdict::AttackFound { .. }),
            "{label} sent bare in clear must be AttackFound: {:?}",
            rep.overall_verdict
        );
    }

    // No security obligations emitted -> must NOT return vacuous Verified.
    let no_secret_proto = r#"
level L1
protocol NoSecretProto:
  parties: Alice, Bob
  round 1:
    Alice:
      x = 1
    Alice -> Bob: x
"#;
    let ast = parse(no_secret_proto).expect("parse");
    let ir = lower_and_check(ast).ir;
    let models = lower_ir_to_msr_models(&ir);
    assert!(
        models[0].lowering_incomplete,
        "protocol emitting no security obligations must set lowering_incomplete"
    );
    let rep_vac = run_symbolic(no_secret_proto);
    assert!(
        !matches!(rep_vac.overall_verdict, MsrVerdict::Verified { .. }),
        "vacuous protocol must never return Verified: {:?}",
        rep_vac.overall_verdict
    );
    assert!(
        rep_vac
            .property_results
            .iter()
            .all(|(_, v)| !matches!(v, MsrVerdict::Verified { .. })),
        "no property result may be vacuous Verified: {:?}",
        rep_vac.property_results
    );

    // Direct verify_msr_protocol check: Secrecy("Secret") with no emitting rule fails closed.
    let v_vac = verify_msr_protocol(
        &MsrInitialState::default(),
        &[],
        &[TraceProperty::Secrecy {
            label: "Secret".to_string(),
            allow_compromise_before_heal: false,
        }],
        &MsrBudget::default(),
    );
    assert!(
        matches!(v_vac, MsrVerdict::BudgetExhausted { .. }),
        "direct verify_msr_protocol with unreachable Secret label must fail closed: {v_vac:?}"
    );
}

// ============================================================================
// 5. DS:EXT-GW5-73 — Control-flow soundness (if / verify / abort / match)
// ============================================================================

#[test]
fn ext_gw5_73_control_flow_if_and_verify_soundness() {
    let if_true_leak = r#"
level L1
protocol NativeIfLeak
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      secret <-$ Bits(128)
      if 1 == 1:
        send secret to Bob
"#;
    assert!(
        matches!(
            run_symbolic(if_true_leak).overall_verdict,
            MsrVerdict::AttackFound { .. }
        ),
        "if 1 == 1 send secret must be AttackFound"
    );

    let if_false_safe = r#"
level L1
protocol NativeIfFalseSafe
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      secret <-$ Bits(128)
      if 1 == 0:
        send secret to Bob
"#;
    assert!(
        matches!(
            run_symbolic(if_false_safe).overall_verdict,
            MsrVerdict::Verified { .. }
        ),
        "if 1 == 0 send secret is unreachable and must be Verified"
    );

    let verify_false_abort = r#"
level L1
protocol NativeUnreachableSend
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      secret <-$ Bits(128)
      verify 1 == 0 else abort("never")
      send secret to Bob
"#;
    assert!(
        matches!(
            run_symbolic(verify_false_abort).overall_verdict,
            MsrVerdict::Verified { .. }
        ),
        "verify 1 == 0 else abort must make trailing send unreachable (Verified)"
    );

    let verify_false_arrow = r#"
level L1
protocol NativeUnreachableArrow
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      secret <-$ Bits(128)
      verify 1 == 0 else abort("never")
    Alice -> Bob: secret
"#;
    assert!(
        matches!(
            run_symbolic(verify_false_arrow).overall_verdict,
            MsrVerdict::Verified { .. }
        ),
        "verify 1 == 0 else abort must skip outgoing send arrow"
    );

    let verify_true_leak = r#"
level L1
protocol NativeVerifyTrueLeak
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      secret <-$ Bits(128)
      verify 1 == 1 else abort("ok")
      send secret to Bob
"#;
    assert!(
        matches!(
            run_symbolic(verify_true_leak).overall_verdict,
            MsrVerdict::AttackFound { .. }
        ),
        "verify 1 == 1 must allow trailing send and detect AttackFound"
    );

    let runtime_if = r#"
level L1
protocol RuntimeIf
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      secret <-$ Bits(128)
      if x == y:
        send secret to Bob
"#;
    let runtime_verify = r#"
level L1
protocol RuntimeVerify
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      secret <-$ Bits(128)
      verify tag == expected else abort("bad")
      send secret to Bob
"#;
    for (label, src) in [("runtime_if", runtime_if), ("runtime_verify", runtime_verify)] {
        let rep = run_symbolic(src);
        assert!(
            matches!(rep.overall_verdict, MsrVerdict::BudgetExhausted { .. }),
            "{label} must fail closed as BudgetExhausted: {:?}",
            rep.overall_verdict
        );
    }
}

// ============================================================================
// 6. DS:EXT-GW5-217 — Sign(sk, msg) parameter order
// ============================================================================

#[test]
fn ext_gw5_217_sign_arg_order_and_key_slot() {
    let signed_secret = r#"
level L1
protocol SignedSecret
  threat active adversary (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      secret <-$ Bits(128)
      s = Sign(0, secret)
    Alice -> Bob: s
"#;
    assert!(
        matches!(
            run_symbolic(signed_secret).overall_verdict,
            MsrVerdict::AttackFound { .. }
        ),
        "Sign(0, secret) places secret in message slot and must be AttackFound"
    );

    let safe_sig = r#"
level L1
protocol SafeSig
  threat active adversary (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      sk <-$ Bits(128)
      s = Sign(sk, 0)
    Alice -> Bob: s
"#;
    assert!(
        matches!(
            run_symbolic(safe_sig).overall_verdict,
            MsrVerdict::Verified { .. }
        ),
        "Sign(sk, 0) must keep signing key sk secret (Verified)"
    );

    let named_order = r#"
level L1
protocol NamedSignOrder:
  parties: Alice, Bob
  round 1:
    Alice:
      secret <-$ Bits(128)
      s = Sign(msg = secret, sk = 0)
    Alice -> Bob: s
"#;
    assert!(
        matches!(
            run_symbolic(named_order).overall_verdict,
            MsrVerdict::AttackFound { .. }
        ),
        "named Sign(msg = secret, sk = 0) must match Sign(0, secret)"
    );

    let sig_reduce_src = r#"
level L1
protocol SigReduce:
  parties: Alice, Bob
  round 1:
    Alice:
      sk <-$ Bits(128)
      s = Sign(sk, hello)
      opened = open_sig(s, pk(sk))
      ok = VerifySig(pk(sk), hello, s)
    Alice -> Bob: (opened, ok)
"#;
    let out = first_out_term(sig_reduce_src);
    assert_eq!(
        out,
        Term::pair(Term::pub_const("hello"), Term::pub_const("true"))
    );
}

// ============================================================================
// 7. Kimi:RT-1-10 — Derivation fuel=12 cutoff fails closed on H^13(s)
// ============================================================================

#[test]
fn rt_1_10_derivation_fuel_cutoff_fails_closed() {
    let s = Term::fresh("s", 0);
    let mut h12 = s.clone();
    for _ in 0..12 {
        h12 = Term::hash(h12);
    }
    let h13 = Term::hash(h12.clone());

    let props = vec![TraceProperty::Secrecy {
        label: "Secret".to_string(),
        allow_compromise_before_heal: false,
    }];
    let init = MsrInitialState {
        linear_facts: vec![MsrFact::linear("Start", vec![])],
        persist_facts: vec![],
        initial_knowledge: vec![s],
    };

    let v12 = verify_msr_protocol(
        &init,
        &[MsrRule::new(
            "emit12",
            vec![MsrFact::linear("Start", vec![])],
            vec![MsrFact::action("Secret", vec![h12])],
            vec![],
        )],
        &props,
        &MsrBudget::default(),
    );
    assert!(
        matches!(v12, MsrVerdict::AttackFound { .. }),
        "H^12(s) with s in knowledge must be AttackFound, got {v12:?}"
    );

    let v13 = verify_msr_protocol(
        &init,
        &[MsrRule::new(
            "emit13",
            vec![MsrFact::linear("Start", vec![])],
            vec![MsrFact::action("Secret", vec![h13])],
            vec![],
        )],
        &props,
        &MsrBudget::default(),
    );
    assert!(
        matches!(v13, MsrVerdict::BudgetExhausted { .. }),
        "H^13(s) hitting fuel=12 must fail closed as BudgetExhausted (never Verified), got {v13:?}"
    );

    let dh13_declass = r#"
level L1
protocol DeepHash13Declass:
  parties: A, B
  round 1:
    A:
      s <-$ Bits(128)
      pub_s = declassify(s)
      session_key = H(H(H(H(H(H(H(H(H(H(H(H(H(s)))))))))))))
    A -> B: pub_s
"#;
    let rep = run_symbolic(dh13_declass);
    assert!(
        matches!(rep.overall_verdict, MsrVerdict::BudgetExhausted { .. }),
        "DeepHash13Declass must fail closed as BudgetExhausted, got {:?}",
        rep.overall_verdict
    );
}

// ============================================================================
// 8. Kimi:RT-1-11 — PKE_Enc(pk, m) / PKE_Dec(sk, ct) / adec(sk, ct) order
// ============================================================================

#[test]
fn rt_1_11_pke_enc_dec_arg_order() {
    let pke_v1 = r#"
level L2
protocol PkeV1
  threat active adversary (PPT)
  parties: A, B
:
  round 1:
    A:
      m <-$ Bits(128)
      m1 = PKE_Enc(pk_B, m)
    A -> B: m1
  round 2:
    B:
      m2 = PKE_Dec(sk_B, m1)
    B -> A: m2
"#;
    assert!(
        matches!(
            run_symbolic(pke_v1).overall_verdict,
            MsrVerdict::AttackFound { .. }
        ),
        "PKE_Dec reply leaking plaintext m must be AttackFound"
    );

    let pke_safe = r#"
level L2
protocol PkeSafe
  threat active adversary (PPT)
  parties: A, B
:
  round 1:
    A:
      m <-$ Bits(128)
      m1 = PKE_Enc(pk_B, m)
    A -> B: m1
  round 2:
    B:
      m2 = PKE_Dec(sk_B, m1)
      output m2
"#;
    assert!(
        matches!(
            run_symbolic(pke_safe).overall_verdict,
            MsrVerdict::Verified { .. }
        ),
        "PKE_Enc under pk_B without plaintext echo must be Verified"
    );

    let pke_named = r#"
level L2
protocol PkeNamed
  threat active adversary (PPT)
  parties: A, B
:
  round 1:
    A:
      m <-$ Bits(128)
      m1 = PKE_Enc(msg = m, pk = pk_B)
    A -> B: m1
  round 2:
    B:
      m2 = PKE_Dec(ct = m1, sk = sk_B)
    B -> A: m2
"#;
    assert!(
        matches!(
            run_symbolic(pke_named).overall_verdict,
            MsrVerdict::AttackFound { .. }
        ),
        "named PKE_Enc/PKE_Dec must match positional order and catch leak"
    );

    let adec_src = r#"
level L1
protocol AdecOrder:
  parties: A, B
  round 1:
    A:
      m <-$ Bits(128)
      c = aenc(pk_B, m)
      d = adec(sk_B, c)
    A -> B: d
"#;
    assert!(
        matches!(
            run_symbolic(adec_src).overall_verdict,
            MsrVerdict::AttackFound { .. }
        ),
        "adec(sk_B, aenc(pk_B, m)) must recover m and catch leak"
    );
}

// ============================================================================
// 9. Opus:RT-6-8 — Malicious dishonest peer catches C11 NSPK Lowe's MitM
// ============================================================================

#[test]
fn rt_6_8_malicious_peer_catches_c11_nspk_and_verifies_g05_nslpk() {
    let c11_src = std::fs::read_to_string(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../specs/17-verified-reliability/corpus/C_structural/C11_nspk_no_lowe.oven"
    ))
    .expect("read C11_nspk_no_lowe.oven");
    let c11_rep = run_symbolic(&c11_src);
    assert!(
        !matches!(c11_rep.overall_verdict, MsrVerdict::Verified { .. }),
        "C11 NSPK-1978 must NEVER return Verified: {:?}",
        c11_rep.overall_verdict
    );
    assert!(
        matches!(c11_rep.overall_verdict, MsrVerdict::AttackFound { .. }),
        "C11 NSPK-1978 must catch Lowe's MitM AttackFound: {:?}",
        c11_rep.overall_verdict
    );

    let g05_src = std::fs::read_to_string(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../specs/17-verified-reliability/corpus/G_literature/G05_nslpk_fixed_standing.oven"
    ))
    .expect("read G05_nslpk_fixed_standing.oven");
    let g05_rep = run_symbolic(&g05_src);
    assert!(
        matches!(g05_rep.overall_verdict, MsrVerdict::Verified { .. }),
        "G05 NSLPK-1996 (with responder ID Bob) must verify: {:?}",
        g05_rep.overall_verdict
    );

    let plain_key_transport = r#"
level L1
protocol PlainKeyTransport
  threat malicious static (1-of-2, PPT)
  parties: Alice, Bob
:
  round 1:
    Alice:
      k <-$ Bits(128)
      output k
    Alice -> Bob: k
  round 2:
    Bob:
      output k
"#;
    assert!(
        matches!(
            run_symbolic(plain_key_transport).overall_verdict,
            MsrVerdict::AttackFound { .. }
        ),
        "plaintext key transport must be AttackFound"
    );
}

// ============================================================================
// 10. Batch 4 review remediation — M3, M4, M6 regression tests
// ============================================================================

#[test]
fn m3_hmac_sha256_lowers_to_kdf_and_tracks_key_slot() {
    let hmac_src = r#"
level L1
protocol HmacSha256Kdf:
  parties: Alice, Bob
  round 1:
    Alice:
      k <-$ Bits(128)
      t = HMAC_SHA256(k, msg)
    Alice -> Bob: t
"#;
    let out = first_out_term(hmac_src);
    assert!(
        !matches!(out, Term::Hash(_)),
        "HMAC_SHA256 must NOT lower to Term::Hash, got {out:?}"
    );
    assert_eq!(
        out,
        Term::kdf(vec![Term::var("k"), Term::pub_const("msg")]),
        "HMAC_SHA256(k, msg) must lower to Term::kdf(vec![k, msg])"
    );

    // Key slot `k` (not matched by legacy `k_` name heuristic and explicitly declassified)
    // must still be recognized as secret via `key_slot_vars`.
    let hmac_key_secret = r#"
level L1
protocol HmacSha256KeySecret:
  parties: Alice, Bob
  round 1:
    Alice:
      k <-$ Bits(128)
      dk = declassify(k)
      t = HMAC_SHA256(k, msg)
    Alice -> Bob: (dk, t)
"#;
    let rep = run_symbolic(hmac_key_secret);
    assert!(
        matches!(rep.overall_verdict, MsrVerdict::AttackFound { .. }),
        "HMAC_SHA256 key slot k must be tracked as secret (AttackFound), got {:?}",
        rep.overall_verdict
    );

    // Additional MAC/PRF variants match call_schema and lower to Term::kdf.
    let variants_src = r#"
level L1
protocol MacPrfKdfVariants:
  parties: Alice, Bob
  round 1:
    Alice:
      k <-$ Bits(128)
      c = CMAC(k, msg)
      g = GMAC(k, msg)
      p = PRF(k, msg)
    Alice -> Bob: (c, g, p)
"#;
    let v_out = first_out_term(variants_src);
    let expected = Term::kdf(vec![Term::var("k"), Term::pub_const("msg")]);
    assert_eq!(
        v_out,
        Term::pair(expected.clone(), Term::pair(expected.clone(), expected))
    );
}

#[test]
fn m4_unsupported_expr_fails_closed_as_budget_exhausted() {
    let unsupported_src = r#"
level L1
protocol UnsupportedExprProto:
  parties: Alice, Bob
  round 1:
    Alice:
      secret <-$ Bits(128)
      xs = [1, 2, 3]
    Alice -> Bob: xs
"#;
    let ast = parse(unsupported_src).expect("parse");
    let ir = lower_and_check(ast).ir;
    let models = lower_ir_to_msr_models(&ir);
    assert!(
        models[0].lowering_incomplete,
        "unsupported expression must set lowering_incomplete = true"
    );
    assert!(
        models[0]
            .lowering_incomplete_reasons
            .iter()
            .any(|r| r.contains("unsupported expression")),
        "expected unsupported expression reason, got {:?}",
        models[0].lowering_incomplete_reasons
    );
    let rep = run_symbolic(unsupported_src);
    assert!(
        matches!(rep.overall_verdict, MsrVerdict::BudgetExhausted { .. }),
        "unsupported expression must fail closed as BudgetExhausted (never Verified): {:?}",
        rep.overall_verdict
    );
}

#[test]
fn m6_verify_disambiguation_mac_signature_and_unknown() {
    let mac_pos = r#"
level L1
protocol MacVerifyPos:
  parties: Alice, Bob
  round 1:
    Alice:
      k <-$ Bits(128)
      ok = MAC.verify(k, m, t)
    Alice -> Bob: ok
"#;
    let mac_named = r#"
level L1
protocol MacVerifyNamed:
  parties: Alice, Bob
  round 1:
    Alice:
      k <-$ Bits(128)
      ok = MAC.verify(key = k, msg = m, tag = t)
    Alice -> Bob: ok
"#;
    let mac_reordered = r#"
level L1
protocol MacVerifyReordered:
  parties: Alice, Bob
  round 1:
    Alice:
      k <-$ Bits(128)
      ok = MAC.verify(tag = t, msg = m, key = k)
    Alice -> Bob: ok
"#;
    let hmac_verify = r#"
level L1
protocol HmacVerifyNamed:
  parties: Alice, Bob
  round 1:
    Alice:
      k <-$ Bits(128)
      ok = HMAC.verify(key = k, msg = m, tag = t)
    Alice -> Bob: ok
"#;

    let expected_mac = Term::app(
        "mac_verify",
        vec![
            Term::kdf(vec![Term::var("k"), Term::pub_const("m")]),
            Term::pub_const("t"),
        ],
    );
    for (label, src) in [
        ("mac_pos", mac_pos),
        ("mac_named", mac_named),
        ("mac_reordered", mac_reordered),
        ("hmac_verify", hmac_verify),
    ] {
        let ast = parse(src).expect("parse");
        let ir = lower_and_check(ast).ir;
        let models = lower_ir_to_msr_models(&ir);
        assert!(
            !models[0].lowering_incomplete,
            "{label} must resolve cleanly without lowering_incomplete: {:?}",
            models[0].lowering_incomplete_reasons
        );
        let out = first_out_term(src);
        assert!(
            !matches!(&out, Term::App(name, _) if name == "verify"),
            "{label} must NOT lower to signature verify: {out:?}"
        );
        assert_eq!(out, expected_mac, "{label} must lower canonically to mac_verify");
    }

    // MAC.verify must also track resolved[0] (`k`) in key_slot_vars.
    let mac_key_secret = r#"
level L1
protocol MacVerifyKeySecret:
  parties: Alice, Bob
  round 1:
    Alice:
      k <-$ Bits(128)
      dk = declassify(k)
      ok = MAC.verify(key = k, msg = m, tag = t)
    Alice -> Bob: (dk, ok)
"#;
    let mac_rep = run_symbolic(mac_key_secret);
    assert!(
        matches!(mac_rep.overall_verdict, MsrVerdict::AttackFound { .. }),
        "MAC.verify key slot k must be tracked as secret (AttackFound), got {:?}",
        mac_rep.overall_verdict
    );

    // Signature-owner `*.verify` continues to lower to VerifySig and reduce.
    let sig_verify = r#"
level L1
protocol Ed25519Verify:
  parties: Alice, Bob
  round 1:
    Alice:
      sk <-$ Bits(128)
      s = Sign(sk, hello)
      ok = Ed25519.verify(pk(sk), hello, s)
    Alice -> Bob: ok
"#;
    let sig_ast = parse(sig_verify).expect("parse");
    let sig_ir = lower_and_check(sig_ast).ir;
    let sig_models = lower_ir_to_msr_models(&sig_ir);
    assert!(
        !sig_models[0].lowering_incomplete,
        "Ed25519.verify must lower cleanly: {:?}",
        sig_models[0].lowering_incomplete_reasons
    );
    assert_eq!(first_out_term(sig_verify), Term::pub_const("true"));

    // Bare `Verify(a, b, c)` (lowercase `verify` is a statement keyword in `.oven`
    // syntax) and unknown-owner `Unknown.verify(a, b, c)` must fail closed.
    let bare_verify = r#"
level L1
protocol BareVerifyUnknown:
  parties: Alice, Bob
  round 1:
    Alice:
      secret <-$ Bits(128)
      ok = Verify(a, b, c)
    Alice -> Bob: ok
"#;
    let unknown_owner_verify = r#"
level L1
protocol UnknownOwnerVerify:
  parties: Alice, Bob
  round 1:
    Alice:
      secret <-$ Bits(128)
      ok = Unknown.verify(a, b, c)
    Alice -> Bob: ok
"#;
    for (label, src) in [
        ("bare_verify", bare_verify),
        ("unknown_owner_verify", unknown_owner_verify),
    ] {
        let ast = parse(src).expect("parse");
        let ir = lower_and_check(ast).ir;
        let models = lower_ir_to_msr_models(&ir);
        assert!(
            models[0].lowering_incomplete,
            "{label} must set lowering_incomplete = true"
        );
        assert!(
            models[0]
                .lowering_incomplete_reasons
                .iter()
                .any(|r| r.contains("verify")),
            "{label} must record verify reason, got {:?}",
            models[0].lowering_incomplete_reasons
        );
        let rep = run_symbolic(src);
        assert!(
            matches!(rep.overall_verdict, MsrVerdict::BudgetExhausted { .. }),
            "{label} must fail closed as BudgetExhausted (never Verified): {:?}",
            rep.overall_verdict
        );
    }
}

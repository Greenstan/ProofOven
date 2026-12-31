#![forbid(unsafe_code)]

use proofoven_cryptanalysis::proto_falsify::falsify_protocols;
use proofoven_cryptanalysis::symbolic_msr::{
    analyze_ir_symbolic, lower_ir_to_msr_models, verify_msr_protocol, MsrBudget, MsrFact,
    MsrInitialState, MsrRule, MsrVerdict, Term, TraceProperty,
};
use proofoven_cryptanalysis::trace_equiv::{
    verify_oven_pair_trace_equiv, verify_oven_trace_equiv, DistinguishKind, EquivBudget,
    EquivVerdict,
};
use proofoven_ir::lower_and_check;
use proofoven_syntax::parse;

fn check_oven_equiv(src: &str) -> Vec<(String, EquivVerdict)> {
    let ast = parse(src).expect("parse .oven source");
    let ir = lower_and_check(ast).ir;
    verify_oven_trace_equiv(&ir, &EquivBudget::default()).expect("verify_oven_trace_equiv")
}

// ============================================================================
// DEEP-AUX-02: trace_equiv must catch leaks and fail closed on gaps
// ============================================================================

#[test]
fn w5_deep_aux02_fixture_w5_05_is_distinguished() {
    let src = std::fs::read_to_string(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../specs/17-verified-reliability/oracles/fixtures/w5/w5_05_deep_aux02_equiv_secret_leak.oven"
    ))
    .expect("read w5_05 fixture");
    let verdicts = check_oven_equiv(&src);
    assert_eq!(verdicts.len(), 1);
    match &verdicts[0].1 {
        EquivVerdict::Distinguished(trace) => {
            assert!(
                trace.reexecuted_verified,
                "distinguishing trace must replay cleanly: {trace:?}"
            );
        }
        other => panic!("expected Distinguished for w5_05, got {other:?}"),
    }
}

#[test]
fn w5_deep_aux02_loop_list_aead_ne_tuple_hex() {
    // 1. Finite `for` loop leak
    let loop_leak = r#"
level L1
protocol LoopLeak:
  round 1:
    Alice:
      k <-$ Z_q
      for i in [0, 1]:
        output diff(k, i)
    Alice -> Bob: 0
"#;
    match &check_oven_equiv(loop_leak)[0].1 {
        EquivVerdict::Distinguished(t) => assert!(t.reexecuted_verified),
        other => panic!("loop leak must be Distinguished, got {other:?}"),
    }

    // 2. List literal diff
    let list_diff = r#"
level L1
protocol ListDiff:
  round 1:
    Alice:
      tag = diff([1, 2], [3, 4])
    Alice -> Bob: tag
"#;
    match &check_oven_equiv(list_diff)[0].1 {
        EquivVerdict::Distinguished(t) => assert!(t.reexecuted_verified),
        other => panic!("list diff must be Distinguished, got {other:?}"),
    }

    // 3. 4-arg AEAD encrypt: leaked key -> Distinguished, hidden key -> Equivalent
    let aead_leak = r#"
level L1
protocol AeadLeak:
  round 1:
    Alice:
      k <-$ Z_q
      n <-$ Z_q
      ct = encrypt(k, n, ad, diff(m0, m1))
    Alice -> Bob: (k, n, ct)
"#;
    match &check_oven_equiv(aead_leak)[0].1 {
        EquivVerdict::Distinguished(t) => assert!(t.reexecuted_verified),
        other => panic!("4-arg AEAD with leaked key must be Distinguished, got {other:?}"),
    }

    let aead_safe = r#"
level L1
protocol AeadSafe:
  round 1:
    Alice:
      k <-$ Z_q
      n <-$ Z_q
      ct = encrypt(k, n, ad, diff(m0, m1))
    Alice -> Bob: (n, ct)
"#;
    match &check_oven_equiv(aead_safe)[0].1 {
        EquivVerdict::Equivalent { .. } => {}
        other => panic!("4-arg AEAD with hidden key must be Equivalent, got {other:?}"),
    }

    // 4. `if ... != ...` branch polarity
    let ne_taken = r#"
level L1
protocol NeTaken:
  round 1:
    Alice:
      if 0 != 1:
        output diff(m0, m1)
      else:
        output 0
    Alice -> Bob: 0
"#;
    match &check_oven_equiv(ne_taken)[0].1 {
        EquivVerdict::Distinguished(t) => assert!(t.reexecuted_verified),
        other => panic!("`0 != 1` then-branch leak must be Distinguished, got {other:?}"),
    }

    let ne_skipped = r#"
level L1
protocol NeSkipped:
  round 1:
    Alice:
      if 0 != 0:
        output diff(m0, m1)
      else:
        output 0
    Alice -> Bob: 0
"#;
    match &check_oven_equiv(ne_skipped)[0].1 {
        EquivVerdict::Equivalent { .. } => {}
        other => panic!("`0 != 0` must skip then-branch and be Equivalent, got {other:?}"),
    }

    // 5. 3-element tuple destructuring uses right-nested fst/snd
    let tuple3_eq = r#"
level L1
protocol Tuple3Eq:
  round 1:
    Alice:
      (a, b, c) = (1, 2, 3)
      output diff(b, 2)
    Alice -> Bob: 0
"#;
    match &check_oven_equiv(tuple3_eq)[0].1 {
        EquivVerdict::Equivalent { .. } => {}
        other => panic!("middle element of (1,2,3) must equal 2, got {other:?}"),
    }

    let tuple3_diff = r#"
level L1
protocol Tuple3Diff:
  round 1:
    Alice:
      (a, b, c) = (1, 2, 3)
      output diff(b, 9)
    Alice -> Bob: 0
"#;
    match &check_oven_equiv(tuple3_diff)[0].1 {
        EquivVerdict::Distinguished(t) => assert!(t.reexecuted_verified),
        other => panic!("middle element of (1,2,3) must differ from 9, got {other:?}"),
    }

    // 6. Same-length HexBytes literals remain distinct
    let hex_diff = r#"
level L1
protocol HexDiff:
  round 1:
    Alice:
      output diff(0x01, 0x02)
    Alice -> Bob: 0
"#;
    match &check_oven_equiv(hex_diff)[0].1 {
        EquivVerdict::Distinguished(t) => assert!(t.reexecuted_verified),
        other => panic!("distinct hex literals must be Distinguished, got {other:?}"),
    }
}

#[test]
fn w5_deep_aux02_unsupported_constructs_and_pair_mismatch_fail_closed() {
    let cases = [
        (
            "WhileProto",
            r#"
level L1
protocol WhileProto:
  round 1:
    Alice:
      while true:
        output 1
    Alice -> Bob: 0
"#,
        ),
        (
            "UnboundedFor",
            r#"
level L1
protocol UnboundedFor:
  round 1:
    Alice:
      for i in 0..100:
        output i
    Alice -> Bob: 0
"#,
        ),
        (
            "SymbolicFor",
            r#"
level L1
protocol SymbolicFor:
  round 1:
    Alice:
      for i in items:
        output i
    Alice -> Bob: 0
"#,
        ),
        (
            "WithOnHeal",
            r#"
level L1
protocol WithOnHeal:
  round 1:
    Alice:
      output 1
    Alice -> Bob: 0
  on_heal(member):
    r <-$ Z_q
"#,
        ),
        (
            "MatchProto",
            r#"
level L1
protocol MatchProto:
  round 1:
    Alice:
      match x:
        _ => 1
    Alice -> Bob: 0
"#,
        ),
    ];

    for (name, src) in cases {
        let verdicts = check_oven_equiv(src);
        assert_eq!(verdicts.len(), 1, "{name}");
        assert!(
            matches!(verdicts[0].1, EquivVerdict::Inconclusive { .. }),
            "{name} must fail closed with Inconclusive, got {:?}",
            verdicts[0].1
        );
    }

    // Paired protocol mismatch (different action count / kind) must never silently clone left.
    let pair_src = r#"
level L1
protocol PairLeft:
  round 1:
    Alice:
      r <-$ Z_q
      output r
    Alice -> Bob: 0

protocol PairRight:
  round 1:
    Alice:
      output 1
    Alice -> Bob: 0
"#;
    let ast = parse(pair_src).expect("parse pair");
    let ir = lower_and_check(ast).ir;
    let verdict = verify_oven_pair_trace_equiv(&ir, "PairLeft", "PairRight", &EquivBudget::default())
        .expect("pair equiv");
    assert!(
        matches!(verdict, EquivVerdict::Inconclusive { .. }),
        "mismatched paired protocols must fail closed with Inconclusive, got {verdict:?}"
    );
}

// ============================================================================
// DEEP-AUX-07: symbolic_msr cutoffs, structural secrets, hex, inv(inv(x))
// ============================================================================

#[test]
fn w5_deep_aux07_cutoffs_return_budget_exhausted() {
    // 1. Depth cutoff: 3-step chain with max_depth = 1
    let init = MsrInitialState {
        linear_facts: vec![MsrFact::linear("S", vec![Term::pub_const("0")])],
        persist_facts: vec![],
        initial_knowledge: vec![],
    };
    let rules = vec![
        MsrRule::new(
            "step1",
            vec![MsrFact::linear("S", vec![Term::pub_const("0")])],
            vec![],
            vec![MsrFact::linear("S", vec![Term::pub_const("1")])],
        ),
        MsrRule::new(
            "step2",
            vec![MsrFact::linear("S", vec![Term::pub_const("1")])],
            vec![],
            vec![MsrFact::linear("S", vec![Term::pub_const("2")])],
        ),
    ];
    let props = vec![TraceProperty::Secrecy {
        label: "Secret".to_string(),
        allow_compromise_before_heal: false,
    }];
    let v_depth = verify_msr_protocol(
        &init,
        &rules,
        &props,
        &MsrBudget {
            max_states: 100,
            max_depth: 1,
            max_branching_per_rule: 16,
        },
    );
    assert!(
        matches!(v_depth, MsrVerdict::BudgetExhausted { .. }),
        "depth cutoff with unexplored rules must return BudgetExhausted, got {v_depth:?}"
    );

    // 2. Branching cutoff: 3 matching linear facts with max_branching_per_rule = 1
    let init_branch = MsrInitialState {
        linear_facts: vec![
            MsrFact::linear("Item", vec![Term::pub_const("a")]),
            MsrFact::linear("Item", vec![Term::pub_const("b")]),
            MsrFact::linear("Item", vec![Term::pub_const("c")]),
        ],
        persist_facts: vec![],
        initial_knowledge: vec![],
    };
    let rules_branch = vec![MsrRule::new(
        "take",
        vec![MsrFact::linear("Item", vec![Term::var("x")])],
        vec![],
        vec![MsrFact::linear("Done", vec![Term::var("x")])],
    )];
    let v_branch = verify_msr_protocol(
        &init_branch,
        &rules_branch,
        &props,
        &MsrBudget {
            max_states: 100,
            max_depth: 8,
            max_branching_per_rule: 1,
        },
    );
    assert!(
        matches!(v_branch, MsrVerdict::BudgetExhausted { .. }),
        "branching cutoff must return BudgetExhausted, got {v_branch:?}"
    );

    // 3. Intruder knowledge closure iteration cap: 36 nested Pair layers
    let mut nested = Term::pub_const("leaf");
    for i in 0..36 {
        nested = Term::pair(Term::pub_const(format!("h{i}")), nested);
    }
    let init_kn = MsrInitialState {
        linear_facts: vec![],
        persist_facts: vec![],
        initial_knowledge: vec![nested],
    };
    let v_kn = verify_msr_protocol(&init_kn, &[], &props, &MsrBudget::default());
    assert!(
        matches!(v_kn, MsrVerdict::BudgetExhausted { .. }),
        "knowledge closure iteration cap must return BudgetExhausted, got {v_kn:?}"
    );
}

#[test]
fn w5_deep_aux07_renamed_secrets_hex_inv_and_report_metadata() {
    // 1. Renamed secret used in key slot and leaked on wire -> AttackFound
    let leaked_renamed = r#"
level L1
protocol RenamedKeyLeak:
  round 1:
    Alice:
      xyzzy_99 <-$ Z_q
      nonce_pub <-$ Z_q
      ct = encrypt(xyzzy_99, nonce_pub, ad, payload)
    Alice -> Bob: (xyzzy_99, nonce_pub, ct)
"#;
    let ir_leak = lower_and_check(parse(leaked_renamed).expect("parse")).ir;
    let rep_leak = analyze_ir_symbolic(&ir_leak, &MsrBudget::default());
    assert_eq!(rep_leak.len(), 1);
    assert_eq!(rep_leak[0].engine_id, "native-symbolic-msr");
    assert_eq!(rep_leak[0].trust_level, "EXPERIMENTAL");
    assert!(
        matches!(rep_leak[0].overall_verdict, MsrVerdict::AttackFound { .. }),
        "leaked renamed key must be AttackFound, got {:?}",
        rep_leak[0]
    );

    // 2. Public nonce sent bare while renamed key stays hidden -> Verified
    let safe_renamed = r#"
level L1
protocol RenamedKeySafe:
  round 1:
    Alice:
      xyzzy_99 <-$ Z_q
      nonce_pub <-$ Z_q
      ct = encrypt(xyzzy_99, nonce_pub, ad, payload)
    Alice -> Bob: (nonce_pub, ct)
"#;
    let ir_safe = lower_and_check(parse(safe_renamed).expect("parse")).ir;
    let rep_safe = analyze_ir_symbolic(&ir_safe, &MsrBudget::default());
    assert_eq!(rep_safe.len(), 1);
    assert!(
        matches!(rep_safe[0].overall_verdict, MsrVerdict::Verified { .. }),
        "hidden renamed key with public nonce must be Verified, got {:?}",
        rep_safe[0]
    );

    // 3. Same-length HexBytes literals lower to distinct constants
    let hex_src = r#"
level L1
protocol HexTerms:
  round 1:
    Alice:
      a = 0xaa
      b = 0xbb
    Alice -> Bob: (a, b)
"#;
    let ir_hex = lower_and_check(parse(hex_src).expect("parse")).ir;
    let models = lower_ir_to_msr_models(&ir_hex);
    let out_fact = models[0]
        .rules
        .iter()
        .flat_map(|r| r.conclusions.iter())
        .find_map(|f| match f {
            MsrFact::Out(t) => Some(t),
            _ => None,
        })
        .expect("out fact");
    match out_fact {
        Term::Pair(a, b) => assert_ne!(a, b, "0xaa and 0xbb must not collide"),
        other => panic!("expected Pair(0xaa, 0xbb), got {other:?}"),
    }

    // 4. inv(inv(x)) = x and inv(mul(x, y)) = mul(inv(x), inv(y)) and DH cancellation
    let g = Term::generator();
    let x = Term::fresh("x", 0);
    let y = Term::fresh("y", 0);
    let inv = |t: Term| Term::app("inv", vec![t]);
    let mul = |a: Term, b: Term| Term::app("mul", vec![a, b]);

    assert_eq!(inv(inv(x.clone())).normalize(), x);
    assert_eq!(
        inv(mul(x.clone(), y.clone())).normalize(),
        mul(inv(x.clone()), inv(y.clone()))
    );
    assert_eq!(
        Term::dh_exp(g.clone(), inv(inv(x.clone()))).normalize(),
        Term::dh_exp(g.clone(), x.clone())
    );
    assert_eq!(
        Term::dh_exp(
            Term::dh_exp(g.clone(), inv(mul(x.clone(), y.clone()))),
            mul(x, y)
        )
        .normalize(),
        g
    );
}

// ============================================================================
// DEEP-AUX-16(a): proto_falsify must not warn on long-term key reuse in key slot
// ============================================================================

#[test]
fn w5_deep_aux16a_reusable_key_in_loop_vs_hoisted_nonce() {
    let benign_key_loop = r#"
level L1

fn encrypt_batch(msgs: List(Bytes(16)), ad: Bytes(8)) -> List(Bytes(32)):
  k <-$ Bytes(32)
  out = []
  for m in msgs:
    n <-$ Bytes(12)
    ct = AES_GCM.encrypt(k, n, ad, m)
    out = out
  return out
"#;
    let ir_ok = lower_and_check(parse(benign_key_loop).expect("parse benign")).ir;
    let res_ok = falsify_protocols(&ir_ok);
    let nonce_warns_ok: Vec<_> = res_ok
        .witnesses
        .iter()
        .filter(|w| w.attack_id == "NONCE-REUSE")
        .collect();
    assert!(
        nonce_warns_ok.is_empty(),
        "long-term key used only in ReusableKey slot must not trigger NONCE-REUSE: {nonce_warns_ok:?}"
    );

    let hoisted_nonce_loop = r#"
level L1

fn encrypt_batch_bad(msgs: List(Bytes(16)), ad: Bytes(8)) -> List(Bytes(32)):
  k <-$ Bytes(32)
  n <-$ Bytes(12)
  out = []
  for m in msgs:
    ct = AES_GCM.encrypt(k, n, ad, m)
    out = out
  return out
"#;
    let ir_bad = lower_and_check(parse(hoisted_nonce_loop).expect("parse bad")).ir;
    let res_bad = falsify_protocols(&ir_bad);
    let nonce_warns_bad: Vec<_> = res_bad
        .witnesses
        .iter()
        .filter(|w| w.attack_id == "NONCE-REUSE")
        .collect();
    assert_eq!(
        nonce_warns_bad.len(),
        1,
        "hoisted nonce must trigger exactly one NONCE-REUSE warning (not the key): {nonce_warns_bad:?}"
    );
    assert!(
        nonce_warns_bad[0].summary.contains("`n`"),
        "warning must name hoisted nonce `n`: {}",
        nonce_warns_bad[0].summary
    );

    let key_used_as_otp = r#"
level L1

fn xor_batch_bad(msgs: List(Bytes(16))) -> Bytes(16):
  k <-$ Bytes(16)
  out = msgs[0]
  for m in msgs:
    out = m ^ k
  return out
"#;
    let ir_otp = lower_and_check(parse(key_used_as_otp).expect("parse otp")).ir;
    let res_otp = falsify_protocols(&ir_otp);
    assert!(
        res_otp.witnesses.iter().any(|w| w.attack_id == "NONCE-REUSE"),
        "hoisted random value reused in XOR/OTP must still trigger NONCE-REUSE"
    );
}

// ============================================================================
// DEEP-AUX-16(b): trace_equiv identical IfElse branches -> Equivalent
// ============================================================================

#[test]
fn w5_deep_aux16b_fixture_w5_06_and_branch_variants() {
    let src = std::fs::read_to_string(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../specs/17-verified-reliability/oracles/fixtures/w5/w5_06_deep_aux16_equiv_same_branch_fp.oven"
    ))
    .expect("read w5_06 fixture");
    let verdicts = check_oven_equiv(&src);
    assert_eq!(verdicts.len(), 1);
    match &verdicts[0].1 {
        EquivVerdict::Equivalent {
            nodes_explored,
            max_depth_reached,
            ..
        } => {
            assert!(
                *nodes_explored >= 3 && *max_depth_reached >= 2,
                "w5_06 must actually traverse zipped branch and trailing output (nodes={nodes_explored}, depth={max_depth_reached})"
            );
        }
        other => panic!("w5_06 identical IfElse branches must be Equivalent, got {other:?}"),
    }

    // Differing outputs in divergent branches -> Distinguished with verified StaticEquivalence
    let diff_outputs = r#"
level L1
protocol DiffBranches:
  round 1:
    Alice:
      if diff(0, 1) == 0:
        output 1
      else:
        output 2
    Alice -> Bob: 0
"#;
    match &check_oven_equiv(diff_outputs)[0].1 {
        EquivVerdict::Distinguished(trace) => {
            assert!(
                matches!(trace.kind, DistinguishKind::StaticEquivalence(_)),
                "expected StaticEquivalence witness, got {:?}",
                trace.kind
            );
            assert!(trace.reexecuted_verified);
        }
        other => panic!("differing IfElse outputs must be Distinguished, got {other:?}"),
    }

    // Structurally unzippable branches (output vs empty) -> BranchDivergence
    let asym_outputs = r#"
level L1
protocol AsymBranches:
  round 1:
    Alice:
      if diff(0, 1) == 0:
        output 1
    Alice -> Bob: 0
"#;
    match &check_oven_equiv(asym_outputs)[0].1 {
        EquivVerdict::Distinguished(trace) => {
            assert!(
                matches!(trace.kind, DistinguishKind::BranchDivergence { .. }),
                "expected BranchDivergence witness, got {:?}",
                trace.kind
            );
            assert!(trace.reexecuted_verified);
        }
        other => panic!("asymmetric IfElse branches must be Distinguished, got {other:?}"),
    }
}

// ============================================================================
// RT-W5-08: proto_falsify gates is_named_key and requires nonce for AEAD/CTR
// ============================================================================

#[test]
fn rt_w5_08_named_key_gated_and_nonceless_aead_ctr_flagged() {
    let must_flag = [
        (
            "otp_named_key",
            r#"
level L1
fn otp_bad(msgs: List(Bytes(16))) -> Bytes(16):
  k <-$ Bits(128)
  out = msgs[0]
  for m in msgs:
    out = OTP(key = k, msg = m)
  return out
"#,
        ),
        (
            "otp_encrypt_named_key",
            r#"
level L1
fn otp_enc_bad(msgs: List(Bytes(16))) -> Bytes(16):
  k <-$ Bits(128)
  out = msgs[0]
  for m in msgs:
    out = OTP.encrypt(key = k, msg = m)
  return out
"#,
        ),
        (
            "unknown_named_key",
            r#"
level L1
fn unknown_bad(msgs: List(Bytes(16))) -> Bytes(16):
  k <-$ Bits(128)
  out = msgs[0]
  for m in msgs:
    out = FooCipher(key = k, msg = m)
  return out
"#,
        ),
        (
            "aes_ctr_2arg",
            r#"
level L1
fn ctr_nonceless(msgs: List(Bytes(16))) -> Bytes(16):
  k <-$ Bytes(16)
  out = msgs[0]
  for m in msgs:
    out = AES_CTR.encrypt(k, m)
  return out
"#,
        ),
        (
            "aes_ctr_2arg_named",
            r#"
level L1
fn ctr_nonceless_named(msgs: List(Bytes(16))) -> Bytes(16):
  k <-$ Bytes(16)
  out = msgs[0]
  for m in msgs:
    out = AES_CTR.encrypt(key = k, data = m)
  return out
"#,
        ),
        (
            "aes_gcm_2arg",
            r#"
level L1
fn gcm_nonceless(msgs: List(Bytes(16))) -> Bytes(16):
  k <-$ Bytes(16)
  out = msgs[0]
  for m in msgs:
    out = AES_GCM.encrypt(k, m)
  return out
"#,
        ),
        (
            "chacha20_poly1305_2arg",
            r#"
level L1
fn chacha_nonceless(msgs: List(Bytes(16))) -> Bytes(16):
  k <-$ Bytes(32)
  out = msgs[0]
  for m in msgs:
    out = ChaCha20_Poly1305.encrypt(k, m)
  return out
"#,
        ),
    ];

    for (label, src) in must_flag {
        let ir = lower_and_check(parse(src).expect("parse")).ir;
        let res = falsify_protocols(&ir);
        assert!(
            res.witnesses.iter().any(|w| w.attack_id == "NONCE-REUSE"),
            "{label} must trigger NONCE-REUSE, got {:?}",
            res.witnesses
        );
    }

    // 3-arg AES_GCM.encrypt(k, nonce, m) with fresh nonce per iteration stays clean.
    let gcm_3arg_ok = r#"
level L1
fn gcm_3arg_good(msgs: List(Bytes(16))) -> List(Bytes(32)):
  k <-$ Bytes(32)
  out = []
  for m in msgs:
    nonce <-$ Bytes(12)
    ct = AES_GCM.encrypt(k, nonce, m)
    out = out
  return out
"#;
    let ir_ok = lower_and_check(parse(gcm_3arg_ok).expect("parse")).ir;
    let res_ok = falsify_protocols(&ir_ok);
    assert!(
        !res_ok.witnesses.iter().any(|w| w.attack_id == "NONCE-REUSE"),
        "3-arg AES_GCM.encrypt(k, nonce, m) with fresh nonce must stay clean: {:?}",
        res_ok.witnesses
    );

    // Reordered named args on valid 3-arg AEAD keep `k` allowed and still catch hoisted `nonce`.
    let gcm_named_ok = r#"
level L1
fn gcm_named_good(msgs: List(Bytes(16))) -> List(Bytes(32)):
  k <-$ Bytes(32)
  out = []
  for m in msgs:
    nonce <-$ Bytes(12)
    ct = AES_GCM.encrypt(nonce = nonce, key = k, msg = m)
    out = out
  return out
"#;
    let ir_named_ok = lower_and_check(parse(gcm_named_ok).expect("parse")).ir;
    let res_named_ok = falsify_protocols(&ir_named_ok);
    assert!(
        !res_named_ok.witnesses.iter().any(|w| w.attack_id == "NONCE-REUSE"),
        "reordered named 3-arg AES_GCM.encrypt with fresh nonce must stay clean: {:?}",
        res_named_ok.witnesses
    );

    let gcm_named_bad = r#"
level L1
fn gcm_named_bad(msgs: List(Bytes(16))) -> List(Bytes(32)):
  k <-$ Bytes(32)
  nonce <-$ Bytes(12)
  out = []
  for m in msgs:
    ct = AES_GCM.encrypt(nonce = nonce, key = k, msg = m)
    out = out
  return out
"#;
    let ir_named_bad = lower_and_check(parse(gcm_named_bad).expect("parse")).ir;
    let res_named_bad = falsify_protocols(&ir_named_bad);
    let warns: Vec<_> = res_named_bad
        .witnesses
        .iter()
        .filter(|w| w.attack_id == "NONCE-REUSE")
        .collect();
    assert_eq!(warns.len(), 1, "expected only hoisted nonce warning: {warns:?}");
    assert!(warns[0].summary.contains("`nonce`"), "{}", warns[0].summary);
}

// ============================================================================
// RT-W5-09: aligned senc/sdec vs 2/3/4-arg encrypt/decrypt/AEAD_Enc/AEAD_Dec
// ============================================================================

#[test]
fn rt_w5_09_trace_equiv_arg_order_and_aead_nonce_aad_binding() {
    // 1. senc(msg, key) == encrypt(key, msg), and != encrypt(msg, key).
    let order_eq = r#"
level L1
protocol OrderEq:
  round 1:
    Alice:
      k <-$ Z_q
      output diff(senc(m, k), encrypt(k, m))
    Alice -> Bob: 0
"#;
    assert!(
        matches!(check_oven_equiv(order_eq)[0].1, EquivVerdict::Equivalent { .. }),
        "senc(m, k) and encrypt(k, m) must lower identically"
    );

    let order_mismatch = r#"
level L1
protocol OrderMismatch:
  round 1:
    Alice:
      k <-$ Z_q
      output diff(senc(m, k), encrypt(m, k))
    Alice -> Bob: 0
"#;
    assert!(
        matches!(check_oven_equiv(order_mismatch)[0].1, EquivVerdict::Distinguished(_)),
        "senc(m, k) and encrypt(m, k) must differ"
    );

    // 2. 2-arg round-trip: decrypt(k, encrypt(k, m)) == m and sdec(senc(m, k), k) == m.
    let rt2 = r#"
level L1
protocol RoundTrip2:
  round 1:
    Alice:
      k <-$ Z_q
      output diff(decrypt(k, encrypt(k, m)), m)
      output diff(sdec(senc(m, k), k), m)
    Alice -> Bob: 0
"#;
    assert!(
        matches!(check_oven_equiv(rt2)[0].1, EquivVerdict::Equivalent { .. }),
        "2-arg decrypt/encrypt and sdec/senc must recover m"
    );

    // 3. 3-arg encrypt/AEAD_Enc(k, n, m) recovers `m` (not `<n, m>`) and rejects wrong nonce.
    let rt3_ok = r#"
level L1
protocol RoundTrip3Ok:
  round 1:
    Alice:
      k <-$ Z_q
      ct = encrypt(k, n1, m)
      output diff(decrypt(k, n1, ct), m)
    Alice -> Bob: 0
"#;
    assert!(
        matches!(check_oven_equiv(rt3_ok)[0].1, EquivVerdict::Equivalent { .. }),
        "3-arg decrypt with matching nonce must recover m"
    );

    let rt3_not_pair = r#"
level L1
protocol RoundTrip3NotPair:
  round 1:
    Alice:
      k <-$ Z_q
      ct = encrypt(k, n1, m)
      output diff(decrypt(k, n1, ct), (n1, m))
    Alice -> Bob: 0
"#;
    assert!(
        matches!(check_oven_equiv(rt3_not_pair)[0].1, EquivVerdict::Distinguished(_)),
        "3-arg decrypt must recover m, NOT (n1, m)"
    );

    let rt3_wrong_nonce = r#"
level L1
protocol RoundTrip3WrongNonce:
  round 1:
    Alice:
      k <-$ Z_q
      ct = AEAD_Enc(k, n1, m)
      output diff(AEAD_Dec(k, n2, ct), m)
    Alice -> Bob: 0
"#;
    assert!(
        matches!(check_oven_equiv(rt3_wrong_nonce)[0].1, EquivVerdict::Distinguished(_)),
        "3-arg AEAD_Dec with wrong nonce must fail to recover m"
    );

    // 4. 4-arg encrypt/AEAD_Enc(k, n, ad, m) recovers `m` and rejects wrong nonce or wrong AAD.
    let rt4_ok = r#"
level L1
protocol RoundTrip4Ok:
  round 1:
    Alice:
      k <-$ Z_q
      ct = AEAD_Enc(k, n1, ad1, m)
      output diff(AEAD_Dec(k, n1, ad1, ct), m)
      output diff(AES_GCM.decrypt(k, n1, ad1, ct, tag), m)
    Alice -> Bob: 0
"#;
    assert!(
        matches!(check_oven_equiv(rt4_ok)[0].1, EquivVerdict::Equivalent { .. }),
        "4-arg AEAD_Dec and 5-arg AES_GCM.decrypt with matching (k, n, ad) must recover m"
    );

    let rt4_wrong_aad = r#"
level L1
protocol RoundTrip4WrongAad:
  round 1:
    Alice:
      k <-$ Z_q
      ct = AEAD_Enc(k, n1, ad1, m)
      output diff(AEAD_Dec(k, n1, ad2, ct), m)
    Alice -> Bob: 0
"#;
    assert!(
        matches!(check_oven_equiv(rt4_wrong_aad)[0].1, EquivVerdict::Distinguished(_)),
        "4-arg AEAD_Dec with wrong AAD must fail to recover m"
    );

    let rt4_wrong_nonce = r#"
level L1
protocol RoundTrip4WrongNonce:
  round 1:
    Alice:
      k <-$ Z_q
      ct = AEAD_Enc(k, n1, ad1, m)
      output diff(AEAD_Dec(k, n2, ad1, ct), m)
    Alice -> Bob: 0
"#;
    assert!(
        matches!(check_oven_equiv(rt4_wrong_nonce)[0].1, EquivVerdict::Distinguished(_)),
        "4-arg AEAD_Dec with wrong nonce must fail to recover m"
    );

    // 5. Synthesized derived key opens AEAD ciphertext when key/nonce/ad are leaked.
    let leak_secret_pt = r#"
level L1
protocol LeakSecretPt:
  round 1:
    Alice:
      k <-$ Z_q
      n <-$ Z_q
      s <-$ Z_q
      ct = encrypt(k, n, ad, diff(s, pub_x))
    Alice -> Bob: (k, n, ct)
"#;
    match &check_oven_equiv(leak_secret_pt)[0].1 {
        EquivVerdict::Distinguished(t) => assert!(t.reexecuted_verified),
        other => panic!("leaked (k, n) with public ad must open secret AEAD plaintext, got {other:?}"),
    }
}

#[test]
fn rt_w5_09_symbolic_msr_arg_order_and_aead_nonce_aad_binding() {
    // 1. 2-arg senc(m, k) == encrypt(k, m) and key slot is index 0 for encrypt, index 1 for senc.
    let parity_src = r#"
level L1
protocol ParityMsr:
  round 1:
    Alice:
      k <-$ Z_q
      c1 = senc(msg_pub, k)
      c2 = encrypt(k, msg_pub)
    Alice -> Bob: (c1, c2)
"#;
    let ir_parity = lower_and_check(parse(parity_src).expect("parse")).ir;
    let models = lower_ir_to_msr_models(&ir_parity);
    let out_pair = models[0]
        .rules
        .iter()
        .flat_map(|r| r.conclusions.iter())
        .find_map(|f| match f {
            MsrFact::Out(t) => Some(t),
            _ => None,
        })
        .expect("out fact");
    match out_pair {
        Term::Pair(c1, c2) => {
            assert_eq!(c1, c2, "senc(msg_pub, k) must match encrypt(k, msg_pub)");
            assert!(
                matches!(c1.as_ref(), Term::SEnc(m, k) if **m == Term::pub_const("msg_pub") && matches!(k.as_ref(), Term::Var(v) if v == "k")),
                "expected SEnc(msg_pub, ?k), got {c1:?}"
            );
        }
        other => panic!("expected Pair(c1, c2), got {other:?}"),
    }
    let rep_parity = analyze_ir_symbolic(&ir_parity, &MsrBudget::default());
    assert!(
        matches!(rep_parity[0].overall_verdict, MsrVerdict::Verified { .. }),
        "2-arg encrypt(k, msg_pub) must keep k secret: {:?}",
        rep_parity[0]
    );

    // 2. 2-arg encrypt(pub_k, secret_msg) allows attacker to decrypt secret_msg -> AttackFound.
    let leak_src = r#"
level L1
protocol LeakMsr2:
  round 1:
    Alice:
      secret_msg <-$ Z_q
      ct = encrypt(pub_k, secret_msg)
    Alice -> Bob: ct
"#;
    let ir_leak = lower_and_check(parse(leak_src).expect("parse")).ir;
    let rep_leak = analyze_ir_symbolic(&ir_leak, &MsrBudget::default());
    assert!(
        matches!(rep_leak[0].overall_verdict, MsrVerdict::AttackFound { .. }),
        "2-arg encrypt(pub_k, secret_msg) with public key must be AttackFound: {:?}",
        rep_leak[0]
    );

    // 3. 3/4-arg encrypt/AEAD_Enc bind nonce and aad into kdf key; matching dec recovers msg,
    //    wrong nonce or wrong aad stays unreduced.
    let aead_src = r#"
level L1
protocol AeadBindingMsr:
  round 1:
    Alice:
      k <-$ Z_q
      ct3 = encrypt(k, n1, msg3)
      ok3 = decrypt(k, n1, ct3)
      bad3 = decrypt(k, n2, ct3)
      ct4 = AEAD_Enc(k, n1, ad1, msg4)
      ok4 = AEAD_Dec(k, n1, ad1, ct4)
      bad4_n = AEAD_Dec(k, n2, ad1, ct4)
      bad4_ad = AEAD_Dec(k, n1, ad2, ct4)
    Alice -> Bob: (ok3, bad3, ok4, bad4_n, bad4_ad)
"#;
    let ir_aead = lower_and_check(parse(aead_src).expect("parse")).ir;
    let models_aead = lower_ir_to_msr_models(&ir_aead);
    let out_tuple = models_aead[0]
        .rules
        .iter()
        .flat_map(|r| r.conclusions.iter())
        .find_map(|f| match f {
            MsrFact::Out(t) => Some(t),
            _ => None,
        })
        .expect("out tuple");
    let mut parts = Vec::new();
    let mut cur = out_tuple;
    while let Term::Pair(a, b) = cur {
        parts.push(a.as_ref());
        cur = b.as_ref();
    }
    parts.push(cur);
    assert_eq!(parts.len(), 5, "expected 5 outputs, got {parts:?}");
    assert_eq!(parts[0], &Term::pub_const("msg3"), "ok3 must recover msg3");
    assert!(matches!(parts[1], Term::App(n, _) if n == "sdec"), "bad3 must fail: {:?}", parts[1]);
    assert_eq!(parts[2], &Term::pub_const("msg4"), "ok4 must recover msg4");
    assert!(matches!(parts[3], Term::App(n, _) if n == "sdec"), "bad4_n must fail: {:?}", parts[3]);
    assert!(matches!(parts[4], Term::App(n, _) if n == "sdec"), "bad4_ad must fail: {:?}", parts[4]);
}

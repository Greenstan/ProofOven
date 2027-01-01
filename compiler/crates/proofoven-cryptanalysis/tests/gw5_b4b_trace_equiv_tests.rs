#![forbid(unsafe_code)]

use proofoven_cryptanalysis::symbolic_msr::Term;
use proofoven_cryptanalysis::trace_equiv::{
    check_static_equivalence, lower_oven_to_biprocess, reexecute_distinguishing_trace,
    verify_oven_trace_equiv, verify_trace_equivalence, BiAction, BiProcess, BiTerm, BiThread,
    DistinguishKind, DistinguishingTrace, EquivBudget, EquivVerdict, Recipe, RecipeTest,
    StaticDiffWitness, StaticEquivResult,
};
use proofoven_ir::lower_and_check;
use proofoven_syntax::parse;

fn check_oven_equiv(src: &str) -> Vec<(String, EquivVerdict)> {
    let ast = parse(src).expect("parse .oven source");
    let ir = lower_and_check(ast).ir;
    verify_oven_trace_equiv(&ir, &EquivBudget::default()).expect("verify_oven_trace_equiv")
}

// ============================================================================
// 1. Shared named-arg resolution (Qwen3.8:EXT-GW5-13)
// ============================================================================

#[test]
fn b4b_01_named_arg_resolution_and_invalid_fail_closed() {
    // Swapped named args must resolve canonically, never positionally!
    let swapped_eq = r#"
level L1
protocol NamedSwappedEq:
  round 1:
    Alice:
      k <-$ Z_q
      c1 = encrypt(msg = m, key = k)
      c2 = senc(key = k, msg = m)
      output diff(c1, c2)
    Alice -> Bob: 0
"#;
    assert!(
        matches!(check_oven_equiv(swapped_eq)[0].1, EquivVerdict::Equivalent { .. }),
        "reordered named encrypt(msg=m, key=k) and senc(key=k, msg=m) must agree"
    );

    let swapped_diff = r#"
level L1
protocol NamedSwappedDiff:
  round 1:
    Alice:
      k <-$ Z_q
      c1 = encrypt(key = k, msg = m)
      c2 = encrypt(key = m, msg = k)
      output diff(c1, c2)
    Alice -> Bob: 0
"#;
    assert!(
        matches!(check_oven_equiv(swapped_diff)[0].1, EquivVerdict::Distinguished(_)),
        "swapping key and msg via named args must remain distinguishable"
    );

    // Invalid / unknown / positional-after-named / missing args must fail closed (Inconclusive).
    for (name, call) in [
        ("UnknownLabel", "encrypt(bogus = k, msg = m)"),
        ("PosAfterNamed", "encrypt(key = k, m)"),
        ("MissingArg", "AEAD_Enc(key = k, msg = m)"),
    ] {
        let src = format!(
            r#"
level L1
protocol {name}:
  round 1:
    Alice:
      k <-$ Z_q
      c = {call}
      output diff(c, m)
    Alice -> Bob: 0
"#
        );
        let verdict = &check_oven_equiv(&src)[0].1;
        assert!(
            matches!(verdict, EquivVerdict::Inconclusive { .. }),
            "{name} ({call}) must fail closed with Inconclusive, got {verdict:?}"
        );
    }

    // Duplicate named arguments are rejected outright at parse time.
    let dup_src = r#"
level L1
protocol DupLabel:
  round 1:
    Alice:
      k <-$ Z_q
      c = encrypt(key = k, key = k)
      output diff(c, m)
    Alice -> Bob: 0
"#;
    assert!(
        parse(dup_src).is_err(),
        "duplicate named argument must fail closed at parse time"
    );
}

// ============================================================================
// 2. 4-arg AEAD KDF parity (DS:EXT-GW5-10), Sign(sk, msg) (DS:EXT-GW5-217),
//    and PKE_Enc / PKE_Dec parity
// ============================================================================

#[test]
fn b4b_02_aead_kdf_sign_and_pke_canonical_parity() {
    // 4-arg encrypt / AEAD_Enc / senc must all derive key kdf(k, (n, ad)) == hmac(k, (n, ad)).
    let aead_hmac_parity = r#"
level L1
protocol AeadHmacParity:
  round 1:
    Alice:
      k <-$ Z_q
      n <-$ Z_q
      c1 = encrypt(k, n, ad, m)
      c2 = AEAD_Enc(k, n, ad, m)
      c3 = senc(k, n, ad, m)
      c4 = senc(m, hmac(k, (n, ad)))
      output diff(c1, c4)
      output diff(c2, c4)
      output diff(c3, c4)
      output diff(AEAD_Dec(k, n, ad, c4), m)
      output diff(sdec(c1, hmac(k, (n, ad))), m)
    Alice -> Bob: 0
"#;
    assert!(
        matches!(
            check_oven_equiv(aead_hmac_parity)[0].1,
            EquivVerdict::Equivalent { .. }
        ),
        "4-arg AEAD forms must match senc(m, hmac(k, (n, ad)))"
    );

    // Sign(sk, msg) must open with open_sig(sig, pk(sk)) and verify with verify(pk(sk), msg, sig).
    let sign_parity = r#"
level L1
protocol SignParity:
  round 1:
    Alice:
      sk <-$ Z_q
      s1 = sign(sk, m)
      s2 = sign(msg = m, sk = sk)
      output diff(s1, s2)
      output diff(open_sig(s1, pk(sk)), m)
      output diff(verify_sig(pk(sk), m, s1), true)
    Alice -> Bob: 0
"#;
    assert!(
        matches!(check_oven_equiv(sign_parity)[0].1, EquivVerdict::Equivalent { .. }),
        "sign(sk, m), open_sig(sig, pk(sk)), and verify_sig(pk(sk), m, sig) must align"
    );

    // Verify wrong message fails to match true.
    let sign_bad = r#"
level L1
protocol SignBad:
  round 1:
    Alice:
      sk <-$ Z_q
      s1 = sign(sk, m1)
      output diff(verify_sig(pk(sk), m2, s1), true)
    Alice -> Bob: 0
"#;
    assert!(
        matches!(check_oven_equiv(sign_bad)[0].1, EquivVerdict::Distinguished(_)),
        "verify with wrong message must not equal true"
    );

    // PKE_Enc(pk, msg) / PKE_Dec(sk, ct) parity with aenc / adec and named args.
    let pke_parity = r#"
level L1
protocol PkeParity:
  round 1:
    Alice:
      sk <-$ Z_q
      c1 = PKE_Enc(pk(sk), m)
      c2 = aenc(msg = m, pk = pk(sk))
      output diff(c1, c2)
      output diff(PKE_Dec(sk, c1), m)
      output diff(adec(ct = c2, sk = sk), m)
    Alice -> Bob: 0
"#;
    assert!(
        matches!(check_oven_equiv(pke_parity)[0].1, EquivVerdict::Equivalent { .. }),
        "PKE_Enc/PKE_Dec and aenc/adec must align with canonical (pk, msg) / (sk, ct) order"
    );
}

// ============================================================================
// 3. Lexical shadowing, user-fn inlining & fail-closed opaque calls
//    (DS:EXT-GW5-11, Kimi:RT-3-19)
// ============================================================================

#[test]
fn b4b_03_user_fn_shadows_builtin_inlines_and_fails_closed() {
    // User `fn h(x): return x` MUST shadow symbolic hash `H`.
    let shadow_h = r#"
level L1
fn h(x: Bytes) -> Bytes:
  return x

protocol ShadowHash:
  round 1:
    Alice:
      output diff(h(m0), m0)
    Alice -> Bob: 0
"#;
    assert!(
        matches!(check_oven_equiv(shadow_h)[0].1, EquivVerdict::Equivalent { .. }),
        "user fn h(x) = x must shadow builtin hash so diff(h(m0), m0) is Equivalent"
    );

    // User `fn h(x)` that genuinely leaks its argument must be Distinguished, not hijacked as hash!
    let shadow_h_leak = r#"
level L1
fn h(x: Bytes) -> Bytes:
  return x

protocol ShadowHashLeak:
  round 1:
    Alice:
      output diff(h(m0), m1)
      output m0
    Alice -> Bob: 0
"#;
    match &check_oven_equiv(shadow_h_leak)[0].1 {
        EquivVerdict::Distinguished(t) => assert!(t.reexecuted_verified),
        other => panic!("shadowed fn h(m0) vs h(m1) with m0 leaked must be Distinguished: {other:?}"),
    }

    // Module-scoped user fn shadowing builtin inside same module.
    let mod_shadow = r#"
level L1
module MyMod:
  fn h(x: Bytes) -> Bytes:
    return x

  protocol ModProto:
    round 1:
      Alice:
        output diff(h(m0), m0)
      Alice -> Bob: 0
"#;
    assert!(
        matches!(check_oven_equiv(mod_shadow)[0].1, EquivVerdict::Equivalent { .. }),
        "module-scoped fn h(x) = x must shadow builtin hash inside module"
    );

    // Straight-line pure user fn with local assignment and named args.
    let pure_fn = r#"
level L1
fn wrap(a: Bytes, b: Bytes) -> (Bytes, Bytes):
  t = (a, b)
  return t

protocol PureFnInline:
  round 1:
    Alice:
      output diff(wrap(b = m1, a = m0), (m0, m1))
    Alice -> Bob: 0
"#;
    assert!(
        matches!(check_oven_equiv(pure_fn)[0].1, EquivVerdict::Equivalent { .. }),
        "straight-line pure user fn with named args must inline accurately"
    );

    // Non-straight-line user fn (sampling / if / loop) must fail closed (Inconclusive).
    let impure_fn = r#"
level L1
fn coin(x: Bytes) -> Bytes:
  r <-$ Z_q
  return r

protocol ImpureFn:
  round 1:
    Alice:
      output diff(coin(m0), coin(m1))
    Alice -> Bob: 0
"#;
    assert!(
        matches!(
            check_oven_equiv(impure_fn)[0].1,
            EquivVerdict::Inconclusive { .. }
        ),
        "non-pure user fn must fail closed with Inconclusive"
    );

    // Recursive user fn must fail closed (Inconclusive).
    let rec_fn = r#"
level L1
fn loopf(x: Bytes) -> Bytes:
  return loopf(x)

protocol RecFn:
  round 1:
    Alice:
      output diff(loopf(m0), loopf(m1))
    Alice -> Bob: 0
"#;
    assert!(
        matches!(check_oven_equiv(rec_fn)[0].1, EquivVerdict::Inconclusive { .. }),
        "recursive user fn must fail closed with Inconclusive"
    );

    // Unknown / opaque call must fail closed (Inconclusive), never false Equivalent!
    let opaque_call = r#"
level L1
protocol OpaqueCall:
  round 1:
    Alice:
      output diff(unknown_oracle(m0), unknown_oracle(m1))
    Alice -> Bob: 0
"#;
    assert!(
        matches!(
            check_oven_equiv(opaque_call)[0].1,
            EquivVerdict::Inconclusive { .. }
        ),
        "unknown/opaque call must fail closed with Inconclusive"
    );

    // Exceeding shared total user-fn inline expansion budget (256) must fail closed.
    let mut bomb = String::from(
        r#"
level L1
fn f0(x: Bytes) -> Bytes:
  return x
"#,
    );
    for i in 1..=9 {
        bomb.push_str(&format!(
            "fn f{i}(x: Bytes) -> Bytes:\n  return (f{prev}(x), f{prev}(x))\n",
            prev = i - 1
        ));
    }
    bomb.push_str(
        r#"
protocol InlineBudget:
  round 1:
    Alice:
      output f9(m0)
    Alice -> Bob: 0
"#,
    );
    assert!(
        matches!(check_oven_equiv(&bomb)[0].1, EquivVerdict::Inconclusive { .. }),
        "exceeding total user-fn inline budget (256) must fail closed with Inconclusive"
    );
}

// ============================================================================
// 4. LoopRound binder substitution (DS:EXT-GW5-12)
// ============================================================================

#[test]
fn b4b_04_loop_round_binds_iteration_variable() {
    let loop_round_leak = r#"
level L1
protocol LoopRoundBind:
  round i in 1..=2:
    Alice:
      output diff(i, 1)
    Alice -> Bob: 0
"#;
    match &check_oven_equiv(loop_round_leak)[0].1 {
        EquivVerdict::Distinguished(t) => assert!(t.reexecuted_verified),
        other => panic!("LoopRound i=2 must make diff(i, 1) Distinguished, got {other:?}"),
    }

    let loop_round_eq = r#"
level L1
protocol LoopRoundOk:
  round i in 1..=2:
    Alice:
      output diff(i, i)
    Alice -> Bob: 0
"#;
    assert!(
        matches!(check_oven_equiv(loop_round_eq)[0].1, EquivVerdict::Equivalent { .. }),
        "LoopRound binding i consistently on both sides must be Equivalent"
    );

    // Non-constant LoopRound range must fail closed (Inconclusive).
    let loop_round_sym = r#"
level L1
protocol LoopRoundSym:
  round i in 1..=n_runtime:
    Alice:
      output diff(i, 1)
    Alice -> Bob: 0
"#;
    assert!(
        matches!(
            check_oven_equiv(loop_round_sym)[0].1,
            EquivVerdict::Inconclusive { .. }
        ),
        "non-constant LoopRound must fail closed with Inconclusive"
    );
}

// ============================================================================
// 5. Singleton distribution uniform(0..=0) (DS:EXT-GW5-42)
// ============================================================================

#[test]
fn b4b_05_singleton_distribution_lowers_to_deterministic_let() {
    let src = r#"
level L1
protocol SingletonUniform:
  round 1:
    Alice:
      x <-$ uniform(0..=0)
      y <-$ uniform(0..1)
      z <-$ {7}
      output diff(x, 0)
      output diff(y, 0)
      output diff(z, 7)
    Alice -> Bob: 0
"#;
    let ast = parse(src).expect("parse singleton");
    let ir = lower_and_check(ast).ir;
    let models = lower_oven_to_biprocess(&ir).expect("lower");
    let actions = &models[0].biprocess.threads[0].actions;
    assert!(
        actions.iter().all(|a| !matches!(a, BiAction::New { .. })),
        "singleton distributions must lower to deterministic Let, not New: {actions:?}"
    );
    let verdicts = verify_oven_trace_equiv(&ir, &EquivBudget::default()).expect("verify");
    assert!(
        matches!(verdicts[0].1, EquivVerdict::Equivalent { .. }),
        "singleton uniform(0..=0), uniform(0..1), {{7}} must equal 0, 0, 7: {:?}",
        verdicts[0].1
    );
}

// ============================================================================
// 6. Disjoint typed literal/identifier namespaces (DS:EXT-GW5-126) &
//    Bits canonicalization (DS:EXT-GW5-110)
// ============================================================================

#[test]
fn b4b_06_disjoint_constant_namespaces_and_bits_canonicalization() {
    // "a" != a, "1" != 1, "true" != true, 0x01:8 != 0x01:16
    for (name, expr_diff) in [
        ("StrVsIdent", r#"diff("a", a)"#),
        ("StrVsInt", r#"diff("1", 1)"#),
        ("StrVsBool", r#"diff("true", true)"#),
        ("BitsDiffWidth", "diff(0x01:8, 0x01:16)"),
    ] {
        let src = format!(
            r#"
level L1
protocol {name}:
  round 1:
    Alice:
      output {expr_diff}
    Alice -> Bob: 0
"#
        );
        match &check_oven_equiv(&src)[0].1 {
            EquivVerdict::Distinguished(t) => assert!(t.reexecuted_verified, "{name}"),
            other => panic!("{name} ({expr_diff}) must be Distinguished, got {other:?}"),
        }
    }

    // 0x01:8 and 1:8 must canonicalize identically to bits:8:1!
    let bits_eq = r#"
level L1
protocol BitsCanonicalEq:
  round 1:
    Alice:
      output diff(0x01:8, 1:8)
      output diff(0b00000001:8, 0x01:8)
    Alice -> Bob: 0
"#;
    assert!(
        matches!(check_oven_equiv(bits_eq)[0].1, EquivVerdict::Equivalent { .. }),
        "0x01:8, 1:8, and 0b00000001:8 must lower identically to bits:8:1"
    );
}

// ============================================================================
// 7. Top-level const resolution, IfExpr, and arithmetic/boolean guards
//    (DS:EXT-GW5-53, DS:EXT-GW5-61, DS:EXT-GW5-62)
// ============================================================================

#[test]
fn b4b_07_const_resolution_if_expr_and_guard_soundness() {
    // Top-level & module const resolution.
    let const_src = r#"
level L1
const K = 1

module Inner:
  const M = 2

  protocol ConstProto:
    round 1:
      Alice:
        output diff(K, 1)
        output diff(M, 2)
      Alice -> Bob: 0
"#;
    assert!(
        matches!(check_oven_equiv(const_src)[0].1, EquivVerdict::Equivalent { .. }),
        "top-level and module consts must resolve cleanly"
    );

    // Self-cancellation (x - x -> 0, x xor x -> 0) and constant folding on <= / != / not (a == b).
    let cancel_and_fold = r#"
level L1
const K = 1

protocol CancelAndFold:
  round 1:
    Alice:
      x <-$ Z_q
      if (x - x == 0) and (K <= 2) and not (K == 2):
        output diff(m0, m1)
      else:
        output 0
    Alice -> Bob: 0
"#;
    match &check_oven_equiv(cancel_and_fold)[0].1 {
        EquivVerdict::Distinguished(t) => assert!(t.reexecuted_verified),
        other => panic!("decidable true guard must NOT prune leaking then-branch: {other:?}"),
    }

    // `not (a == b)` in verify guard must not falsely block when a != b.
    let verify_not_eq = r#"
level L1
protocol VerifyNotEq:
  round 1:
    Alice:
      verify not (0 == 1)
      output diff(m0, m1)
    Alice -> Bob: 0
"#;
    match &check_oven_equiv(verify_not_eq)[0].1 {
        EquivVerdict::Distinguished(t) => assert!(t.reexecuted_verified),
        other => panic!("verify not (0 == 1) must pass and expose leak: {other:?}"),
    }

    // Decidable and diff-equality IfExpr forms, plus fail-closed undecidable IfExpr.
    let if_expr_ok = r#"
level L1
const K = 1

protocol IfExprDecidable:
  round 1:
    Alice:
      v = if K <= 2 then m0 else m1
      output diff(v, m0)
    Alice -> Bob: 0
"#;
    assert!(
        matches!(check_oven_equiv(if_expr_ok)[0].1, EquivVerdict::Equivalent { .. }),
        "decidable IfExpr must fold to its taken branch"
    );

    let if_expr_diff = r#"
level L1
protocol IfExprDiff:
  round 1:
    Alice:
      v = if diff(0, 1) == 0 then m0 else m1
      output v
    Alice -> Bob: 0
"#;
    match &check_oven_equiv(if_expr_diff)[0].1 {
        EquivVerdict::Distinguished(t) => assert!(t.reexecuted_verified),
        other => panic!("ground diff IfExpr must distinguish m0 vs m1: {other:?}"),
    }

    let if_expr_undecidable = r#"
level L1
protocol IfExprUndecidable:
  round 1:
    Alice:
      x <-$ Z_q
      y <-$ Z_q
      v = if x <= y then m0 else m1
      output v
    Alice -> Bob: 0
"#;
    assert!(
        matches!(
            check_oven_equiv(if_expr_undecidable)[0].1,
            EquivVerdict::Inconclusive { .. }
        ),
        "undecidable IfExpr must fail closed with Inconclusive"
    );

    // Unmodeled arithmetic/comparison guard must fail closed (Inconclusive), NEVER vacuous Equivalent!
    let unmodeled_guard = r#"
level L1
protocol UnmodeledGuard:
  round 1:
    Alice:
      x <-$ Z_q
      y <-$ Z_q
      if x <= y:
        output diff(m0, m1)
      else:
        output 0
    Alice -> Bob: 0
"#;
    assert!(
        matches!(
            check_oven_equiv(unmodeled_guard)[0].1,
            EquivVerdict::Inconclusive { .. }
        ),
        "unmodeled symbolic comparison guard must fail closed with Inconclusive"
    );
}

// ============================================================================
// 8. Remove name-only g/G Mul -> dh_exp conflation (DS:EXT-GW5-109)
// ============================================================================

#[test]
fn b4b_08_mul_by_g_is_not_dh_exp() {
    let src = r#"
level L1
protocol MulNotDh:
  round 1:
    Alice:
      x <-$ Z_q
      output diff(g * x, g ^ x)
    Alice -> Bob: 0
"#;
    let ast = parse(src).expect("parse MulNotDh");
    let ir = lower_and_check(ast).ir;
    let models = lower_oven_to_biprocess(&ir).expect("lower");
    let out_msg = models[0]
        .biprocess
        .threads[0]
        .actions
        .iter()
        .find_map(|a| match a {
            BiAction::Out { msg, .. } => Some(msg),
            _ => None,
        })
        .expect("output action");
    assert!(
        !matches!(out_msg.left, Term::DhExp(_, _)),
        "g * x must NOT lower to Term::DhExp, got {:?}",
        out_msg.left
    );
    assert!(
        matches!(out_msg.right, Term::DhExp(_, _)),
        "g ^ x MUST lower to Term::DhExp, got {:?}",
        out_msg.right
    );
    let verdicts = verify_oven_trace_equiv(&ir, &EquivBudget::default()).expect("verify");
    assert!(
        !matches!(verdicts[0].1, EquivVerdict::Equivalent { .. }),
        "diff(g * x, g ^ x) must NEVER be reported Equivalent, got {:?}",
        verdicts[0].1
    );
}

// ============================================================================
// 9. Static-equivalence closure truncation -> Inconclusive (DS:EXT-GW5-134)
// ============================================================================

#[test]
fn b4b_09_static_closure_truncation_returns_inconclusive() {
    // Deep nested pairs exceed max_terms=32 cap during projection closure -> must return Inconclusive.
    let mut nested = Term::fresh("leaf", 0);
    for i in 0..40 {
        nested = Term::pair(Term::fresh(format!("p{i}"), i + 1), nested);
    }
    let res = check_static_equivalence(
        &[nested.clone()],
        &[nested],
        &[],
        false,
        32,
        256,
    );
    assert!(
        matches!(res, StaticEquivResult::Inconclusive { .. }),
        "truncated static-equivalence closure must return Inconclusive, got {res:?}"
    );

    // Must propagate into verify_trace_equivalence as EquivVerdict::Inconclusive.
    let proc = BiProcess::new("TruncatedClosure")
        .with_threads(vec![BiThread::new(
            "A",
            vec![BiAction::Out {
                channel: "net".to_string(),
                msg: BiTerm::same({
                    let mut t = Term::fresh("leaf", 0);
                    for i in 0..40 {
                        t = Term::pair(Term::fresh(format!("q{i}"), i + 1), t);
                    }
                    t
                }),
            }],
        )]);
    let tight_static = EquivBudget {
        max_static_terms: 32,
        max_term_size: 256,
        ..EquivBudget::default()
    };
    let verdict = verify_trace_equivalence(&proc, &tight_static);
    assert!(
        matches!(verdict, EquivVerdict::Inconclusive { .. }),
        "truncated static closure must propagate to EquivVerdict::Inconclusive, got {verdict:?}"
    );
}

// ============================================================================
// 10. Branch-local alpha-renaming (Kimi:RT-3-3) & honest reexecuted_verified
//     (Kimi:RT-3-19)
// ============================================================================

#[test]
fn b4b_10_branch_local_alpha_renaming_and_honest_reexecuted_verified() {
    // Divergent branches binding different local names `a` vs `b` for identical values/nonces
    // must alpha-rename and prove Equivalent instead of false BranchDivergence.
    let alpha_let = r#"
level L1
protocol AlphaLet:
  round 1:
    Alice:
      if diff(0, 1) == 0:
        a = m0
        output a
      else:
        b = m0
        output b
    Alice -> Bob: 0
"#;
    assert!(
        matches!(check_oven_equiv(alpha_let)[0].1, EquivVerdict::Equivalent { .. }),
        "alpha-equivalent Let binders a vs b in divergent branches must be Equivalent"
    );

    let alpha_new = r#"
level L1
protocol AlphaNew:
  round 1:
    Alice:
      if diff(0, 1) == 0:
        a <-$ Z_q
        output a
      else:
        b <-$ Z_q
        output b
    Alice -> Bob: 0
"#;
    assert!(
        matches!(check_oven_equiv(alpha_new)[0].1, EquivVerdict::Equivalent { .. }),
        "alpha-equivalent New binders a vs b in divergent branches must be Equivalent"
    );

    // Differing values under alpha-renamed binders must still be caught as Distinguished.
    let alpha_diff = r#"
level L1
protocol AlphaDiff:
  round 1:
    Alice:
      if diff(0, 1) == 0:
        a = 1
        output a
      else:
        b = 2
        output b
    Alice -> Bob: 0
"#;
    match &check_oven_equiv(alpha_diff)[0].1 {
        EquivVerdict::Distinguished(t) => assert!(t.reexecuted_verified),
        other => panic!("alpha-renamed branches outputting 1 vs 2 must be Distinguished: {other:?}"),
    }

    // reexecute_distinguishing_trace must return false on identical left/right outputs
    // and on processes containing incomplete-lowering sentinels.
    let identical_proc = BiProcess::new("Identical").with_threads(vec![BiThread::new(
        "A",
        vec![BiAction::Out {
            channel: "pub".to_string(),
            msg: BiTerm::pub_const("int:1"),
        }],
    )]);
    let bogus_trace = DistinguishingTrace {
        protocol_name: "Identical".to_string(),
        steps: vec![],
        kind: DistinguishKind::StaticEquivalence(StaticDiffWitness {
            test: RecipeTest::Equality(Recipe::Handle(0), Recipe::pub_const("int:1")),
            left_outcome: "true".to_string(),
            right_outcome: "false".to_string(),
            explanation: "forged".to_string(),
            reexecuted_verified: false,
        }),
        left_frame: vec![Term::pub_const("int:1")],
        right_frame: vec![Term::pub_const("int:1")],
        nodes_explored: 1,
        reexecuted_verified: false,
        summary: "forged".to_string(),
    };
    assert!(
        !reexecute_distinguishing_trace(&identical_proc, &bogus_trace, &EquivBudget::default()),
        "reexecute_distinguishing_trace must reject identical left/right frames"
    );

    let sentinel_proc = BiProcess::new("Sentinel").with_threads(vec![BiThread::new(
        "A",
        vec![BiAction::Out {
            channel: "pub".to_string(),
            msg: BiTerm::diff(Term::pub_const("opaque_call"), Term::pub_const("int:1")),
        }],
    )]);
    let sentinel_trace = DistinguishingTrace {
        protocol_name: "Sentinel".to_string(),
        steps: vec![],
        kind: DistinguishKind::StaticEquivalence(StaticDiffWitness {
            test: RecipeTest::Equality(Recipe::Handle(0), Recipe::pub_const("int:1")),
            left_outcome: "false".to_string(),
            right_outcome: "true".to_string(),
            explanation: "sentinel".to_string(),
            reexecuted_verified: false,
        }),
        left_frame: vec![Term::pub_const("opaque_call")],
        right_frame: vec![Term::pub_const("int:1")],
        nodes_explored: 1,
        reexecuted_verified: false,
        summary: "sentinel".to_string(),
    };
    assert!(
        !reexecute_distinguishing_trace(&sentinel_proc, &sentinel_trace, &EquivBudget::default()),
        "reexecute_distinguishing_trace must reject incomplete-lowering sentinel processes"
    );
}

// ============================================================================
// 11. Batch 4 review remediations (H4, M5, M6, detached-tag AEAD args[4])
// ============================================================================

#[test]
fn b4b_11_h4_impure_calls_never_fold_or_prune_vacuously() {
    for (name, cond) in [
        ("RandEqRand", "rand() == rand()"),
        ("RandXorRandEqZero", "(rand() xor rand()) == 0"),
        ("UnknownFnEq", "unknown_fn(x) == unknown_fn(x)"),
    ] {
        let src = format!(
            r#"
level L1
protocol {name}:
  round 1:
    Alice:
      if {cond}:
        output 0
      else:
        output diff(m0, m1)
    Alice -> Bob: 0
"#
        );
        let verdict = &check_oven_equiv(&src)[0].1;
        assert!(
            !matches!(verdict, EquivVerdict::Equivalent { .. }),
            "{name} ({cond}) must never vacuously return Equivalent, got {verdict:?}"
        );
    }

    let uniform_rand = r#"
level L1
protocol UniformRandBounds:
  round 1:
    Alice:
      x <-$ uniform(rand()..=rand())
      output diff(x, 0)
    Alice -> Bob: 0
"#;
    let ast = parse(uniform_rand).expect("parse UniformRandBounds");
    let ir = lower_and_check(ast).ir;
    let models = lower_oven_to_biprocess(&ir).expect("lower UniformRandBounds");
    assert!(
        models[0]
            .biprocess
            .threads[0]
            .actions
            .iter()
            .any(|a| matches!(a, BiAction::New { var } if var == "x")),
        "uniform(rand()..=rand()) must not collapse to a deterministic Let: {:?}",
        models[0].biprocess.threads[0].actions
    );
    let verdict = &verify_oven_trace_equiv(&ir, &EquivBudget::default()).expect("verify")[0].1;
    assert!(
        !matches!(verdict, EquivVerdict::Equivalent { .. }),
        "uniform(rand()..=rand()) must never vacuously return Equivalent, got {verdict:?}"
    );
}

#[test]
fn b4b_12_m5_user_fn_inlining_uses_defining_scope_and_restores_caller_scope() {
    let src = r#"
level L1
const C = 9

module M:
  const C = 1

  fn helper(x: Int) -> Int:
    return x

  fn get() -> Int:
    return helper(C)

  fn id(x: Int) -> Int:
    return x

protocol DefiningScope:
  round 1:
    Alice:
      output diff(M.get(), 1)
      output diff(M.id(C), 9)
      output diff(C, 9)
    Alice -> Bob: 0
"#;
    let ast = parse(src).expect("parse DefiningScope");
    let ir = lower_and_check(ast).ir;
    let models = lower_oven_to_biprocess(&ir).expect("lower DefiningScope");
    assert!(
        models[0].lowering_incomplete.is_empty(),
        "expected clean lowering, got {:?}",
        models[0].lowering_incomplete
    );
    let first_out = models[0]
        .biprocess
        .threads[0]
        .actions
        .iter()
        .find_map(|a| match a {
            BiAction::Out { msg, .. } => Some(msg),
            _ => None,
        })
        .expect("first output");
    assert_eq!(
        first_out.left,
        Term::pub_const("int:1"),
        "M.get() must resolve C in module M to int:1, got {:?}",
        first_out.left
    );
    let verdict = &verify_oven_trace_equiv(&ir, &EquivBudget::default()).expect("verify")[0].1;
    assert!(
        matches!(verdict, EquivVerdict::Equivalent { .. }),
        "DefiningScope must prove Equivalent, got {verdict:?}"
    );
}

#[test]
fn b4b_13_m6_verify_disambiguation_mac_sig_and_bare() {
    // MAC.verify(key = k, msg = m, tag = t) resolves canonically (not rejected on `tag:` and
    // never lowered to signature `verify`).
    let mac_ok = r#"
level L1
protocol MacVerifyOk:
  round 1:
    Alice:
      k <-$ Z_q
      t = mac(k, m)
      output diff(MAC.verify(key = k, msg = m, tag = t), true)
    Alice -> Bob: 0
"#;
    let ast_ok = parse(mac_ok).expect("parse MacVerifyOk");
    let ir_ok = lower_and_check(ast_ok).ir;
    let models_ok = lower_oven_to_biprocess(&ir_ok).expect("lower MacVerifyOk");
    assert!(
        models_ok[0].lowering_incomplete.is_empty(),
        "MAC.verify with named `tag:` must lower cleanly, got {:?}",
        models_ok[0].lowering_incomplete
    );
    let out_msg = models_ok[0]
        .biprocess
        .threads[0]
        .actions
        .iter()
        .find_map(|a| match a {
            BiAction::Out { msg, .. } => Some(msg),
            _ => None,
        })
        .expect("out msg");
    assert!(
        !matches!(&out_msg.left, Term::App(n, _) if n == "verify"),
        "MAC.verify must not lower to signature `verify`, got {:?}",
        out_msg.left
    );
    assert!(
        matches!(
            verify_oven_trace_equiv(&ir_ok, &EquivBudget::default()).expect("verify")[0].1,
            EquivVerdict::Equivalent { .. }
        ),
        "MAC.verify with matching tag must equal true"
    );

    // MAC.verify with mismatched message must be Distinguished from true.
    let mac_bad = r#"
level L1
protocol MacVerifyBad:
  round 1:
    Alice:
      k <-$ Z_q
      t = mac(k, m1)
      output diff(MAC.verify(key = k, msg = m2, tag = t), true)
    Alice -> Bob: 0
"#;
    assert!(
        matches!(check_oven_equiv(mac_bad)[0].1, EquivVerdict::Distinguished(_)),
        "MAC.verify with wrong message must not equal true"
    );

    // MAC.verify in guard/if condition position.
    let mac_guard = r#"
level L1
protocol MacVerifyGuard:
  round 1:
    Alice:
      k <-$ Z_q
      t = mac(k, m)
      if MAC.verify(tag = t, msg = m, key = k):
        output diff(m0, m1)
      else:
        output 0
    Alice -> Bob: 0
"#;
    assert!(
        matches!(check_oven_equiv(mac_guard)[0].1, EquivVerdict::Distinguished(_)),
        "reordered MAC.verify in if-condition must pass when tag matches and expose leak"
    );

    // Bare Verify(a, b, c) is ambiguous and must fail closed with Inconclusive.
    let bare_verify = r#"
level L1
protocol BareVerify:
  round 1:
    Alice:
      output diff(Verify(a, b, c), true)
    Alice -> Bob: 0
"#;
    assert!(
        matches!(
            check_oven_equiv(bare_verify)[0].1,
            EquivVerdict::Inconclusive { .. }
        ),
        "bare Verify(a, b, c) must return Inconclusive"
    );

    // Detached-tag 5-arg AEAD decryption with `diff` in args[4] must fail closed.
    let detached_diff = r#"
level L1
protocol DetachedTagDiff:
  round 1:
    Alice:
      k <-$ Z_q
      ct = AEAD_Enc(k, n1, ad1, m)
      output diff(AES_GCM.decrypt(k, n1, ad1, ct, diff(t1, t2)), m)
    Alice -> Bob: 0
"#;
    assert!(
        matches!(
            check_oven_equiv(detached_diff)[0].1,
            EquivVerdict::Inconclusive { .. }
        ),
        "5-arg detached-tag decrypt with diff in args[4] must fail closed"
    );
}

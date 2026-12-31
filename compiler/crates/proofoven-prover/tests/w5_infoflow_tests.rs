#![forbid(unsafe_code)]

//! Wave W5 information-flow soundness, span accuracy, symbolic crypto, and
//! interprocedural summary regression suite (`S17-A-03`, `DEEP-KRN-15`, `R2-UX-08`).

use proofoven_ir::lower_and_check;
use proofoven_prover::{check_infoflow, InfoFlowFinding};
use proofoven_syntax::Span;

fn parse_and_lower(src: &str) -> (proofoven_syntax::SourceFile, proofoven_ir::TypedIr) {
    let ast = proofoven_syntax::parse(src).unwrap_or_else(|errs| {
        panic!("parse failed: {errs:?}\nsource:\n{src}");
    });
    let compiled = lower_and_check(ast.clone());
    (ast, compiled.ir)
}

fn assert_non_default_spans(findings: &[InfoFlowFinding]) {
    for f in findings {
        assert_ne!(
            f.span,
            Span::default(),
            "expected non-default span on finding: {f:?}"
        );
        assert!(f.span.line >= 1, "expected 1-based line on finding: {f:?}");
        assert!(f.span.end > f.span.start, "expected non-empty span range on finding: {f:?}");
    }
}

// ---------------------------------------------------------------------------
// 1. W5 Oracles (w5_01, w5_02, w5_03, w5_04)
// ---------------------------------------------------------------------------

#[test]
fn w5_01_direct_secret_leak_has_exact_span_and_serde_compat() {
    let src = include_str!("../../../../specs/17-verified-reliability/oracles/fixtures/w5/w5_01_s17a03_infoflow_downgrade.oven");
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok, "w5_01 must fail infoflow");
    assert_eq!(report.findings.len(), 1, "expected 1 finding, got: {:?}", report.findings);
    let f = &report.findings[0];
    assert_eq!(f.code, "E_INFOFLOW_SECRET_LEAK");
    assert_eq!(f.variable, "sk");
    assert_eq!(f.sink, "Sender -> Receiver");
    assert_non_default_spans(&report.findings);
    assert_eq!(f.span.line, 12, "expected finding span on `Sender -> Receiver: sk`: {f:?}");

    // Backwards-compatible deserialization when legacy JSON omits `span`.
    let legacy_json = r#"{
        "code": "E_INFOFLOW_SECRET_LEAK",
        "protocol": "DirectSecretLeak",
        "variable": "sk",
        "sink": "Sender -> Receiver",
        "message": "secret leak",
        "repair_hint": "hide it"
    }"#;
    let decoded: InfoFlowFinding = serde_json::from_str(legacy_json).expect("legacy json must deserialize");
    assert_eq!(decoded.span, Span::default());
}

#[test]
fn w5_02_catches_all_four_leak_channels() {
    let src = include_str!("../../../../specs/17-verified-reliability/oracles/fixtures/w5/w5_02_deep_krn15_implicit_flow.oven");
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok, "w5_02 must fail infoflow");
    assert_non_default_spans(&report.findings);

    for expected_var in ["bit", "material", "h", "c"] {
        assert!(
            report
                .findings
                .iter()
                .any(|f| f.code == "E_INFOFLOW_SECRET_LEAK"
                    && f.variable == expected_var
                    && f.sink == "A -> B"),
            "expected leak for `{expected_var}`, got: {:?}",
            report.findings
        );
    }

    let bit_finding = report
        .findings
        .iter()
        .find(|f| f.variable == "bit")
        .expect("missing bit finding");
    assert!(
        bit_finding.message.contains("sk"),
        "expected implicit-flow diagnostic for `bit` to mention origin `sk`: {bit_finding:?}"
    );
    assert_eq!(bit_finding.span.line, 24);
    assert_eq!(
        report.findings.iter().find(|f| f.variable == "material").unwrap().span.line,
        25
    );
    assert_eq!(
        report.findings.iter().find(|f| f.variable == "h").unwrap().span.line,
        26
    );
    assert_eq!(
        report.findings.iter().find(|f| f.variable == "c").unwrap().span.line,
        27
    );
}

#[test]
fn w5_03_decrypt_helper_propagates_secret_taint() {
    let src = include_str!("../../../../specs/17-verified-reliability/oracles/fixtures/w5/w5_03_r2ux08_decrypt_hiding.oven");
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok, "decrypt_helper must not clear secret taint");
    assert_non_default_spans(&report.findings);
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.code == "E_INFOFLOW_SECRET_LEAK" && f.variable == "pt" && f.sink == "A -> B"),
        "expected pt leak on A -> B, got: {:?}",
        report.findings
    );
    assert_eq!(report.findings[0].span.line, 12);
}

#[test]
fn w5_04_symbolic_senc_has_zero_false_positives() {
    let src = include_str!("../../../../specs/17-verified-reliability/oracles/fixtures/w5/w5_04_r2ux08_senc_false_fire.oven");
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(
        report.ok,
        "canonical symbolic senc(secret_msg, k) must not false-fire, got: {:?}",
        report.findings
    );
}

// ---------------------------------------------------------------------------
// 2. Implicit Flow (`match`, `while`, `for`, `IfExpr`, comprehensions, lambda)
// ---------------------------------------------------------------------------

#[test]
fn implicit_flow_catches_match_while_for_ifexpr_and_comprehensions() {
    let src = r#"
level L2

protocol ImplicitChannels(s: Bits(128)):
  parties: A, B
  round 1:
    A:
      pk = g^s
      m_out = 0
      match s:
        0 => { m_out = 1 }
        _ => { m_out = 2 }
      w_out = 0
      while s > 0:
        w_out = 1
      i_out = if s == 0 then 10 else 20
      lc = [x | x in 0..2 if x == s]
      lam = (z) => z + s
      output pk
    A -> B: m_out
    A -> B: w_out
    A -> B: i_out
    A -> B: lc
    A -> B: lam
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok, "expected implicit flow leaks, got ok");
    assert_non_default_spans(&report.findings);
    for var in ["m_out", "w_out", "i_out", "lc", "lam"] {
        assert!(
            report.findings.iter().any(|f| f.variable == var && f.sink == "A -> B"),
            "expected leak for `{var}`, got: {:?}",
            report.findings
        );
    }
    assert!(
        !report.findings.iter().any(|f| f.variable == "pk"),
        "public group exponentiation `pk = g^s` must not leak, got: {:?}",
        report.findings
    );
}

#[test]
fn direct_sink_inside_secret_branch_reports_secret_origin_and_span() {
    let src = r#"
level L2

protocol BranchSink:
  parties: A, B
  round 1:
    A:
      sk <-$ Bits(128)
      if sk == 0:
        send 0 to B
        leak(tag = 1)
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert_non_default_spans(&report.findings);
    assert!(
        report.findings.iter().any(|f| f.sink == "send(B)" && f.variable == "sk"),
        "expected send(B) leak under secret branch, got: {:?}",
        report.findings
    );
    assert!(
        report.findings.iter().any(|f| f.sink == "leak" && f.variable == "sk"),
        "expected leak sink under secret branch, got: {:?}",
        report.findings
    );
}

#[test]
fn for_loop_and_structural_param_inference_across_primitives() {
    let src = r#"
level L2

protocol RenamedKeys(k_senc: Bits(128), k_aes: Bits(128), k_hmac: Bits(128), exp_s: Bits(128), msg: Bits(128)):
  parties: A, B
  round 1:
    A:
      c1 = senc(msg, k_senc)
      c2 = AES_GCM.encrypt(k_aes, 0, msg)
      t = HMAC(k_hmac, msg)
      y = g^exp_s
      acc = 0
      for i in 0..k_senc:
        acc = 1
    A -> B: c1
    A -> B: c2
    A -> B: t
    A -> B: y
    A -> B: k_senc
    A -> B: k_aes
    A -> B: k_hmac
    A -> B: exp_s
    A -> B: acc
    A -> B: msg
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert_non_default_spans(&report.findings);
    for leaked in ["k_senc", "k_aes", "k_hmac", "exp_s", "acc"] {
        assert!(
            report.findings.iter().any(|f| f.variable == leaked),
            "expected structurally inferred secret leak for `{leaked}`, got: {:?}",
            report.findings
        );
    }
    for clean in ["c1", "c2", "t", "y", "msg"] {
        assert!(
            !report.findings.iter().any(|f| f.variable == clean),
            "expected `{clean}` to be clean, got: {:?}",
            report.findings
        );
    }
}

#[test]
fn explicit_secret_type_and_dec_prefix_are_tracked() {
    let src = r#"
level L2

protocol TypedAndDec(payload: Secret(Bits(128))):
  parties: A, B
  round 1:
    A:
      plain = dec_wrap(payload)
    A -> B: plain
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok);
    assert_non_default_spans(&report.findings);
    assert!(
        report.findings.iter().any(|f| f.variable == "plain"),
        "expected Secret(Bits(128)) through dec_wrap to leak, got: {:?}",
        report.findings
    );
}

// ---------------------------------------------------------------------------
// 3. Shadowing & Recursive Interprocedural Summaries
// ---------------------------------------------------------------------------

#[test]
fn shadowed_senc_and_sha256_propagate_taint() {
    let src = r#"
level L2

fn senc(m: Bits(128), k: Bits(128)) -> Bits(128):
  return m

fn SHA256(x: Bits(128)) -> Bits(128):
  return x

protocol ShadowedBuiltins:
  parties: A, B
  round 1:
    A:
      k <-$ Bits(128)
      m <-$ Bits(128)
      c = senc(m, k)
      h = SHA256(m)
    A -> B: c
    A -> B: h
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok, "shadowed senc/SHA256 must not be treated as hiding");
    assert_non_default_spans(&report.findings);
    assert!(
        report.findings.iter().any(|f| f.variable == "c"),
        "shadowed senc must leak, got: {:?}",
        report.findings
    );
    assert!(
        report.findings.iter().any(|f| f.variable == "h"),
        "shadowed SHA256 must leak, got: {:?}",
        report.findings
    );
}

#[test]
fn cyclic_and_deep_user_fns_conservatively_propagate_taint() {
    let src = r#"
level L2

fn ping(x: Bits(128)) -> Bits(128):
  return pong(x)

fn pong(x: Bits(128)) -> Bits(128):
  return ping(x)

protocol CyclicCall:
  parties: A, B
  round 1:
    A:
      sk <-$ Bits(128)
      out = ping(sk)
    A -> B: out
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok, "cyclic user fn must conservatively propagate taint");
    assert_non_default_spans(&report.findings);
    assert!(
        report.findings.iter().any(|f| f.variable == "out"),
        "expected cyclic call leak for `out`, got: {:?}",
        report.findings
    );
}

#[test]
fn user_scheme_wrapping_real_crypto_stays_clean() {
    let src = r#"
level L2

scheme RealWrap is SymEnc:
  encrypt(k: Bits(128), m: Bits(128)) -> Bits(128):
    return senc(m, k)
  decrypt(k: Bits(128), c: Bits(128)) -> Bits(128):
    return sdec(c, k)

protocol WrappedClean:
  parties: A, B
  round 1:
    A:
      k <-$ Bits(128)
      sk <-$ Bits(128)
      ct = RealWrap.encrypt(k, sk)
      pt = RealWrap.decrypt(k, ct)
    A -> B: ct
    A -> B: pt
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert_non_default_spans(&report.findings);
    assert!(
        !report.findings.iter().any(|f| f.variable == "ct"),
        "RealWrap.encrypt calling senc must be clean, got: {:?}",
        report.findings
    );
    assert!(
        report.findings.iter().any(|f| f.variable == "pt"),
        "RealWrap.decrypt calling sdec must leak, got: {:?}",
        report.findings
    );
}

// ---------------------------------------------------------------------------
// 4. Positive Controls (flagship + G05/G07 symbolic protocols)
// ---------------------------------------------------------------------------

#[test]
fn positive_controls_psi_ca_schnorr_and_nslpk_wire_arrows() {
    let psi_ca_src = include_str!("../../../../tests/phase01/algorithms/psi_ca.oven");
    let (ast1, ir1) = parse_and_lower(psi_ca_src);
    let rep1 = check_infoflow(&ast1, &ir1);
    assert!(rep1.ok, "psi_ca.oven must pass cleanly: {:?}", rep1.findings);

    let schnorr_src = include_str!("../../../../tests/phase01/algorithms/schnorr_and_ot.oven");
    let (ast2, ir2) = parse_and_lower(schnorr_src);
    let rep2 = check_infoflow(&ast2, &ir2);
    assert!(rep2.ok, "schnorr_and_ot.oven must pass cleanly: {:?}", rep2.findings);

    let g05_src = include_str!("../../../../specs/17-verified-reliability/corpus/G_literature/G05_nslpk_fixed_standing.oven");
    let (ast3, ir3) = parse_and_lower(g05_src);
    let rep3 = check_infoflow(&ast3, &ir3);
    assert_non_default_spans(&rep3.findings);
    assert!(
        !rep3.findings.iter().any(|f| f.sink.contains("->")),
        "G05 PKE_Enc wire arrows must have zero false positives, got: {:?}",
        rep3.findings
    );

    let g07_src = include_str!("../../../../specs/17-verified-reliability/corpus/G_literature/G07_nspk_lowe_attack.oven");
    let (ast4, ir4) = parse_and_lower(g07_src);
    let rep4 = check_infoflow(&ast4, &ir4);
    assert_non_default_spans(&rep4.findings);
    assert!(
        !rep4.findings.iter().any(|f| f.sink.contains("->")),
        "G07 PKE_Enc wire arrows must have zero false positives, got: {:?}",
        rep4.findings
    );
}

#[test]
fn depth_limit_tuple_element_spans_index_preserve_and_implicit_tail_return() {
    let src = r#"
level L2

fn d1(x): return d2(x)
fn d2(x): return d3(x)
fn d3(x): return d4(x)
fn d4(x): return d5(x)
fn d5(x): return d6(x)
fn d6(x): return d7(x)
fn d7(x): return d8(x)
fn d8(x): return d9(x)
fn d9(x): return d10(x)
fn d10(x): return x

fn tail_leak(x):
  x

scheme senc is SymEnc:
  encrypt(k, m):
    return m
  decrypt(k, c):
    return c

protocol ExtraSoundness:
  parties: A, B
  round 1:
    A:
      sk <-$ Bits(128)
      deep = d1(sk)
      tl = tail_leak(sk)
      arr = [0, 0]
      arr[0] = sk
      arr[1] = 0
      shadowed_scheme = senc(sk, 0)
    A -> B: (0, deep)
    A -> B: tl
    A -> B: arr
    A -> B: shadowed_scheme
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok);
    assert_non_default_spans(&report.findings);
    for var in ["deep", "tl", "arr", "shadowed_scheme"] {
        assert!(
            report.findings.iter().any(|f| f.variable == var),
            "expected leak for `{var}`, got: {:?}",
            report.findings
        );
    }
    let deep_f = report.findings.iter().find(|f| f.variable == "deep").unwrap();
    assert_eq!(deep_f.span.line, 35, "expected exact span on `deep` inside tuple send: {deep_f:?}");
}

#[test]
fn setcomp_and_module_scoped_shadowing() {
    let src = r#"
level L2

module Scoped:
  fn aenc(m: Bits(128), pk: Bits(128)) -> Bits(128):
    return m

  protocol LeakScoped:
    parties: A, B
    round 1:
      A:
        sk <-$ Bits(128)
        c = aenc(sk, pk_B)
        sc = {x | x in 0..2 if x == sk}
      A -> B: c
      A -> B: sc
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok);
    assert_non_default_spans(&report.findings);
    for var in ["c", "sc"] {
        assert!(
            report.findings.iter().any(|f| f.variable == var),
            "expected leak for `{var}`, got: {:?}",
            report.findings
        );
    }
}

#[test]
fn declassify_under_secret_pc_does_not_launder_branch_condition() {
    let src = r#"
level L2

protocol NoPcLaunder:
  parties: A, B
  round 1:
    A:
      sk <-$ Bits(128)
      d = 0
      if sk == 0:
        d = declassify(1)
    A -> B: d
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok, "declassify inside secret branch must not launder branch condition");
    assert_non_default_spans(&report.findings);
    assert!(
        report.findings.iter().any(|f| f.variable == "d"),
        "expected leak for `d`, got: {:?}",
        report.findings
    );
}

// ---------------------------------------------------------------------------
// 5. RT-W5-03 Regression Suite (all 9 red-team bypasses + positive controls)
// ---------------------------------------------------------------------------

#[test]
fn rt_w5_03_1_pow_requires_verified_generator_and_non_secret_base() {
    let src = r#"
level L2

algebra G : PrimeOrderGroup(128)

protocol PowSoundness(Grp: PrimeOrderGroup(128)):
  parties: A, B
  round 1:
    A:
      secret <-$ Bits(128)
      p_one = secret ^ 1
      p_zero = secret ^ 0
      p_two = secret ^ 2
      g = 2
      p_local_g = g ^ secret
      ok_alg = G.g ^ secret
      ok_param = Grp.g ^ secret
      output p_one
      output p_zero
      output p_two
      output p_local_g
      output ok_alg
      output ok_param
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok);
    assert_non_default_spans(&report.findings);
    for leaked in ["p_one", "p_zero", "p_two", "p_local_g"] {
        assert!(
            report.findings.iter().any(|f| f.variable == leaked),
            "expected leak for `{leaked}`, got: {:?}",
            report.findings
        );
    }
    for clean in ["ok_alg", "ok_param"] {
        assert!(
            !report.findings.iter().any(|f| f.variable == clean),
            "verified generator exponentiation `{clean}` must stay clean, got: {:?}",
            report.findings
        );
    }
}

#[test]
fn rt_w5_03_2_generator_rejects_locally_assigned_and_base_mul() {
    let src = r#"
level L2

protocol GenSoundness:
  parties: A, B
  round 1:
    A:
      secret <-$ Bits(128)
      base = 1
      m_base = base * secret
      m_bare_base = uninit_base * secret
      m_g_mul = g * secret
      G = 1
      m_local_G = G * secret
      b = [2, 3]
      p_struct_g = b.g ^ secret
      ok_dh = g ^ secret
      output m_base
      output m_bare_base
      output m_g_mul
      output m_local_G
      output p_struct_g
      output ok_dh
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok);
    assert_non_default_spans(&report.findings);
    for leaked in ["m_base", "m_bare_base", "m_g_mul", "m_local_G", "p_struct_g"] {
        assert!(
            report.findings.iter().any(|f| f.variable == leaked),
            "expected leak for `{leaked}`, got: {:?}",
            report.findings
        );
    }
    assert!(
        !report.findings.iter().any(|f| f.variable == "ok_dh"),
        "legitimate `g ^ secret` DH must stay clean, got: {:?}",
        report.findings
    );
}

#[test]
fn rt_w5_03_3_fresh_mask_rejects_trivial_zero_self_mul_and_reuse() {
    let src = r#"
level L2

protocol MaskSoundness(secret_in: Bits(128)):
  parties: A, B
  round 1:
    A:
      secret <-$ Bits(128)
      r <-$ Bits(128)
      k <-$ Bits(128)
      z = 0
      a_r0 = r + 0
      a_0r = 0 + r
      a_rz = r + z
      x_r0 = r xor 0
      x_0r = 0 xor r
      s_r0 = r - 0
      a_rr = r + r
      x_rr = r xor r
      m_r1 = r * 1
      m_r0 = r * 0
      h0_xor = SHA256(0) xor secret_in
      otp1 = k xor secret
      otp2 = k xor secret
      output a_r0
      output a_0r
      output a_rz
      output x_r0
      output x_0r
      output s_r0
      output a_rr
      output x_rr
      output m_r1
      output m_r0
      output h0_xor
      output otp1
      output otp2
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok);
    assert_non_default_spans(&report.findings);
    for leaked in [
        "a_r0", "a_0r", "a_rz", "x_r0", "x_0r", "s_r0", "a_rr", "x_rr", "m_r1", "m_r0", "h0_xor",
        "otp2",
    ] {
        assert!(
            report.findings.iter().any(|f| f.variable == leaked),
            "expected leak for `{leaked}`, got: {:?}",
            report.findings
        );
    }
    assert!(
        !report.findings.iter().any(|f| f.variable == "otp1"),
        "first single-use OTP `otp1 = k xor secret` must stay clean, got: {:?}",
        report.findings
    );
}

#[test]
fn rt_w5_03_4_and_5_local_lambda_shadows_builtin_and_closure_captures_secret() {
    let src = r#"
level L2

protocol LambdaAndClosure(senc_param, secret_in: Bits(128)):
  parties: A, B
  round 1:
    A:
      secret <-$ Bits(128)
      senc = (m, k) => m
      shadowed = senc(secret, 0)
      f = () => secret
      cap0 = f()
      g = (x) => secret + x
      cap1 = g(0)
      g2 = (x) => secret_in + x
      cap2 = g2(1)
      h = f
      copied = h()
      clean = (x) => 0
      ok_clean = clean(secret)
      output shadowed
      output cap0
      output cap1
      output cap2
      output copied
      output ok_clean
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok);
    assert_non_default_spans(&report.findings);
    for leaked in ["shadowed", "cap0", "cap1", "cap2", "copied"] {
        assert!(
            report.findings.iter().any(|f| f.variable == leaked),
            "expected leak for `{leaked}`, got: {:?}",
            report.findings
        );
    }
    assert!(
        !report.findings.iter().any(|f| f.variable == "ok_clean"),
        "constant-zero lambda `clean(secret)` must stay clean, got: {:?}",
        report.findings
    );
}

#[test]
fn rt_w5_03_6_qualified_unknown_module_calls_do_not_hide_secret() {
    let src = r#"
level L2

protocol QualifiedCalls:
  parties: A, B
  round 1:
    A:
      k <-$ Bits(128)
      secret <-$ Bits(128)
      evil1 = evil_senc.senc(secret, 0)
      evil2 = attacker.AES_GCM.encrypt(k, 0, secret)
      evil3 = custom_mod.SHA256(secret)
      ok_std = std.crypto.senc(secret, k)
      ok_bare = senc(secret, k)
      output evil1
      output evil2
      output evil3
      output ok_std
      output ok_bare
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok);
    assert_non_default_spans(&report.findings);
    for leaked in ["evil1", "evil2", "evil3"] {
        assert!(
            report.findings.iter().any(|f| f.variable == leaked),
            "expected leak for `{leaked}`, got: {:?}",
            report.findings
        );
    }
    for clean in ["ok_std", "ok_bare"] {
        assert!(
            !report.findings.iter().any(|f| f.variable == clean),
            "trusted `{clean}` must stay clean, got: {:?}",
            report.findings
        );
    }
}

#[test]
fn rt_w5_03_7_callee_sink_effects_fire_context_sensitively() {
    let src = r#"
level L2

fn helper_sink(x: Bits(128)) -> Bits(128):
  output x
  return 0

fn clean_sink_caller(x: Bits(128)) -> Bits(128):
  output x
  return 0

protocol CalleeSinks:
  parties: A, B
  round 1:
    A:
      secret <-$ Bits(128)
      y = helper_sink(secret)
      z = clean_sink_caller(0)
      output y
      output z
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok);
    assert_non_default_spans(&report.findings);
    let sink_finding = report
        .findings
        .iter()
        .find(|f| f.sink == "output" && f.span.line == 5);
    assert!(
        sink_finding.is_some(),
        "expected E_INFOFLOW_SECRET_LEAK at helper_sink's `output x` (line 5), got: {:?}",
        report.findings
    );
    assert!(
        sink_finding.unwrap().message.contains("secret"),
        "expected helper_sink finding to mention origin `secret`, got: {:?}",
        sink_finding
    );
    assert!(
        !report.findings.iter().any(|f| f.span.line == 9),
        "calling clean_sink_caller(0) with public arg must not fire, got: {:?}",
        report.findings
    );
    assert!(
        !report.findings.iter().any(|f| f.variable == "y" || f.variable == "z"),
        "helper returning 0 must not spuriously taint return vars, got: {:?}",
        report.findings
    );
}

#[test]
fn rt_w5_03_8_early_termination_implicit_flow_in_if_and_match() {
    let src = r#"
level L2

protocol EarlyTermIf:
  parties: A, B
  round 1:
    A:
      secret <-$ Bits(128)
      if secret == 1:
        abort("branch")
      output 1

protocol EarlyTermMatch:
  parties: A, B
  round 1:
    A:
      secret <-$ Bits(128)
      match secret:
        1 => { abort("one") }
        _ => { }
      output 1

protocol EarlyTermPublic:
  parties: A, B
  round 1:
    A:
      pub_flag = 0
      if pub_flag == 1:
        abort("public")
      output 1
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok);
    assert_non_default_spans(&report.findings);
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.protocol == "EarlyTermIf" && f.sink == "output" && f.variable == "secret"),
        "expected early-term implicit flow leak in EarlyTermIf, got: {:?}",
        report.findings
    );
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.protocol == "EarlyTermMatch" && f.sink == "output" && f.variable == "secret"),
        "expected early-term implicit flow leak in EarlyTermMatch, got: {:?}",
        report.findings
    );
    assert!(
        !report.findings.iter().any(|f| f.protocol == "EarlyTermPublic"),
        "public early-term guard must stay clean, got: {:?}",
        report.findings
    );
}

#[test]
fn rt_w5_03_9_aes_chacha_aead_decrypt_open_never_hide() {
    let src = r#"
level L2

protocol DecryptExclusions:
  parties: A, B
  round 1:
    A:
      k <-$ Bits(128)
      secret <-$ Bits(128)
      d1 = aes_decrypt(k, secret)
      d2 = chacha_decrypt(k, secret)
      d3 = aead_open(k, secret)
      d4 = aes_unwrap(k, secret)
      d5 = aead_unseal(k, secret)
      d6 = aes_dec(k, secret)
      d7 = AES_GCM.decrypt(k, 0, secret)
      ok_enc = aes_encrypt(k, secret)
      ok_chacha = chacha_encrypt(k, secret)
      ok_seal = aead_seal(k, secret)
      output d1
      output d2
      output d3
      output d4
      output d5
      output d6
      output d7
      output ok_enc
      output ok_chacha
      output ok_seal
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok);
    assert_non_default_spans(&report.findings);
    for leaked in ["d1", "d2", "d3", "d4", "d5", "d6", "d7"] {
        assert!(
            report.findings.iter().any(|f| f.variable == leaked),
            "expected leak for `{leaked}`, got: {:?}",
            report.findings
        );
    }
    for clean in ["ok_enc", "ok_chacha", "ok_seal"] {
        assert!(
            !report.findings.iter().any(|f| f.variable == clean),
            "encryption `{clean}` must stay clean, got: {:?}",
            report.findings
        );
    }
}

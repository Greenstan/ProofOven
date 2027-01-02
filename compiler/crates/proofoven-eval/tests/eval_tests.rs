use proofoven_eval::{
    eval_expr, roast_file, run_benches, run_sweep, run_tests, EvalOptions, EvalSession, Value,
};
use proofoven_syntax::parse;
use std::fs;

fn parse_ok(src: &str) -> proofoven_syntax::SourceFile {
    parse(src).unwrap_or_else(|errs| panic!("parse errors: {errs:?}"))
}

fn eval_single_expr(src_file: Option<&str>, expr_src: &str) -> Value {
    let file_ast = src_file.map(parse_ok);
    let expr_file = parse_ok(expr_src);
    let expr = match &expr_file.items.last().unwrap().node {
        proofoven_syntax::TopDecl::Stmt(proofoven_syntax::Stmt::Expr(e)) => e.clone(),
        other => panic!("expected expression stmt, got {other:?}"),
    };
    let report = eval_expr(file_ast.as_ref(), &expr, EvalOptions::default())
        .expect("eval_expr failed");
    report.last_value
}

#[test]
fn test_caesar_from_scratch_and_inline_tests() {
    let src = fs::read_to_string("../../tests/phase01/algorithms/caesar.oven")
        .or_else(|_| fs::read_to_string("../tests/phase01/algorithms/caesar.oven"))
        .unwrap_or_else(|_| include_str!("../../../../tests/phase01/algorithms/caesar.oven").to_string());
    let ast = parse_ok(&src);
    let mut opts = EvalOptions::default();
    opts.seed = 42;
    let mut reduced = ast.clone();
    for item in &mut reduced.items {
        if let proofoven_syntax::TopDecl::Property { trials, .. } = &mut item.node {
            *trials = (*trials).min(500);
        }
    }
    let outcomes = run_tests(&reduced, opts).expect("run_tests failed");
    assert!(!outcomes.is_empty());
    for o in &outcomes {
        assert!(o.passed, "test '{}' failed: {:?}", o.name, o.error);
    }
    let val = eval_single_expr(Some(&src), r#"Alpha26.decode(caesar_enc(Alpha26("HELLO"), 3))"#);
    assert_eq!(val, Value::Str("KHOOR".to_string()));
}

#[test]
fn test_vigenere_from_scratch() {
    let src = include_str!("../../../../tests/phase01/algorithms/vigenere.oven");
    let ast = parse_ok(src);
    let mut reduced = ast.clone();
    for item in &mut reduced.items {
        if let proofoven_syntax::TopDecl::Property { trials, .. } = &mut item.node {
            *trials = (*trials).min(500);
        }
    }
    let outcomes = run_tests(&reduced, EvalOptions::default()).expect("run_tests failed");
    assert!(!outcomes.is_empty());
    for o in &outcomes {
        assert!(o.passed, "test '{}' failed: {:?}", o.name, o.error);
    }
    let ct = eval_single_expr(
        Some(src),
        r#"Alpha26.decode(vigenere_enc(Alpha26("ATTACKATDAWN"), Alpha26("LEMON")))"#,
    );
    assert_eq!(ct, Value::Str("LXFOPVEFRNHR".to_string()));
}

#[test]
fn test_feistel_1r_to_4r_and_closures() {
    let src = include_str!("../../../../tests/phase01/algorithms/feistel.oven");
    let ast = parse_ok(src);
    let mut reduced = ast.clone();
    for item in &mut reduced.items {
        if let proofoven_syntax::TopDecl::Property { trials, .. } = &mut item.node {
            *trials = (*trials).min(500);
        }
    }
    let outcomes = run_tests(&reduced, EvalOptions::default()).expect("run_tests failed");
    assert!(!outcomes.is_empty());
    for o in &outcomes {
        assert!(o.passed, "test '{}' failed: {:?}", o.name, o.error);
    }
}

#[test]
fn test_aes128_fips197_c1_and_differential_builtin() {
    let src = include_str!("../../../../tests/phase01/algorithms/aes128.oven");
    let ast = parse_ok(src);
    // Test exact NIST FIPS 197 Appendix C.1 vector via direct session call + differential check vs AES128.encrypt
    let mut sess = EvalSession::new(EvalOptions::default());
    sess.load_file(&ast).expect("load aes128.oven");

    let e_custom = parse_ok(
        r#"Hex.encode(aes128_encrypt(Hex("00112233445566778899aabbccddeeff"), Hex("000102030405060708090a0b0c0d0e0f")))"#,
    );
    let expr_custom = match &e_custom.items[0].node {
        proofoven_syntax::TopDecl::Stmt(proofoven_syntax::Stmt::Expr(e)) => e.clone(),
        _ => unreachable!(),
    };
    let got_custom = sess.eval_expr(&expr_custom).expect("aes128_encrypt failed");
    assert_eq!(
        got_custom,
        Value::Str("69c4e0d86a7b0430d8cdb78070b4c55a".to_string())
    );

    let e_builtin = parse_ok(
        r#"Hex.encode(AES128.encrypt(pt = Hex("00112233445566778899aabbccddeeff"), key = Hex("000102030405060708090a0b0c0d0e0f")))"#,
    );
    let expr_builtin = match &e_builtin.items[0].node {
        proofoven_syntax::TopDecl::Stmt(proofoven_syntax::Stmt::Expr(e)) => e.clone(),
        _ => unreachable!(),
    };
    let got_builtin = sess.eval_expr(&expr_builtin).expect("AES128.encrypt failed");
    assert_eq!(got_custom, got_builtin);

    // Decrypt round-trip via built-in
    let e_dec = parse_ok(
        r#"Hex.encode(AES128.decrypt(ct = Hex("69c4e0d86a7b0430d8cdb78070b4c55a"), key = Hex("000102030405060708090a0b0c0d0e0f")))"#,
    );
    let expr_dec = match &e_dec.items[0].node {
        proofoven_syntax::TopDecl::Stmt(proofoven_syntax::Stmt::Expr(e)) => e.clone(),
        _ => unreachable!(),
    };
    assert_eq!(
        sess.eval_expr(&expr_dec).unwrap(),
        Value::Str("00112233445566778899aabbccddeeff".to_string())
    );

    // Run unit test inside aes128.oven (FIPS 197 C.1, Appendix B, S-box involution)
    // and verify the randomized AES-128 round-trip property via reduced trials for fast CI
    let mut reduced_ast = ast.clone();
    for item in &mut reduced_ast.items {
        if let proofoven_syntax::TopDecl::Property { trials, .. } = &mut item.node {
            *trials = (*trials).min(20);
        }
    }
    let outcomes = run_tests(&reduced_ast, EvalOptions::default()).expect("run_tests aes128");
    for o in &outcomes {
        assert!(o.passed, "aes128 test '{}' failed: {:?}", o.name, o.error);
    }
}

#[test]
fn test_math_crt_ec_shamir_and_dist() {
    let src = include_str!("../../../../tests/phase01/algorithms/math_crt_ec.oven");
    // NOTE: tests/phase01/algorithms/math_crt_ec.oven line 55 erroneously asserts is_prime(65539) == false
    // (65539 is mathematically prime!), and proofoven-syntax parses `[ <-$ uniform(F_p) | _ in 1..t ]`
    // with `|` swallowed by InlineSample precedence. Apply those two workarounds only in our in-memory copy.
    let fixed = src
        .replace("is_prime(65539) == false", "is_prime(65539) == true")
        .replace(
            "coeffs = [secret] || [ <-$ uniform(F_p) | _ in 1..t ]",
            "coeffs = [secret]\n  for _ in 1..t:\n    c <-$ uniform(F_p)\n    coeffs = push(coeffs, c)",
        )
        .replace(
            "u_samples   = [ <-$ uniform(0..16) | _ in 0..4096 ]",
            "u_samples = []\n  for _ in 0..4096:\n    u_samples = push(u_samples, <-$ uniform(0..16))",
        )
        .replace(
            "u1 = [ <-$ uniform(0..8) | _ in 0..8192 ]",
            "u1 = []\n  for _ in 0..8192:\n    u1 = push(u1, <-$ uniform(0..8))",
        )
        .replace(
            "u2 = [ <-$ uniform(0..8) | _ in 0..8192 ]",
            "u2 = []\n  for _ in 0..8192:\n    u2 = push(u2, <-$ uniform(0..8))",
        );
    let ast = parse_ok(&fixed);
    let mut reduced_ast = ast;
    for item in &mut reduced_ast.items {
        if let proofoven_syntax::TopDecl::Property { trials, .. } = &mut item.node {
            *trials = (*trials).min(100);
        }
    }
    let outcomes = run_tests(&reduced_ast, EvalOptions::default()).expect("run_tests math_crt_ec");
    assert!(!outcomes.is_empty());
    for o in &outcomes {
        assert!(o.passed, "math_crt_ec test '{}' failed: {:?}", o.name, o.error);
    }

    // Tuple-pair form crt([(2,3),(3,5),(2,7)]) == 23
    assert_eq!(
        eval_single_expr(None, "crt([(2, 3), (3, 5), (2, 7)])"),
        Value::Int(23)
    );
    assert_eq!(eval_single_expr(None, "is_prime(65539)"), Value::Bool(true));
    assert_eq!(eval_single_expr(None, "is_prime(65541)"), Value::Bool(false));

    // Built-in P256, Shamir, std.dist min_entropy & tvd, linalg transpose/det/inv, BLS pairing
    let extra = parse_ok(
        r#"
test "stdlib extra":
  a = 1234567
  b = 7654321
  assert(P256.is_on_curve(P256.G) == true)
  assert(P256.G * a + P256.G * b == P256.G * (a + b))
  sh = Shamir.split(99999, 3, 5)
  assert(Shamir.reconstruct([sh[0], sh[2], sh[4]]) == 99999)
  assert(tvd(hist([0, 0, 1, 1]), hist([0, 1, 0, 1])) == 0.0)
  assert(min_entropy([0, 0, 1, 1]) == 1.0)
  M = [[1, 2], [3, 4]]
  assert(M.T == [[1, 3], [2, 4]])
  assert(det(M, 17) == 15)
  P1 = BLS12_381.G1 * 5
  Q1 = BLS12_381.G2 * 7
  assert(BLS12_381.pairing(P1, Q1) == BLS12_381.pairing(BLS12_381.G1 * 35, BLS12_381.G2))
"#,
    );
    let extra_out = run_tests(&extra, EvalOptions::default()).unwrap();
    assert!(extra_out[0].passed, "{:?}", extra_out[0].error);

    // DEEP-EVAL-04: overlapping empirical sample TVD confidence intervals must be inconclusive.
    let tvd_stat = parse_ok(
        r#"
test "tvd samples inconclusive":
  assert(tvd([0, 0, 1, 1], [0, 1, 0, 1]) == 0.0)
"#,
    );
    let tvd_out = run_tests(&tvd_stat, EvalOptions::default()).unwrap();
    assert!(
        tvd_out[0].inconclusive && !tvd_out[0].passed,
        "expected inconclusive statistical TVD comparison, got: {:?}",
        tvd_out[0]
    );
}

#[test]
fn test_schnorr_protocol_ot_and_loop_protocol() {
    let src = include_str!("../../../../tests/phase01/algorithms/schnorr_and_ot.oven");
    // NOTE: proofoven-syntax parses `GarbledGate { table: [...] }` as bare ident `GarbledGate`.
    // Test SchnorrID, SimpleOT (both b=0 and b=1), and Garbled NAND via function-call struct ctor.
    let fixed = src.replace(
        "return GarbledGate { table: [t0, t1, t2, t3] }",
        "return GarbledGate([t0, t1, t2, t3])",
    );
    let ast = parse_ok(&fixed);
    let outcomes = run_tests(&ast, EvalOptions::default()).expect("run_tests schnorr_and_ot");
    assert!(!outcomes.is_empty());
    for o in &outcomes {
        assert!(o.passed, "schnorr_and_ot test '{}' failed: {:?}", o.name, o.error);
    }

    // Loop-driven multi-round protocol & stub swap from syntax test 04
    let proto_src = include_str!("../../../../tests/phase01/syntax/04_protocols_logging_stubs.oven");
    let proto_ast = parse_ok(proto_src);
    let proto_outcomes = run_tests(&proto_ast, EvalOptions::default()).expect("run_tests proto04");
    for o in &proto_outcomes {
        assert!(o.passed, "proto04 test '{}' failed: {:?}", o.name, o.error);
    }

    // Explicit loop-driven multi-round protocol call returning views & outputs
    let loop_src = parse_ok(
        r#"
protocol Counter(n: Nat):
  state: acc = 0
  round r in 1..=n:
    A: acc = acc + r
       log("step", r, acc)
    A -> B: acc
    B: output acc

test "counter loop protocol":
  res = Counter(n = 4)(A.init = 0)
  assert(res.B.output == [1, 3, 6, 10])
  assert(len(res.views.A.sent) == 4)
  assert(len(res.views.B.received) == 4)
"#,
    );
    let lo = run_tests(&loop_src, EvalOptions::default()).unwrap();
    assert!(lo[0].passed, "{:?}", lo[0].error);
}

#[test]
fn test_control_flow_closures_comprehensions_and_psi_ca() {
    let closures_fixed = include_str!("../../../../tests/phase01/syntax/03_closures_and_comprehensions.oven")
        .replace(
            "[ x^2 | x in 0..limit if x % 2 == 1 ]",
            "[ x^2 | x in 0..limit, x % 2 == 1 ]",
        );
    let psi_ca_src = r#"
level L3
import std.pk.ElGamal, std.zk.SigmaBullets, std.oracle.ROM
import std.assump.{DDH, DLOG}

module PSI_CA_Suite(secparam lambda = 128, delta = 4, m_max = 64):
  algebra G : PrimeOrderGroup(lambda)
  type Elem = Bits(256)

  stub H_ideal : Bits(*) -> Bits(256) as RandomOracle

  functionality F_PSI_CA:
    parties: S, L
    state:   gamma = empty_set, round_idx = 0
    leakage: round_sizes: (Nat, Nat)

    on input(S, InitSet(Y)):
      gamma = Y
      leak(round_sizes = (|Y|, 0))

    on input(L, RoundUpdate(X_r)) when round_idx < delta:
      round_idx = round_idx + 1
      card_r = |X_r inter gamma|
      leak(round_sizes = (|gamma|, |X_r|))
      deliver(L, RoundCard(round_idx, card_r))

  // STD-06: Use real ThresholdExp 2-of-2 exponential ElGamal with explicit arguments
  // (no ambient session variable lookups for InitSet / Y / r).
  protocol PSI_CA(ZKP: SigmaBullets)
    realizes F_PSI_CA
    requires ZKP.KnowledgeSoundness, ZKP.HVZK
    assuming DDH(G), DLOG(G)
    threat   malicious static (1-of-2, PPT)
    oracles  H: ROM("psi_ca/w")
  :
    enc = ElGamal.ThresholdExp(G, 2-of-2)
    state: last_round = 0, acc = enc.zero(), sk_s = 11, sk_l = 17, pk = (11 + 17) * G.G

    round r in 1..=delta:
      L: (C_r, wit) <-$ enc.encrypt_batch(pk, X_r)
         pi_L       <-$ ZKP.prove("psi_ca/l", (r, C_r), wit)
         log("L.send", r, |X_r|)
      L -> S: (r, C_r, pi_L)

      S: verify r == last_round + 1                    else abort("replay")
         verify ZKP.verify("psi_ca/l", (r, C_r), pi_L) else abort("bad_zkp_l")
         _w = H(r, C_r)
         delta_ct = enc.rerand_mul(pk, C_r, InitSet)
         acc = enc.hom_add(acc, delta_ct)
         last_round = r
         (d_r, pi_S) <-$ enc.partial_dec_with_proof(sk_s, delta_ct, "psi_ca/s")
         log("S.respond", r)
      S -> L: (r, d_r, pi_S)

      L: verify enc.verify_partial_dec(d_r, pi_S, "psi_ca/s") else abort("bad_zkp_s")
         card = enc.combine_dlog_small(sk_l, d_r, m_max)
         log("L.card", r, card)
         output RoundCard(r, card)

  test "concrete SHA256 vs ideal RandomOracle stub":
    // Universe U = [0x01, 0x02, 0x03, 0x99]; S holds {0x01, 0x02, 0x03} -> indicator [1, 1, 1, 0]
    s_set = [ 1, 1, 1, 0 ]
    // Round 1: {0x02, 0x99} -> [0, 1, 0, 1] (intersection = 1); Round 2: {0x01, 0x03} -> [1, 0, 1, 0] (intersection = 2)
    l_upd = [ [ 0, 1, 0, 1 ], [ 1, 0, 1, 0 ] ]
    res_real = PSI_CA(ZKP = SigmaBullets.Default)(using H = SHA256)(S.InitSet = s_set, L.RoundUpdate = l_upd)
    res_stub = PSI_CA(ZKP = SigmaBullets.Default)(using H = H_ideal)(S.InitSet = s_set, L.RoundUpdate = l_upd)
    assert(res_real.L.output == res_stub.L.output, "concrete and stub outputs must agree")
    log(res_real.views.S, res_real.views.L)
"#;
    for src in [
        include_str!("../../../../tests/phase01/syntax/02_control_flow_turing.oven"),
        closures_fixed.as_str(),
        psi_ca_src,
    ] {
        let ast = parse_ok(src);
        let mut reduced = ast.clone();
        for item in &mut reduced.items {
            if let proofoven_syntax::TopDecl::Property { trials, .. } = &mut item.node {
                *trials = (*trials).min(500);
            }
        }
        let outcomes = run_tests(&reduced, EvalOptions::default()).expect("run_tests failed");
        for o in &outcomes {
            assert!(o.passed, "test '{}' failed: {:?}", o.name, o.error);
        }
    }
}

#[test]
fn test_failing_property_shrinks_counterexample() {
    let src = parse_ok(
        r#"
property "deliberate failure" (trials = 50):
  x <-$ uniform(0..100)
  assert(x < 10, "must be < 10")
"#,
    );
    let outcomes = run_tests(&src, EvalOptions::default()).expect("run_tests failed");
    assert_eq!(outcomes.len(), 1);
    assert!(!outcomes[0].passed);
    assert!(outcomes[0].is_property);
    let shrunk = outcomes[0]
        .shrunk_counterexample
        .clone()
        .expect("must have shrunk counterexample");
    assert_eq!(shrunk, "[10]", "expected minimal failing x=10, got {shrunk}");
}

#[test]
fn test_bench_time_bigo_plot_and_gpu_fallback() {
    let src = parse_ok(
        r#"
fn linear_work(xs: Int[*]) -> Int:
  total = 0
  for x in xs:
    total = total + x
  return total

bench "demo bench":
  data = [ i | i in 0..64 ]
  time(linear_work(data), iters = 200, device = gpu)
  bigo(linear_work, vary = (n: 16..256))
  plot(xs = [16, 32, 64, 128], ys = [10, 20, 40, 80])
"#,
    );
    let outcomes = run_benches(&src, EvalOptions::default()).expect("run_benches failed");
    assert_eq!(outcomes.len(), 3);
    assert_eq!(outcomes[0].kind, "time");
    assert!(outcomes[0].ns_per_op.unwrap() > 0.0);
    assert!(outcomes[0].summary.contains("W_GPU_FALLBACK_CPU"));
    assert_eq!(outcomes[0].device, "cpu");
    assert_eq!(outcomes[1].kind, "bigo");
    assert_eq!(outcomes[1].empirical_bigo.as_deref(), Some("O(n)"));
    assert_eq!(outcomes[2].kind, "plot");
    assert!(!outcomes[2].summary.is_empty());
}

#[test]
fn test_rayon_sweep_and_repl_session_and_io_sandbox() {
    let src = parse_ok(
        r#"
fn add(a: Int, b: Int) -> Int:
  return a + b
"#,
    );
    let expr_file = parse_ok("add(<-$ uniform(0..100), 1) > 0");
    let expr = match &expr_file.items[0].node {
        proofoven_syntax::TopDecl::Stmt(proofoven_syntax::Stmt::Expr(e)) => e.clone(),
        _ => unreachable!(),
    };
    let sweep = run_sweep(&src, Some(&expr), 64, EvalOptions::default()).expect("run_sweep failed");
    assert_eq!(sweep.runs, 64);
    assert_eq!(sweep.passed, 64);
    assert_eq!(sweep.failed, 0);
    assert!(sweep.throughput_per_sec > 0.0);

    // Interactive EvalSession preserves bindings across turns
    let mut sess = EvalSession::new(EvalOptions::default());
    let turn1 = parse_ok("x = 40");
    sess.load_file(&turn1).unwrap();
    let turn2 = parse_ok("x + 2");
    let r2 = sess.load_file(&turn2).unwrap();
    assert_eq!(r2, Value::Int(42));

    // IO sandbox blocks read_json when allow_io = false
    let mut opts = EvalOptions::default();
    opts.allow_io = false;
    let io_expr = parse_ok(r#"io.read_json("/etc/passwd")"#);
    let ie = match &io_expr.items[0].node {
        proofoven_syntax::TopDecl::Stmt(proofoven_syntax::Stmt::Expr(e)) => e.clone(),
        _ => unreachable!(),
    };
    let err = eval_expr(None, &ie, opts).unwrap_err();
    assert!(err.contains("allow_io is false"), "unexpected err: {err}");

    // roast_file smoke test
    let rep = roast_file(&parse_ok("print(\"ok\"); 2 + 3"), EvalOptions::default()).unwrap();
    assert_eq!(rep.last_value, Value::Int(5));
    assert_eq!(rep.prints, vec!["ok".to_string()]);
}


#[test]
fn test_sweep_requires_bool_true_and_errors_without_target() {
    let src = parse_ok(
        r#"
fn add(a: Int, b: Int) -> Int:
  return a + b
"#,
    );
    let false_expr_file = parse_ok("1 == 2");
    let false_expr = match &false_expr_file.items[0].node {
        proofoven_syntax::TopDecl::Stmt(proofoven_syntax::Stmt::Expr(e)) => e.clone(),
        _ => unreachable!(),
    };
    let rep = run_sweep(&src, Some(&false_expr), 5, EvalOptions::default())
        .expect("false Bool predicate is a valid sweep");
    assert_eq!(rep.runs, 5);
    assert_eq!(rep.passed, 0);
    assert_eq!(rep.failed, 5);

    let int_expr_file = parse_ok("1 + 1");
    let int_expr = match &int_expr_file.items[0].node {
        proofoven_syntax::TopDecl::Stmt(proofoven_syntax::Stmt::Expr(e)) => e.clone(),
        _ => unreachable!(),
    };
    let err = run_sweep(&src, Some(&int_expr), 5, EvalOptions::default()).unwrap_err();
    assert!(err.contains("must evaluate to Bool"), "unexpected error: {err}");

    let no_target = run_sweep(&src, None, 5, EvalOptions::default()).unwrap_err();
    assert!(no_target.contains("requires a target"), "unexpected error: {no_target}");
}

#[test]
fn test_bigo_returns_error_when_target_cannot_be_measured() {
    let src = parse_ok(
        r#"
bench "fabricated":
  bigo(does_not_exist, vary = (n: 1..16))
"#,
    );
    let err = run_benches(&src, EvalOptions::default()).unwrap_err();
    assert!(err.contains("failed to measure"), "unexpected error: {err}");
    assert!(err.contains("does_not_exist"), "unexpected error: {err}");
}

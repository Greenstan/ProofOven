#![forbid(unsafe_code)]

//! Spec 16 Wave S6 (EV-01/EV-03/EV-04) evaluator-semantics regressions.

use proofoven_eval::stdlib::dist;
use proofoven_eval::{eval_expr, roast_file, roast_file_ast_only, run_tests, EvalOptions, Value};
use proofoven_syntax::{parse, parse_expr};

fn eval_expr_src(src: &str, opts: EvalOptions) -> Value {
    let ast = parse("").unwrap();
    let expr = parse_expr(src).unwrap();
    eval_expr(Some(&ast), &expr, opts).unwrap().last_value
}

#[test]
fn ev01_pr_and_tvd_report_confidence_intervals_and_insufficient_samples() {
    let mut opts = EvalOptions::default();
    opts.seed = 7;
    opts.default_property_trials = Some(4_000);
    let v = eval_expr_src("Pr[(<-$ uniform(0..2)) == 0]", opts);
    let iv = dist::statistical_interval(&v).expect("Pr must return a statistical interval");
    assert_eq!(iv.kind, "probability");
    assert_eq!(iv.trials, 4_000);
    assert!((iv.confidence - 0.95).abs() < 1e-9);
    assert!(iv.lower <= iv.estimate && iv.estimate <= iv.upper, "{iv:?}");
    // A fair coin must be estimated near 1/2 (it silently reported 0 before CHK-07, when
    // the event compared the distribution object itself with 0).
    assert!(iv.lower < 0.5 && 0.5 < iv.upper, "fair coin CI must contain 1/2: {iv:?}");
    assert!((iv.estimate - 0.5).abs() < 0.05, "{iv:?}");

    // Exact small-domain Bernoulli event must not collapse to 0 because p < 1/trials.
    let exact = eval_expr_src("Pr[bernoulli(0.000001)]", EvalOptions::default());
    let eiv = dist::statistical_interval(&exact).expect("exact Bernoulli interval");
    assert!(eiv.exact);
    assert!((eiv.estimate - 1e-6).abs() < 1e-12);
    assert_eq!(eiv.lower, eiv.estimate);
    assert_eq!(eiv.upper, eiv.estimate);

    // Rare under-sampled event -> 0 hits, flagged insufficient samples with Wilson CI.
    let mut rare_opts = EvalOptions::default();
    rare_opts.seed = 11;
    rare_opts.default_property_trials = Some(50);
    let rare = eval_expr_src("Pr[(<-$ uniform(1..1000000)) == 1]", rare_opts);
    let riv = dist::statistical_interval(&rare).expect("rare interval");
    assert!(!riv.sufficient, "0 hits in 50 trials must be insufficient samples");
    assert!(riv.upper > 0.0);

    // Sample-list TVD is a statistical test with a bootstrap CI; probability maps stay exact.
    let tv = eval_expr_src(
        "tvd([0,0,1,1], [0,1,0,1])",
        EvalOptions::default(),
    );
    let tiv = dist::statistical_interval(&tv).expect("tvd(samples) returns statistical interval");
    assert_eq!(tiv.kind, "tvd");
    assert_eq!(tiv.estimate, 0.0);
    assert!(tiv.upper >= tiv.lower);

    // The manifest fixture reports statistical feedback without a hard FAILED verdict.
    let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let fixture = root.join("specs/16-soundness-remediation/fixtures/ev01_monte_carlo_1000.oven");
    let src = std::fs::read_to_string(&fixture).unwrap();
    let ast = parse(&src).unwrap();
    let outcomes = run_tests(&ast, EvalOptions::default()).unwrap();
    assert!(outcomes.iter().all(|o| !o.passed || o.inconclusive || o.name == "tiny prob"));
    assert!(outcomes.iter().any(|o| o.inconclusive));
    assert!(outcomes.iter().all(|o| !o.error.as_deref().is_some_and(|e| e.contains("FAILED"))));
}

#[test]
fn ev03_random_inputs_are_type_true_and_not_four_digit_shrunk() {
    let src = r#"
protocol ShapeEcho():
  round 1:
    P:
      res_tuple = (sk, tag, bits8, items, elems)
      output res_tuple

scenario "shape_sc" for ShapeEcho() [seed = 0x1234]:
  inputs:
    P.sk = 5
    P.tag = 0x01020304:32
    P.bits8 = 0x12:8
    P.items = [1, 2, 3]
    P.elems = {10, 20, 30, 40}
  parties: P honest
  step round 1
  expect: no_abort
"#;
    let ast = parse(src).unwrap();
    let mut opts = EvalOptions::default();
    opts.scenario_filter = Some("shape_sc".into());
    opts.random_inputs = true;
    opts.seed = 777;
    let rep = roast_file(&ast, opts.clone()).expect("randomized scenario");
    let Value::Map(top) = &rep.last_value else { panic!("expected map") };
    let Value::Map(pmap) = top.get("P").unwrap() else { panic!("expected party map") };
    let Some(Value::Tuple(parts)) = pmap.get("output") else { panic!("expected tuple") };
    match &parts[0] {
        // Int uses the full type domain, not 1..10000.
        Value::Int(n) => assert!(*n >= 0 && *n > 9_999, "shrunk key: {n}"),
        other => panic!("expected Int, got {other:?}"),
    }
    match &parts[1] {
        Value::Bits { width, bytes } => {
            assert_eq!(*width, 32, "Bits(32) width preserved");
            assert_eq!(bytes.len(), 4, "Bits(32) byte length preserved");
        }
        other => panic!("expected Bits(32), got {other:?}"),
    }
    match &parts[2] {
        Value::Bits { width, bytes } => {
            assert_eq!(*width, 8, "Bits(8) width preserved");
            assert_eq!(bytes.len(), 1, "Bits(8) byte length preserved");
        }
        other => panic!("expected Bits(8), got {other:?}"),
    }
    match &parts[3] {
        Value::List(xs) => assert_eq!(xs.len(), 3),
        other => panic!("expected List(3), got {other:?}"),
    }
    match &parts[4] {
        Value::Set(xs) => assert_eq!(xs.len(), 4),
        other => panic!("expected Set(4), got {other:?}"),
    }
    // Determinism: same seed yields identical randomized inputs.
    let rep2 = roast_file(&ast, opts).expect("repeat randomized scenario");
    assert_eq!(rep.last_value, rep2.last_value);

    // EC points sample a full scalar domain, not 1..10000 multiples of the input point.
    let ec_src = r#"
protocol ECIn():
  round 1:
    P: output pk
scenario "ec_sc" for ECIn() [seed = 0x55]:
  inputs:
    P.pk = Ristretto255.G * 7
  parties: P honest
  step round 1
  expect: no_abort
"#;
    let ec_ast = parse(ec_src).unwrap();
    let mut ec_opts = EvalOptions::default();
    ec_opts.scenario_filter = Some("ec_sc".into());
    ec_opts.random_inputs = true;
    ec_opts.seed = 99;
    let ec_rep = roast_file(&ec_ast, ec_opts).unwrap();
    let original = {
        let mut s = proofoven_eval::EvalSession::new(EvalOptions::default());
        let _ = s.load_file(&ec_ast);
        s.eval_expr(&parse_expr("Ristretto255.G * 7").unwrap()).unwrap()
    };
    assert_ne!(ec_rep.last_value.to_string().contains(&original.to_string()), true);
}

#[test]
fn ev04_unbiased_sampling_and_unsupported_domains_fail_closed() {
    for expr in ["x <-$ Elem", "x <-$ Nat", "x <-$ Int"] {
        let src = format!("test \"bad\":\n  {expr}\n");
        let ast = parse(&src).unwrap();
        let outcomes = run_tests(&ast, EvalOptions::default()).unwrap();
        assert!(!outcomes[0].passed, "{expr} must fail closed");
        let msg = outcomes[0].error.as_deref().unwrap_or("");
        assert!(msg.contains("unsupported domain"), "{expr}: {msg}");
    }
    let byte_src = "test \"byte\":\n  b <-$ Byte\n  assert(b >= 0 and b <= 255)\n";
    let ast = parse(byte_src).unwrap();
    let outcomes = run_tests(&ast, EvalOptions::default()).unwrap();
    assert!(outcomes[0].passed, "{:?}", outcomes[0]);

    // Rejection sampling in dist::sample_bigint_below must produce every residue mod 3.
    let ast = parse("").unwrap();
    let mut session = proofoven_eval::EvalSession::new(EvalOptions::default());
    let _ = session.load_file(&ast);
    let mut counts = [0usize; 3];
    for _ in 0..600 {
        let v = dist::sample_bigint_below(&num_bigint::BigInt::from(3), &mut session);
        counts[v.to_string().parse::<usize>().unwrap()] += 1;
    }
    assert!(counts.iter().all(|&c| c > 120), "biased residues: {counts:?}");

    // Both AST-only and VM-enabled execution reject unsupported domains identically.
    let ast = parse("x <-$ Nat\n").unwrap();
    let e1 = roast_file(&ast, EvalOptions::default()).err().unwrap_or_default();
    let e2 = roast_file_ast_only(&ast, EvalOptions::default()).err().unwrap_or_default();
    assert!(e1.contains("unsupported domain"), "{e1}");
    assert!(e2.contains("unsupported domain"), "{e2}");
}

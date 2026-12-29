#![forbid(unsafe_code)]

//! Track B evaluator/protocol/EVL audit regressions (PRO-02/08/10/16/17/18/25,
//! EVL-06/08/11/12/13/14/21/24/25/26).

use proofoven_eval::{
    gpu_kernels, roast_file, roast_file_ast_only, EvalOptions, Value,
};
use proofoven_syntax::{parse, SourceFile};

fn parse_ok(src: &str) -> SourceFile {
    parse(src).unwrap_or_else(|e| panic!("parse failed: {e:?}\n{src}"))
}

fn roast_both(src: &str, opts: EvalOptions) -> (Value, proofoven_eval::EvalReport, proofoven_eval::EvalReport) {
    let ast = parse_ok(src);
    let vm = roast_file(&ast, opts.clone()).unwrap_or_else(|e| panic!("VM failed: {e}\n{src}"));
    let tree = roast_file_ast_only(&ast, opts).unwrap_or_else(|e| panic!("AST failed: {e}\n{src}"));
    assert_eq!(vm.last_value, tree.last_value, "VM/AST mismatch\nVM={}\nAST={}", vm.last_value, tree.last_value);
    (vm.last_value.clone(), vm, tree)
}

fn both_err(src: &str, needle: &str) {
    let ast = parse_ok(src);
    let opts = EvalOptions::default();
    let vm = roast_file(&ast, opts.clone()).expect_err(&format!("VM unexpectedly succeeded:\n{src}"));
    let tree = roast_file_ast_only(&ast, opts).expect_err(&format!("AST unexpectedly succeeded:\n{src}"));
    if !needle.is_empty() {
        assert!(vm.contains(needle), "VM err missing `{needle}`: {vm}");
        assert!(tree.contains(needle), "AST err missing `{needle}`: {tree}");
    }
}

fn scenario_run(src: &str, name: &str, opts: EvalOptions) -> Result<Value, String> {
    let ast = parse_ok(src);
    let mut o = opts;
    o.scenario_filter = Some(name.to_string());
    roast_file(&ast, o).map(|r| r.last_value)
}

#[test]
fn pro02_zk_tx_require_is_bool_predicate_only_and_propagates_errors() {
    // Non-expression statements in require are parse errors.
    for bad in [
        "zk_tx T(x: Int)\n  require:\n    print(\"side effect\")\n",
        "zk_tx T(x: Int)\n  require:\n    y = 5\n",
        "zk_tx T(x: Int)\n  require:\n    return true\n",
    ] {
        assert!(parse(bad).is_err(), "expected parse failure:\n{bad}");
    }
    // Runtime non-Bool errors and unknown calls propagate (no swallowing).
    both_err(
        "zk_tx T(x: Int)\n  require:\n    x + 1\nT(x = 1)\n",
        "must evaluate to Bool",
    );
    both_err(
        "zk_tx T(x: Int)\n  require:\n    nonexistent_fn(x)\nT(x = 1)\n",
        "nonexistent_fn",
    );
    let ast = parse_ok("zk_tx T(x: Int)\n  require:\n    x == 1\n(T(x = 1), T(x = 2))\n");
    let rep = roast_file(&ast, EvalOptions::default()).unwrap();
    assert_eq!(
        rep.last_value,
        Value::Tuple(vec![Value::Bool(true), Value::Bool(false)])
    );
}

#[test]
fn pro08_scenario_expect_evaluates_all_predicates_and_named_checks() {
    let base = r#"
protocol P:
  parties: A, B
  round 1:
    A: y = 1
       output y
    B: output 2
"#;
    // false / 1 == 2 predicates fail the run.
    for expect in ["false", "1 == 2"] {
        let src = format!(
            "{base}\nscenario \"s\" for P [seed = 1]:\n  expect: {expect}\n"
        );
        let err = scenario_run(&src, "s", EvalOptions::default()).expect_err(expect);
        assert!(err.contains("expect"), "err: {err}");
    }
    // Unknown named predicate fails cleanly rather than being ignored.
    let undef = format!("{base}\nscenario \"s\" for P [seed = 1]:\n  expect: nope\n");
    assert!(scenario_run(&undef, "s", EvalOptions::default()).is_err());
    // valid predicate and no_abort pass.
    let ok = format!("{base}\nscenario \"s\" for P [seed = 1]:\n  expect: no_abort, 1 == 1\n");
    scenario_run(&ok, "s", EvalOptions::default()).expect("expect should pass");

    // abort_on_replay passes only when a matching abort was recorded.
    let abort_src = r#"
protocol P:
  parties: A
  round 1:
    A: verify false else abort("replay")
       output 1
scenario "ok" for P [seed = 1]:
  expect: abort_on_replay(A, round = 1)
scenario "bad" for P [seed = 1]:
  expect: abort_on_replay(A, round = 2)
"#;
    scenario_run(abort_src, "ok", EvalOptions::default()).expect("abort_on_replay should pass");
    let err = scenario_run(abort_src, "bad", EvalOptions::default()).expect_err("wrong round must fail");
    assert!(err.contains("abort_on_replay"), "err: {err}");
}

#[test]
fn pro10_scenario_input_indexes_constraints_coins_and_seed_precedence() {
    let indexed = r#"
protocol P:
  parties: A, B
  round r in 1..=3:
    A: output X[r]
scenario "idx" for P [seed = 1]:
  inputs:
    A.X[1] = 10
    A.X[2] = 20
    A.X[3] = 30
  expect: no_abort
"#;
    scenario_run(indexed, "idx", EvalOptions::default()).expect("indexed inputs should run");

    // Qualified names in `where` constraints and error propagation.
    let constrained = r#"
protocol Q:
  parties: L, S
  round 1:
    L: output RoundUpdate
scenario "wc" for Q [seed = 1]:
  inputs:
    S.InitSet = 5
    L.RoundUpdate <-$ uniform(1..10) where L.RoundUpdate < S.InitSet
  expect: no_abort
"#;
    scenario_run(constrained, "wc", EvalOptions::default())
        .expect("qualified where constraint should resolve");

    let bad_constraint = r#"
protocol Q:
  parties: L, S
  round 1:
    L: output 1
scenario "bad" for Q [seed = 1]:
  inputs:
    L.RoundUpdate <-$ uniform(1..10) where missing_fn(L.RoundUpdate)
  expect: no_abort
"#;
    let err = scenario_run(bad_constraint, "bad", EvalOptions::default()).expect_err("where error must propagate");
    assert!(err.contains("missing_fn"), "err: {err}");

    // Pinned coin tape is consumed at the matching party/round.
    let coins = r#"
protocol C:
  parties: A
  round r in 1..=2:
    A:
      x <-$ uniform(1..1000)
      output x
scenario "coins" for C [seed = 1]:
  inputs:
    A.coins("my_nonce", round = 2) = 777
  expect: no_abort
"#;
    let v = scenario_run(coins, "coins", EvalOptions::default()).expect("coins scenario");
    let Value::Map(m) = v else { panic!("expected map, got {v:?}") };
    let Value::Map(a) = m.get("A").expect("A entry") else { panic!("missing A map") };
    let out = a.get("output").expect("A output");
    let list = match out { Value::List(xs) => xs.clone(), other => vec![other.clone()] };
    assert!(list.contains(&Value::Int(777)), "pinned coin not observed: {list:?}");

    // Scenario seed is used by default, but an explicit seed overrides it.
    let seed_src = r#"
fn draws():
  a <-$ uniform(1..1000000)
  b <-$ uniform(1..1000000)
  return (a, b)
scenario "s" for draws [seed = 0x1234]:
  expect: 1 == 1
"#;
    let ast = parse_ok(seed_src);
    let mut opts_default = EvalOptions::default();
    opts_default.scenario_filter = Some("s".into());
    let r1 = roast_file(&ast, opts_default.clone()).unwrap().last_value;
    let mut opts_explicit = EvalOptions::default();
    opts_explicit.scenario_filter = Some("s".into());
    opts_explicit.seed = 999;
    opts_explicit.seed_explicit = true;
    let r2 = roast_file(&ast, opts_explicit).unwrap().last_value;
    assert_ne!(r1, r2, "explicit seed must override scenario seed");
}

#[test]
fn pro16_protocol_parameters_bind_positionally_and_missing_errors() {
    let src = r#"
protocol P(n: Nat):
  parties: A
  round 1:
    A: output n
P(5).A.output
"#;
    let (v, _, _) = roast_both(src, EvalOptions::default());
    assert_eq!(v, Value::Int(5));
    both_err(
        "protocol P(n: Nat):\n  parties: A\n  round 1:\n    A: output n\nP()\n",
        "missing required argument 'n'",
    );
    // Magic threshold-ElGamal `pk` default is not injected into ordinary protocols.
    both_err(
        "protocol P:\n  parties: A\n  round 1:\n    A: output pk\nP()\n",
        "undefined identifier: pk",
    );
}

#[test]
fn pro17_zk_tx_persistent_nullifier_state() {
    let src = r#"
zk_tx Tx(nullifier: Field)
  private: (sk: Field)
  state: spent = empty_set
  require:
    not (nullifier in spent)
(Tx(nullifier = 3, sk = 1), Tx(nullifier = 3, sk = 1), Tx(nullifier = 4, sk = 1))
"#;
    let (v, _, _) = roast_both(src, EvalOptions::default());
    assert_eq!(
        v,
        Value::Tuple(vec![Value::Bool(true), Value::Bool(false), Value::Bool(true)])
    );
}

#[test]
fn pro18_protocol_oracle_uses_declared_rom_tag_at_runtime() {
    let src = r#"
protocol P
  parties: A
  oracles H: ROM("custom/tag")
:
  round 1:
    A:
      y = H(1)
      output y
P()
"#;
    let ast = parse_ok(src);
    let rep = roast_file(&ast, EvalOptions::default()).unwrap();
    let pv = rep.party_views.get("A").expect("party A view");
    assert!(!pv.ro_queries.is_empty(), "expected RO query recorded");
    assert_eq!(pv.ro_queries[0].0, "custom/tag", "oracle tag ignored: {:?}", pv.ro_queries);
}

#[test]
fn evl06_byte_coercion_is_strict() {
    for src in ["Byte(300)", "Byte(-1)", "fn f(x: Byte) -> Byte: return x\nf(300)"] {
        both_err(src, "out of range");
    }
    let (v, _, _) = roast_both("(Byte(0), Byte(255))", EvalOptions::default());
    assert_eq!(v, Value::Tuple(vec![Value::Byte(0), Value::Byte(255)]));
}

#[test]
fn evl08_distribution_parameters_and_non_distribution_sampling_rejected() {
    for src in ["x <-$ 5", "x <-$ true", "x <-$ 1.5"] {
        both_err(src, "cannot sample from");
    }
    let (v, _, _) = roast_both("x <-$ Bool", EvalOptions::default());
    assert!(matches!(v, Value::Bool(_)));
}

#[test]
fn evl11_map_literal_bound_identifier_keys_and_record_keys() {
    let src = r#"
x = 7
m = {x: 1, count: 2}
(m["7"] == 1 and m.count == 2)
"#;
    let (v, _, _) = roast_both(src, EvalOptions::default());
    assert_eq!(v, Value::Bool(true));
}

#[test]
fn evl12_evl13_evl14_proof_only_and_pr_propagation() {
    both_err("Pr[nope]", "undefined identifier");
    both_err("Pr[1]", "must evaluate to Bool");
    let (v, _, _) = roast_both("Pr[true]", EvalOptions::default());
    assert_eq!(v, Value::Float(1.0));
    both_err("(1 realizes 2)", "proof-only");
    both_err("(1 ~= 2)", "proof-only");
    // `time`/`bigo`/`plot` outside a `bench` are rejected consistently.
    for src in [
        "fn f():\n  time(1 + 1, iters = 2)\nf()",
        "fn f():\n  bigo(f, vary = (n: 1..4))\nf()",
        "fn f():\n  plot(xs = [1], ys = [2])\nf()",
    ] {
        both_err(src, "only valid inside a `bench` block");
    }
}

#[test]
fn evl24_list_inter_union_preserve_list_kind() {
    let (v, _, _) = roast_both(
        "([1,2] inter [2,2], [1,2] union [2,3])",
        EvalOptions::default(),
    );
    assert_eq!(
        v,
        Value::Tuple(vec![
            Value::List(vec![Value::Int(2)]),
            Value::List(vec![Value::Int(1), Value::Int(2), Value::Int(3)]),
        ])
    );
}

#[test]
fn evl25_evl26_tensor_after_and_indist_are_proof_only() {
    let inside = |expr: &str| format!("fn f():\n  return {expr}\nf()");
    both_err(&inside("1 tensor 2"), "proof-only");
    both_err(&inside("1 after 2"), "proof-only");
    both_err(&inside("1 ~= 2"), "proof-only");
    both_err(&inside("1 ~=_c 2"), "proof-only");
    both_err(&inside("1 ~=_s 2"), "proof-only");
}

#[test]
fn evl21_device_typos_are_rejected() {
    let err = gpu_kernels::ntt_3329_with_device(&[1, 2, 3, 4], "gu").expect_err("typo must error");
    assert!(err.contains("invalid device"), "err: {err}");
    let (out, warn) = gpu_kernels::ntt_3329_with_device(&[1, 2, 3, 4], "cpu").unwrap();
    assert_eq!(out.len(), 4);
    assert!(warn.is_none());
}

#[test]
fn pro09_scenario_attack_replay_forward_drop_and_modify() {
    let replay = r#"
protocol ReplayProto:
  parties: A, B
  round 1:
    A: m1 = 10
    A -> B: m1
    B:
      x <- recv A
      verify x == 10 else abort("bad_r1")
  round 2:
    A: m2 = 20
    A -> B: m2
    B:
      y <- recv A
      verify y == 20 else abort("replay")
scenario "replay" for ReplayProto [seed = 1]:
  parties: A malicious(replay_msg), B semi-honest
  attack replay_msg:
    on msg(from = A, round = 1) as cap:
      forward cap
      inject cap into (to = B, round = 2)
  expect: abort_on_replay(B, round = 2)
"#;
    scenario_run(replay, "replay", EvalOptions::default())
        .expect("replay attack should abort at round 2");

    // Without the attack the same protocol completes without abort.
    let replay_no_attack = replay.replace("parties: A malicious(replay_msg), B semi-honest\n  attack replay_msg:\n    on msg(from = A, round = 1) as cap:\n      forward cap\n      inject cap into (to = B, round = 2)\n", "");
    scenario_run(&replay_no_attack, "replay", EvalOptions::default())
        .expect_err("no attack still expects abort_on_replay");

    // Modification via forward expression and drop suppression.
    let modify = r#"
protocol P:
  parties: A, B
  round 1:
    A -> B: 10
  round 2:
    B:
      x <- recv A
      verify x == 11 else abort("modified_bad")
scenario "modify" for P [seed = 1]:
  parties: A malicious(tamper), B semi-honest
  attack tamper:
    on msg(from = A, round = 1) as cap:
      forward (cap + 1)
  expect: no_abort
"#;
    scenario_run(modify, "modify", EvalOptions::default())
        .expect("forward expression should modify payload");

    let drop_src = r#"
protocol P:
  parties: A, B
  round 1:
    A -> B: 10
scenario "drop" for P [seed = 1]:
  parties: A malicious(drop_it), B semi-honest
  attack drop_it:
    on msg(from = A, round = 1) as cap:
      drop cap
  expect: no_abort
"#;
    let ast = parse_ok(drop_src);
    let mut opts = EvalOptions::default();
    opts.scenario_filter = Some("drop".into());
    let rep = roast_file(&ast, opts).expect("drop scenario");
    assert!(
        rep.party_views
            .get("B")
            .is_none_or(|b| b.received.is_empty()),
        "dropped message must not reach B"
    );
}

#[test]
fn evl18_vm_fallback_is_trace_visible_and_strict_mode_fails() {
    let src = r#"
fn classify(x: Int) -> Int:
  match x:
    1: return 10
    _: return 20
classify(1)
"#;
    let ast = parse_ok(src);
    let rep = roast_file(&ast, EvalOptions::default()).expect("non-strict fallback should run");
    assert_eq!(rep.last_value, Value::Int(10));
    assert!(
        rep.trace.iter().any(|ev| ev.kind == "vm_fallback" && ev.detail.contains("classify")),
        "expected trace-visible vm_fallback event, got: {:?}",
        rep.trace
    );

    let mut strict = EvalOptions::default();
    strict.vm_strict = true;
    let err = roast_file(&ast, strict).expect_err("strict VM mode must fail on fallback");
    assert!(err.contains("VM strict mode"), "err: {err}");
    assert!(err.contains("classify"), "err: {err}");
}

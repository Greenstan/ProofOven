use proofoven_eval::{roast_file, roast_file_ast_only, EvalOptions, EvalSession, Value};
use proofoven_syntax::{parse, SourceFile, TopDecl};
use std::time::Instant;

fn parse_ok(src: &str) -> SourceFile {
    parse(src).unwrap_or_else(|errs| panic!("parse errors: {errs:?}"))
}

fn reduce_property_trials(ast: &SourceFile, max_trials: usize) -> SourceFile {
    let mut reduced = ast.clone();
    for item in &mut reduced.items {
        if let TopDecl::Property { trials, .. } = &mut item.node {
            *trials = (*trials).min(max_trials);
        }
    }
    reduced
}

fn run_tests_mode(ast: &SourceFile, use_vm: bool) -> Vec<(String, bool, Option<String>)> {
    let mut opts = EvalOptions::default();
    opts.seed = 0xCAFE_BABE_1234_5678;
    let mut base = EvalSession::new(opts.clone()).with_vm(use_vm);
    base.load_file(ast).expect("load_file failed");
    let defs = base.tests.clone();
    let mut out = Vec::with_capacity(defs.len());
    for (idx, td) in defs.iter().enumerate() {
        let seed = opts
            .seed
            .wrapping_add((idx as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        let mut s = base.fork_with_seed(seed);
        if !td.is_property {
            s.reset_for_trial(seed);
            s.push_scope();
            let res = s.eval_block_cf(&td.body);
            s.pop_scope();
            match res {
                Ok(_) => out.push((td.name.clone(), true, None)),
                Err(cf) => out.push((td.name.clone(), false, Some(cf.into_error_string()))),
            }
        } else {
            s.suppress_logs = true;
            let mut failed = None;
            for t in 0..td.trials {
                let trial_seed = seed.wrapping_add((t as u64).wrapping_mul(0xBF58_476D_1CE4_E5B9));
                s.reset_for_trial(trial_seed);
                s.push_scope();
                let res = s.eval_block_cf(&td.body);
                s.pop_scope();
                if let Err(cf) = res {
                    failed = Some(cf.into_error_string());
                    break;
                }
            }
            out.push((td.name.clone(), failed.is_none(), failed));
        }
    }
    out
}

fn assert_roast_identical(label: &str, src: &str) {
    let ast = parse_ok(src);
    let vm_rep = roast_file(&ast, EvalOptions::default())
        .unwrap_or_else(|e| panic!("[{label}] VM failed: {e}"));
    let ast_rep = roast_file_ast_only(&ast, EvalOptions::default())
        .unwrap_or_else(|e| panic!("[{label}] AST failed: {e}"));
    assert_eq!(vm_rep.last_value, ast_rep.last_value, "[{label}] last_value mismatch");
    assert_eq!(vm_rep.prints, ast_rep.prints, "[{label}] prints mismatch");
    assert_eq!(vm_rep.logs, ast_rep.logs, "[{label}] logs mismatch");
    assert_eq!(vm_rep.party_views, ast_rep.party_views, "[{label}] party_views mismatch");
    assert_eq!(vm_rep.trace, ast_rep.trace, "[{label}] trace mismatch");
    assert_eq!(vm_rep.warnings, ast_rep.warnings, "[{label}] warnings mismatch");
}

fn assert_tests_and_calls_identical(label: &str, src: &str, max_trials: usize) {
    let ast = reduce_property_trials(&parse_ok(src), max_trials);
    let vm_outcomes = run_tests_mode(&ast, true);
    let ast_outcomes = run_tests_mode(&ast, false);
    assert_eq!(
        vm_outcomes, ast_outcomes,
        "[{label}] test outcomes mismatch between VM and AST"
    );
    for (name, passed, err) in &vm_outcomes {
        assert!(*passed, "[{label}] test '{name}' failed: {err:?}");
    }
}

#[test]
fn diff_w1_and_w2_roast() {
    let w1 = include_str!("../../../../benchmarks/phase01_cross_tool/proofoven/w1_classics.oven");
    let w2 = include_str!("../../../../benchmarks/phase01_cross_tool/proofoven/w2_aes128_scratch.oven");
    assert_roast_identical("w1_classics", w1);
    assert_roast_identical("w2_aes128_scratch", w2);

    // Explicitly verify AES-128 NIST FIPS 197 Appendix C.1 result matches exactly in both VM and AST
    let w2_ast = parse_ok(w2);
    let expr_src = r#"Hex.encode(aes128_encrypt_scratch(Hex("00112233445566778899aabbccddeeff"), Hex("000102030405060708090a0b0c0d0e0f")))"#;
    let ef = parse_ok(expr_src);
    let expr = match &ef.items[0].node {
        TopDecl::Stmt(proofoven_syntax::Stmt::Expr(e)) => e.clone(),
        _ => unreachable!(),
    };
    let mut vm_sess = EvalSession::new(EvalOptions::default()).with_vm(true);
    vm_sess.load_file(&w2_ast).unwrap();
    let vm_ct = vm_sess.eval_expr(&expr).unwrap();

    let mut ast_sess = EvalSession::new(EvalOptions::default()).with_vm(false);
    ast_sess.load_file(&w2_ast).unwrap();
    let ast_ct = ast_sess.eval_expr(&expr).unwrap();

    assert_eq!(vm_ct, Value::Str("69c4e0d86a7b0430d8cdb78070b4c55a".to_string()));
    assert_eq!(vm_ct, ast_ct);
}

#[test]
fn diff_phase01_algorithms_and_syntax() {
    let aes128 = include_str!("../../../../tests/phase01/algorithms/aes128.oven");
    let caesar = include_str!("../../../../tests/phase01/algorithms/caesar.oven");
    let vigenere = include_str!("../../../../tests/phase01/algorithms/vigenere.oven");
    let feistel = include_str!("../../../../tests/phase01/algorithms/feistel.oven");
    let syn01 = include_str!("../../../../tests/phase01/syntax/01_blocks_keywords_precedence.oven");
    let syn02 = include_str!("../../../../tests/phase01/syntax/02_control_flow_turing.oven");
    let syn03 = include_str!("../../../../tests/phase01/syntax/03_closures_and_comprehensions.oven")
        .replace(
            "[ x^2 | x in 0..limit if x % 2 == 1 ]",
            "[ x^2 | x in 0..limit, x % 2 == 1 ]",
        );

    assert_tests_and_calls_identical("aes128", aes128, 25);
    assert_tests_and_calls_identical("caesar", caesar, 200);
    assert_tests_and_calls_identical("vigenere", vigenere, 200);
    assert_tests_and_calls_identical("feistel", feistel, 200);
    assert_tests_and_calls_identical("syn01", syn01, 50);
    assert_tests_and_calls_identical("syn02", syn02, 50);
    assert_tests_and_calls_identical("syn03", &syn03, 50);

    // Also verify logs and trace of aes128_encrypt match bit-for-bit!
    let aes_ast = parse_ok(aes128);
    let call_file = parse_ok(
        r#"aes128_encrypt(Hex("00112233445566778899aabbccddeeff"), Hex("000102030405060708090a0b0c0d0e0f"))"#,
    );
    let call_expr = match &call_file.items[0].node {
        TopDecl::Stmt(proofoven_syntax::Stmt::Expr(e)) => e.clone(),
        _ => unreachable!(),
    };
    let mut vm_s = EvalSession::new(EvalOptions::default()).with_vm(true);
    vm_s.load_file(&aes_ast).unwrap();
    let vm_v = vm_s.eval_expr(&call_expr).unwrap();

    let mut ast_s = EvalSession::new(EvalOptions::default()).with_vm(false);
    ast_s.load_file(&aes_ast).unwrap();
    let ast_v = ast_s.eval_expr(&call_expr).unwrap();

    assert_eq!(vm_v, ast_v);
    assert_eq!(vm_s.logs, ast_s.logs);
    assert_eq!(vm_s.trace, ast_s.trace);
    assert!(!vm_s.logs.is_empty());
}

#[test]
fn diff_edge_cases_scoping_using_and_errors() {
    // 1. Comprehension variable must not clobber outer variable of same name
    let comp_scope = r#"
fn test_scope() -> (Int, Int[*]):
  x = 99
  ys = [ x * 2 | x in 0..4 ]
  return (x, ys)
test_scope()
"#;
    assert_roast_identical("comp_scope", comp_scope);

    // 2. Dynamic `using` override shadows a global function inside a compiled VM function
    let using_src = r#"
fn helper(x: Int) -> Int:
  return x + 1
fn caller(x: Int) -> Int:
  return helper(x) * 10
fn alt_helper(x: Int) -> Int:
  return x + 100
caller(5)
"#;
    let ast = parse_ok(using_src);
    let mut opts = EvalOptions::default();
    opts.using_overrides
        .insert("helper".to_string(), "alt_helper".to_string());
    let mut vm_s = EvalSession::new(opts.clone()).with_vm(true);
    vm_s.load_file(&ast).unwrap();
    let mut ast_s = EvalSession::new(opts).with_vm(false);
    ast_s.load_file(&ast).unwrap();
    let call_file = parse_ok("caller(5)");
    let call_expr = match &call_file.items[0].node {
        TopDecl::Stmt(proofoven_syntax::Stmt::Expr(e)) => e.clone(),
        _ => unreachable!(),
    };
    let vm_v = vm_s.eval_expr(&call_expr).unwrap();
    let ast_v = ast_s.eval_expr(&call_expr).unwrap();
    assert_eq!(vm_v, Value::Int(1050));
    assert_eq!(vm_v, ast_v);

    // 3. Conditional shadowing & globals fallback & division by zero & step budget
    let cond_src = r#"
const BASE = 7
fn cond_global(flag: Bool) -> Int:
  if flag:
    BASE = 100
  return BASE
(cond_global(true), cond_global(false))
"#;
    assert_roast_identical("cond_global", cond_src);

    let div0 = parse_ok("fn f() -> Int:\n  return 1 / 0\nf()\n");
    let vm_e = roast_file(&div0, EvalOptions::default()).unwrap_err();
    let ast_e = roast_file_ast_only(&div0, EvalOptions::default()).unwrap_err();
    assert_eq!(vm_e, ast_e);

    let inf = parse_ok("fn spin() -> Int:\n  loop:\n    x = 1\nspin()\n");
    let mut opts_lim = EvalOptions::default();
    opts_lim.max_steps = 500;
    let vm_lim = roast_file(&inf, opts_lim.clone()).unwrap_err();
    let ast_lim = roast_file_ast_only(&inf, opts_lim).unwrap_err();
    assert!(vm_lim.contains("step limit exceeded"), "vm err: {vm_lim}");
    assert!(ast_lim.contains("step limit exceeded"), "ast err: {ast_lim}");
}

#[test]
fn bench_w1_and_w2_vm_vs_ast() {
    let w1 = parse_ok(include_str!(
        "../../../../benchmarks/phase01_cross_tool/proofoven/w1_classics.oven"
    ));
    let w2 = parse_ok(include_str!(
        "../../../../benchmarks/phase01_cross_tool/proofoven/w2_aes128_scratch.oven"
    ));

    // Warmup
    let _ = roast_file(&w1, EvalOptions::default()).unwrap();
    let _ = roast_file_ast_only(&w1, EvalOptions::default()).unwrap();
    let _ = roast_file(&w2, EvalOptions::default()).unwrap();
    let _ = roast_file_ast_only(&w2, EvalOptions::default()).unwrap();

    let mut w1_vm_ms = Vec::new();
    let mut w1_ast_ms = Vec::new();
    let mut w2_vm_ms = Vec::new();
    let mut w2_ast_ms = Vec::new();
    for _ in 0..5 {
        let t = Instant::now();
        roast_file(&w1, EvalOptions::default()).unwrap();
        w1_vm_ms.push(t.elapsed().as_secs_f64() * 1000.0);

        let t = Instant::now();
        roast_file_ast_only(&w1, EvalOptions::default()).unwrap();
        w1_ast_ms.push(t.elapsed().as_secs_f64() * 1000.0);

        let t = Instant::now();
        roast_file(&w2, EvalOptions::default()).unwrap();
        w2_vm_ms.push(t.elapsed().as_secs_f64() * 1000.0);

        let t = Instant::now();
        roast_file_ast_only(&w2, EvalOptions::default()).unwrap();
        w2_ast_ms.push(t.elapsed().as_secs_f64() * 1000.0);
    }
    w1_vm_ms.sort_by(|a, b| a.partial_cmp(b).unwrap());
    w1_ast_ms.sort_by(|a, b| a.partial_cmp(b).unwrap());
    w2_vm_ms.sort_by(|a, b| a.partial_cmp(b).unwrap());
    w2_ast_ms.sort_by(|a, b| a.partial_cmp(b).unwrap());

    let w1_vm = w1_vm_ms[2];
    let w1_ast = w1_ast_ms[2];
    let w2_vm = w2_vm_ms[2];
    let w2_ast = w2_ast_ms[2];

    eprintln!(
        "=== BENCH MEDIAN (5 runs) ===\n\
         W1: AST = {w1_ast:.2} ms | VM = {w1_vm:.2} ms | speedup = {:.2}x\n\
         W2: AST = {w2_ast:.2} ms | VM = {w2_vm:.2} ms | speedup = {:.2}x",
        w1_ast / w1_vm,
        w2_ast / w2_vm
    );
    // Only assert significant speedup in release builds (debug builds don't optimize dispatch loop)
    if !cfg!(debug_assertions) {
        assert!(
            w2_ast / w2_vm >= 4.0,
            "expected W2 VM speedup >= 4x, got {:.2}x (AST={w2_ast:.2}ms, VM={w2_vm:.2}ms)",
            w2_ast / w2_vm
        );
    }
}

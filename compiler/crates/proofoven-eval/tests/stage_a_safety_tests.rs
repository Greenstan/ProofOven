use proofoven_eval::vm::{Op, VmVal, MAX_CALL_DEPTH};
use proofoven_eval::{roast_file, roast_file_ast_only, EvalOptions, EvalSession, Value};
use proofoven_syntax::{parse, SourceFile, TopDecl};

fn parse_ok(src: &str) -> SourceFile {
    parse(src).unwrap_or_else(|errs| panic!("parse errors: {errs:?}"))
}

fn assert_roast_identical(label: &str, src: &str) -> Value {
    let ast = parse_ok(src);
    let vm_rep = roast_file(&ast, EvalOptions::default())
        .unwrap_or_else(|e| panic!("[{label}] VM failed: {e}"));
    let ast_rep = roast_file_ast_only(&ast, EvalOptions::default())
        .unwrap_or_else(|e| panic!("[{label}] AST failed: {e}"));
    assert_eq!(
        vm_rep.last_value, ast_rep.last_value,
        "[{label}] last_value mismatch"
    );
    assert_eq!(vm_rep.prints, ast_rep.prints, "[{label}] prints mismatch");
    assert_eq!(vm_rep.logs, ast_rep.logs, "[{label}] logs mismatch");
    assert_eq!(
        vm_rep.party_views, ast_rep.party_views,
        "[{label}] party_views mismatch"
    );
    assert_eq!(vm_rep.trace, ast_rep.trace, "[{label}] trace mismatch");
    assert_eq!(
        vm_rep.warnings, ast_rep.warnings,
        "[{label}] warnings mismatch"
    );
    vm_rep.last_value
}

fn run_inline_tests(ast: &SourceFile, use_vm: bool) -> Vec<(String, bool, Option<String>)> {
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
        s.reset_for_trial(seed);
        s.push_scope();
        let res = s.eval_block_cf(&td.body);
        s.pop_scope();
        match res {
            Ok(_) => out.push((td.name.clone(), true, None)),
            Err(cf) => out.push((td.name.clone(), false, Some(cf.into_error_string()))),
        }
    }
    out
}

#[test]
fn test_compact_vmval_and_op_sizes() {
    let vmval_size = std::mem::size_of::<VmVal>();
    let op_size = std::mem::size_of::<Op>();
    eprintln!("sizeof(VmVal) = {vmval_size} bytes, sizeof(Op) = {op_size} bytes");
    assert!(
        vmval_size <= 16,
        "VmVal must be <= 16 bytes, got {vmval_size}"
    );
    assert!(op_size <= 16, "Op must be <= 16 bytes, got {op_size}");
}

#[test]
fn test_lazy_stdlib_starts_empty_and_shadowing_works() {
    let sess = EvalSession::new(EvalOptions::default());
    assert!(
        sess.scopes[0].is_empty(),
        "EvalSession::new() must keep scopes[0] empty (lazy OnceLock stdlib), got {} entries",
        sess.scopes[0].len()
    );
    assert!(sess.lookup_var("Hex").is_some());
    assert!(sess.lookup_var("SHA256").is_some());
    assert!(sess.lookup_var("std").is_some());

    // User global shadowing a stdlib name must win in both VM and AST
    let src = r#"
import std.text.Hex
const X = 42
fn read_x() -> Int:
  return X + 1
(read_x(), Hex.encode(Hex("deadbeef")))
"#;
    let val = assert_roast_identical("lazy_stdlib_shadowing", src);
    assert_eq!(
        val,
        Value::Tuple(vec![Value::Int(43), Value::Str("deadbeef".to_string())])
    );
}

#[test]
fn test_full_differential_parity_all_5_workloads_and_phase02_ergonomics() {
    // STD-06: `benchmarks/phase01_cross_tool/proofoven/w4_protocols.oven` relied on the
    // removed ambient `InitSet`/`r` mock in `ElGamal.ThresholdExp`; exercise the same
    // SchnorrID + 2-round PSI-CA differential workload with explicit ThresholdExp arguments.
    let w4_protocols_explicit = r#"
import std.ec.Ristretto255
import std.pk.ElGamal
import std.zk.SigmaBullets
import std.oracle.ROM
import std.assump.{DDH, DLOG}

const delta = 2

protocol SchnorrID(G: PrimeOrderGroup(128)):
  round 1:
    P: r <-$ Z_q;  A = G.g^r
    P -> V: A
  round 2:
    V: c <-$ Z_q
    V -> P: c
  round 3:
    P: z = r + c * sk
    P -> V: z
    V: verify G.g^z == A * pk^c else abort("bad_response")
       output true

functionality F_PSI_CA:
  parties: S, L
  state:   gamma = empty_set, round_idx = 0
  on input(S, InitSet(Y)):
    gamma = Y
  on input(L, RoundUpdate(X_r)):
    round_idx += 1
    deliver(L, RoundCard(round_idx, |X_r inter gamma|))

protocol PSI_CA(ZKP: SigmaBullets)
  realizes F_PSI_CA
  requires ZKP.KnowledgeSoundness, ZKP.HVZK
  assuming DDH(Ristretto255), DLOG(Ristretto255)
  threat   malicious static (1-of-2, PPT)
  oracles  H: ROM("psi_ca/w")
:
  enc = ElGamal.ThresholdExp(Ristretto255, 2-of-2)
  state: last_round = 0, acc = enc.zero(), sk_s = 7, sk_l = 13, pk = (7 + 13) * Ristretto255.G
  round r in 1..=delta:
    L: (C_r, wit) <-$ enc.encrypt_batch(pk, X_r)
       pi_L       <-$ ZKP.prove("psi_ca/l", (r, C_r), wit)
    L -> S: (r, C_r, pi_L)
    S: verify r == last_round + 1                    else abort("replay")
       verify ZKP.verify("psi_ca/l", (r, C_r), pi_L) else abort("bad_zkp_l")
       _w = H(r, C_r)
       delta_ct = enc.rerand_mul(pk, C_r, InitSet)
       acc = enc.hom_add(acc, delta_ct)
       last_round = r
       (d_r, pi_S) <-$ enc.partial_dec_with_proof(sk_s, delta_ct, "psi_ca/s")
    S -> L: (r, d_r, pi_S)
    L: verify enc.verify_partial_dec(d_r, pi_S, "psi_ca/s") else abort("bad_zkp_s")
       output RoundCard(r, enc.combine_dlog_small(sk_l, d_r, 64))

sk = 0x123456
pk = Ristretto255.G * sk
for _ in 0..10:
  res = SchnorrID(G = Ristretto255)(P.sk = sk, V.pk = pk)
  assert(res.V.output == true)
res_psi = PSI_CA(ZKP = SigmaBullets.Default)(S.InitSet = [1, 1, 1, 0], L.RoundUpdate = [[0, 1, 0, 1], [1, 0, 1, 0]])
assert(|res_psi.L.output| == 2)
"#;

    let workloads = [
        (
            "w1_classics",
            include_str!("../../../../benchmarks/phase01_cross_tool/proofoven/w1_classics.oven"),
        ),
        (
            "w2_aes128_scratch",
            include_str!("../../../../benchmarks/phase01_cross_tool/proofoven/w2_aes128_scratch.oven"),
        ),
        (
            "w3_math_ec_shamir",
            include_str!("../../../../benchmarks/phase01_cross_tool/proofoven/w3_math_ec_shamir.oven"),
        ),
        ("w4_protocols", w4_protocols_explicit),
        (
            "w5_stdlib_batch",
            include_str!("../../../../benchmarks/phase01_cross_tool/proofoven/w5_stdlib_batch.oven"),
        ),
    ];
    for (name, src) in workloads {
        assert_roast_identical(name, src);
    }

    // Verify w2_aes128_scratch marks `sbox` as LUT-eligible and populates its LUT
    let w2_ast = parse_ok(workloads[1].1);
    let mut sess = EvalSession::new(EvalOptions::default()).with_vm(true);
    sess.load_file(&w2_ast).unwrap();
    for fname in ["sbox"] {
        let id = *sess.vm_fn_ids.get(fname).unwrap();
        let chunk = sess.vm_chunks[id].as_ref().unwrap();
        assert!(
            chunk.pure_byte_lut_eligible,
            "expected '{fname}' in w2_aes128_scratch to be pure_byte_lut_eligible"
        );
    }
    assert!(
        sess.vm_lut_count >= 1,
        "expected at least 1 populated LUT (sbox), got {}",
        sess.vm_lut_count
    );

    // All 4 phase02_ergonomics files: VM (with LUTs) vs AST (uncached) bit-for-bit
    let ergo_files = [
        (
            "aes128_ergonomic",
            include_str!("../../../../tests/phase02_ergonomics/aes128_ergonomic.oven"),
        ),
        (
            "arrays_and_shapes",
            include_str!("../../../../tests/phase02_ergonomics/arrays_and_shapes.oven"),
        ),
        (
            "byte_and_ops",
            include_str!("../../../../tests/phase02_ergonomics/byte_and_ops.oven"),
        ),
        (
            "gf_and_matrix",
            include_str!("../../../../tests/phase02_ergonomics/gf_and_matrix.oven"),
        ),
    ];
    for (label, src) in ergo_files {
        let ast = parse_ok(src);
        let vm_out = run_inline_tests(&ast, true);
        let ast_out = run_inline_tests(&ast, false);
        assert!(!vm_out.is_empty(), "[{label}] expected tests");
        assert_eq!(vm_out, ast_out, "[{label}] VM vs AST mismatch");
        for (tname, passed, err) in &vm_out {
            assert!(*passed, "[{label}] test '{tname}' failed: {err:?}");
        }
    }

    // Verify aes128_ergonomic's `sbox` and `inv_sbox` are LUT-eligible
    let ergo_aes = parse_ok(ergo_files[0].1);
    let mut esess = EvalSession::new(EvalOptions::default()).with_vm(true);
    esess.load_file(&ergo_aes).unwrap();
    esess.ensure_vm_compiled();
    for fname in ["sbox", "inv_sbox"] {
        let id = *esess.vm_fn_ids.get(fname).unwrap();
        let chunk = esess.vm_chunks[id].as_ref().unwrap();
        assert!(
            chunk.pure_byte_lut_eligible,
            "expected '{fname}' in aes128_ergonomic to be pure_byte_lut_eligible"
        );
    }
}

#[test]
fn test_constant_time_and_impure_lut_bypass_and_global_invalidation() {
    let src = r#"
@constant_time
fn ct_at_sbox(x: Byte) -> Byte:
  (x xor 0x63) & 0xFF

[constant_time]
fn ct_bracket_sbox(x: Byte) -> Byte:
  (x xor 0x5A) & 0xFF

fn pure_sbox(x: Byte) -> Byte:
  (x xor 0x63) & 0xFF

fn impure_print_sbox(x: Byte) -> Byte:
  print(x)
  return (x xor 0x63) & 0xFF

fn impure_assert_sbox(x: Byte) -> Byte:
  assert(x >= 0)
  return (x xor 0x63) & 0xFF

fn calls_impure_sbox(x: Byte) -> Byte:
  return impure_print_sbox(x)

(ct_at_sbox(Byte(0x10)), ct_bracket_sbox(Byte(0x10)), pure_sbox(Byte(0x10)), impure_assert_sbox(Byte(0x10)))
"#;
    let ast = parse_ok(src);
    let mut sess = EvalSession::new(EvalOptions::default()).with_vm(true);
    sess.load_file(&ast).unwrap();
    sess.ensure_vm_compiled();

    for ct_name in ["ct_at_sbox", "ct_bracket_sbox"] {
        let id = *sess.vm_fn_ids.get(ct_name).unwrap();
        let chunk = sess.vm_chunks[id].as_ref().unwrap();
        assert!(chunk.is_constant_time, "{ct_name} must have is_constant_time=true");
        assert!(
            !chunk.pure_byte_lut_eligible,
            "{ct_name} must NEVER be LUT-eligible!"
        );
        assert!(
            sess.vm_byte_luts.get(id).and_then(|x| x.as_ref()).is_none(),
            "{ct_name} must NEVER allocate a LUT entry!"
        );
    }

    for impure_name in ["impure_print_sbox", "impure_assert_sbox", "calls_impure_sbox"] {
        let id = *sess.vm_fn_ids.get(impure_name).unwrap();
        let chunk = sess.vm_chunks[id].as_ref().unwrap();
        assert!(
            !chunk.pure_byte_lut_eligible,
            "{impure_name} must NOT be LUT-eligible!"
        );
    }

    let pure_id = *sess.vm_fn_ids.get("pure_sbox").unwrap();
    assert!(sess.vm_chunks[pure_id].as_ref().unwrap().pure_byte_lut_eligible);
    assert!(sess.vm_byte_luts[pure_id].is_some());

    // Verify dynamic `using` override disables LUT and matches AST
    let using_src = r#"
fn inner_b(x: Byte) -> Byte:
  (x xor 0x01) & 0xFF
fn alt_b(x: Byte) -> Byte:
  (x xor 0xFF) & 0xFF
fn outer_b(x: Byte) -> Byte:
  inner_b(x)
outer_b(Byte(0x10))
"#;
    let u_ast = parse_ok(using_src);
    let mut opts = EvalOptions::default();
    opts.using_overrides
        .insert("inner_b".to_string(), "alt_b".to_string());
    let mut vm_s = EvalSession::new(opts.clone()).with_vm(true);
    vm_s.load_file(&u_ast).unwrap();
    let mut ast_s = EvalSession::new(opts).with_vm(false);
    ast_s.load_file(&u_ast).unwrap();
    let call_ast = parse_ok("outer_b(Byte(0x10))");
    let call_expr = match &call_ast.items[0].node {
        TopDecl::Stmt(proofoven_syntax::Stmt::Expr(e)) => e.clone(),
        _ => unreachable!(),
    };
    let vm_v = vm_s.eval_expr(&call_expr).unwrap();
    let ast_v = ast_s.eval_expr(&call_expr).unwrap();
    assert_eq!(vm_v, Value::Byte(0xEF));
    assert_eq!(vm_v, ast_v);

    // Verify mutating a watched root global invalidates the LUT cleanly
    let mut_global_src = r#"
K = 1
fn mask_b(x: Byte) -> Byte:
  (x xor K) & 0xFF
a = mask_b(Byte(0x10))
K = 2
b = mask_b(Byte(0x10))
(a, b)
"#;
    let mg_val = assert_roast_identical("watched_global_lut_invalidation", mut_global_src);
    assert_eq!(mg_val, Value::Tuple(vec![Value::Byte(0x11), Value::Byte(0x12)]));
}

#[test]
fn test_i64_overflow_boundaries_and_cow_aliasing_vm_vs_ast() {
    let src = r#"
fn test_overflows() -> (Int, Int, Int, Int, Int, Int, Int, Int, Int):
  imax = 9223372036854775807
  imin = -9223372036854775808
  a = imax + 1
  b = imin - 1
  c = imax * 2
  d = 1 << 63
  e = 1 << 100
  f = imin / -1
  g = -imin
  h = imin % -1
  // Widen past i128 into BigInt
  big = (1 << 100) * (1 << 40)
  return (a, b, c, d, e, f, g, h, big)

fn test_cow_aliasing() -> (Int[*], Int[*], Int[*]):
  a = [1, 2, 3]
  b = a
  b[0] = 99
  c = a
  c[2] = 77
  return (a, b, c)

(test_overflows(), test_cow_aliasing())
"#;
    let val = assert_roast_identical("i64_overflows_and_cow", src);
    // Verify exact expected values on a couple key overflow points
    if let Value::Tuple(parts) = val {
        if let Value::Tuple(ovs) = &parts[0] {
            assert_eq!(ovs[0], Value::Int((i64::MAX as i128) + 1));
            assert_eq!(ovs[1], Value::Int((i64::MIN as i128) - 1));
            assert_eq!(ovs[2], Value::Int((i64::MAX as i128) * 2));
            assert_eq!(ovs[3], Value::Int(1i128 << 63));
            assert_eq!(ovs[4], Value::Int(1i128 << 100));
            assert_eq!(ovs[5], Value::Int((i64::MIN as i128) / -1));
            assert_eq!(ovs[6], Value::Int(-(i64::MIN as i128)));
            assert_eq!(ovs[7], Value::Int(0));
        } else {
            panic!("expected tuple of overflows");
        }
        assert_eq!(
            parts[1],
            Value::Tuple(vec![
                Value::List(vec![Value::Int(1), Value::Int(2), Value::Int(3)]),
                Value::List(vec![Value::Int(99), Value::Int(2), Value::Int(3)]),
                Value::List(vec![Value::Int(1), Value::Int(2), Value::Int(77)]),
            ])
        );
    } else {
        panic!("expected outer tuple");
    }
}

#[test]
fn test_budget_deep_recursion_and_infinite_loop() {
    // 1. Deep recursion hitting MAX_CALL_DEPTH returns clean Err (not stack overflow)
    let rec_src = r#"
fn dive(n: Int) -> Int:
  if n == 0:
    return 0
  return dive(n - 1)
dive(50000)
"#;
    let rec_ast = parse_ok(rec_src);
    let mut opts = EvalOptions::default();
    opts.max_steps = 5_000_000;
    let err = roast_file(&rec_ast, opts).expect_err("deep recursion must return Err");
    assert!(
        err.contains("call stack overflow"),
        "expected call stack overflow (MAX_CALL_DEPTH={MAX_CALL_DEPTH}), got: {err}"
    );

    // 2. Infinite loop hitting max_steps returns clean Err (not hang)
    let inf_src = r#"
fn spin() -> Int:
  i = 0
  while true:
    i = i + 1
  return i
spin()
"#;
    let inf_ast = parse_ok(inf_src);
    let mut lim_opts = EvalOptions::default();
    lim_opts.max_steps = 2_000;
    let vm_err = roast_file(&inf_ast, lim_opts.clone()).expect_err("infinite loop must Err");
    let ast_err = roast_file_ast_only(&inf_ast, lim_opts).expect_err("AST infinite loop must Err");
    assert!(vm_err.contains("step limit exceeded"), "vm_err={vm_err}");
    assert!(ast_err.contains("step limit exceeded"), "ast_err={ast_err}");
}

fn read_rss_kib() -> Option<u64> {
    let statm = std::fs::read_to_string("/proc/self/statm").ok()?;
    let rss_pages: u64 = statm.split_whitespace().nth(1)?.parse().ok()?;
    // Page size on Linux x86_64/aarch64 is typically 4 KiB
    Some(rss_pages * 4)
}

#[test]
fn test_stress_100k_loop_and_500_session_leak_check() {
    // 1. 100,000-iteration tight loop in VM
    let tight_src = r#"
fn tight_sum(n: Int) -> Int:
  acc = 0
  for i in 0..n:
    acc = (acc + (i xor 0x55)) & 0xFFFFFFFF
  return acc
tight_sum(100000)
"#;
    let tight_ast = parse_ok(tight_src);
    let rep1 = roast_file(&tight_ast, EvalOptions::default()).unwrap();
    let rep2 = roast_file(&tight_ast, EvalOptions::default()).unwrap();
    assert_eq!(rep1.last_value, rep2.last_value);
    // Compute expected value directly in Rust
    let mut expected: i64 = 0;
    for i in 0..100_000i64 {
        expected = (expected + (i ^ 0x55)) & 0xFFFF_FFFF;
    }
    assert_eq!(rep1.last_value, Value::Int(expected as i128));

    // 2. 500 repeated EvalSession create/roast/drop cycles with flat RSS growth (< 16 MiB)
    let session_src = r#"
fn mix(x: Byte) -> Byte:
  ((x << 1) xor (x >> 1) xor 0xA5) & 0xFF

fn run_batch() -> Int:
  xs = [ mix(Byte(i & 0xFF)) | i in 0..256 ]
  acc = 0
  for b in xs:
    acc = acc + b
  return acc

run_batch()
"#;
    let sess_ast = parse_ok(session_src);
    // Warm up allocator & OnceLock stdlib
    let expected_batch = roast_file(&sess_ast, EvalOptions::default())
        .unwrap()
        .last_value;

    let rss_before = read_rss_kib();
    for _ in 0..500 {
        let rep = roast_file(&sess_ast, EvalOptions::default()).unwrap();
        assert_eq!(rep.last_value, expected_batch);
    }
    let rss_after = read_rss_kib();
    if let (Some(before), Some(after)) = (rss_before, rss_after) {
        let delta_kib = after.saturating_sub(before);
        eprintln!(
            "500 EvalSession cycles RSS: before={before} KiB, after={after} KiB, delta={delta_kib} KiB"
        );
        assert!(
            delta_kib < 16 * 1024,
            "RSS grew by {delta_kib} KiB (>= 16 MiB) across 500 EvalSession cycles!"
        );
    }
}

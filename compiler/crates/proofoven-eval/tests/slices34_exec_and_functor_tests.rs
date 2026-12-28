use proofoven_eval::{roast_file, roast_file_ast_only, EvalOptions, Value};
use proofoven_ir::{lower_and_check, Severity};
use proofoven_syntax::{parse, SourceFile};

fn parse_ok(src: &str) -> SourceFile {
    parse(src).unwrap_or_else(|e| panic!("parse failed: {e:?}\nsrc:\n{src}"))
}

fn assert_vm_ast_eq(label: &str, ast: &SourceFile) -> Value {
    let vm_rep = roast_file(ast, EvalOptions::default())
        .unwrap_or_else(|e| panic!("[{label}] VM execution failed: {e}"));
    let ast_rep = roast_file_ast_only(ast, EvalOptions::default())
        .unwrap_or_else(|e| panic!("[{label}] AST execution failed: {e}"));
    assert_eq!(
        vm_rep.last_value, ast_rep.last_value,
        "[{label}] VM vs AST mismatch: vm={:?}, ast={:?}",
        vm_rep.last_value, ast_rep.last_value
    );
    vm_rep.last_value
}

fn assert_vm_ast_err_contains(label: &str, ast: &SourceFile, needle: &str) {
    let vm_err = roast_file(ast, EvalOptions::default())
        .expect_err(&format!("[{label}] expected VM error containing '{needle}'"));
    let ast_err = roast_file_ast_only(ast, EvalOptions::default())
        .expect_err(&format!("[{label}] expected AST error containing '{needle}'"));
    assert!(
        vm_err.contains(needle),
        "[{label}] VM error '{vm_err}' did not contain '{needle}'"
    );
    assert!(
        ast_err.contains(needle),
        "[{label}] AST error '{ast_err}' did not contain '{needle}'"
    );
}

#[test]
fn pro13_executable_f_smt_and_otp_real_vs_ideal() {
    let src = r#"
functionality F_SMT:
  parties: S, R
  leakage: len: Nat

  on input(S, Send(m)):
    leak(len = |m|)
    deliver(R, m)

protocol OTP_Channel:
  parties: S, R
  round 1:
    S:
      pad <-$ uniform(Byte[16])
      ct = xor_bytes(Send, pad)
      send (ct, pad) to R
    R:
      (ct_r, pad_r) <- recv(S)
      pt = xor_bytes(ct_r, pad_r)
      output pt

fn check() -> Bool:
  msg = hex"00112233445566778899aabbccddeeff"

  // 1. Stateful instance execution via F_SMT.init() + inst.input(...)
  inst = F_SMT.init()
  step = inst.input("S", Send(msg))
  assert(step.matched == true)
  assert(step.output == msg)
  assert(step.delivered.R == msg)
  assert(|step.leakage| == 1)
  assert(step.leakage[0].len == 16)
  assert(inst.delivered().R == msg)
  assert(|inst.leakage()| == 1)
  assert(inst.leakage()[0].len == 16)

  // 2. Direct real-vs-ideal comparison with identical named party inputs
  ideal = F_SMT(S.Send = msg)
  real = OTP_Channel(S.Send = msg)
  assert(ideal.R.output == msg)
  assert(real.R.output == ideal.R.output)
  assert(ideal.delivered.R == msg)
  assert(|ideal.leakage| == 1)
  assert(ideal.leakage[0].len == |msg|)
  true

check()
"#;
    let ast = parse_ok(src);
    let val = assert_vm_ast_eq("pro13_f_smt_vs_otp", &ast);
    assert_eq!(val, Value::Bool(true));
}

#[test]
fn pro13_executable_f_psi_ca_state_and_when_guard() {
    let src = r#"
const delta = 2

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

fn check() -> Bool:
  // 1. Stateful multi-round execution via F_PSI_CA.init()
  f = F_PSI_CA.init()
  assert(f.state().round_idx == 0)

  s0 = f.input("S", InitSet({1, 2, 3}))
  assert(s0.matched == true)
  assert(s0.leakage[0].round_sizes == (3, 0))
  assert(f.state().round_idx == 0)

  s1 = f.input("L", RoundUpdate({2, 99}))
  assert(s1.matched == true)
  assert(s1.output == RoundCard(1, 1))
  assert(s1.delivered.L == RoundCard(1, 1))
  assert(s1.leakage[0].round_sizes == (3, 2))
  assert(f.state().round_idx == 1)

  s2 = f.input("L", RoundUpdate({1, 3, 42}))
  assert(s2.matched == true)
  assert(s2.output == RoundCard(2, 2))
  assert(s2.leakage[0].round_sizes == (3, 3))
  assert(f.state().round_idx == 2)

  // 3rd round must be blocked by `when round_idx < delta` (delta = 2)
  s3 = f.input("L", RoundUpdate({1, 2, 3}))
  assert(s3.matched == false)
  assert(f.state().round_idx == 2)
  assert(|f.leakage()| == 3)
  assert(f.delivered().L == [RoundCard(1, 1), RoundCard(2, 2)])

  // 2. Named-party batch execution mirroring `PSI_CA(S.InitSet = ..., L.RoundUpdate = ...)`
  batch = F_PSI_CA(S.InitSet = {10, 20, 30}, L.RoundUpdate = [{20, 40}, {10, 30}, {10, 20, 30}])
  assert(batch.L.output == [RoundCard(1, 1), RoundCard(2, 2)])
  assert(batch.delivered.L == [RoundCard(1, 1), RoundCard(2, 2)])
  assert(batch.state.round_idx == 2)
  assert(|batch.leakage| == 3)
  assert(batch.leakage[0].round_sizes == (3, 0))
  assert(batch.leakage[1].round_sizes == (3, 2))
  assert(batch.leakage[2].round_sizes == (3, 2))
  true

check()
"#;
    let ast = parse_ok(src);
    let val = assert_vm_ast_eq("pro13_f_psi_ca", &ast);
    assert_eq!(val, Value::Bool(true));
}

#[test]
fn pro15_explicit_send_recv_fifo_queues() {
    let src = r#"
fn non_recv_helper(x: Int) -> Int:
  return x * 10

protocol MultiPartyFIFO:
  parties: A, B, C
  round 1:
    A:
      send 101 to B
      send 102 to B
      send 103 to B
      send 901 to ch_aux
      send 902 to ch_aux
    A -> B: 104
    C -> B: 201
    C:
      send 202 to B
  round 2:
    B:
      a1 <- recv(A)
      a2 <- recv(A)
      c1 <- recv(C)
      a3 <- recv(A)
      a4 <- recv(A)
      c2 <- recv(C)
      aux1 <- recv(ch_aux)
      aux2 <- recv(ch_aux)
      // Non-recv `<-` binding must still evaluate expression normally
      h <- non_recv_helper(7)
      res_tuple = (a1, a2, a3, a4, c1, c2, aux1, aux2, h)
      output res_tuple

fn check() -> Bool:
  res = MultiPartyFIFO(A.seed = 1)
  assert(res.B.output == (101, 102, 103, 104, 201, 202, 901, 902, 70))
  true

check()
"#;
    let ast = parse_ok(src);
    let val = assert_vm_ast_eq("pro15_fifo_queues", &ast);
    assert_eq!(val, Value::Bool(true));
}

#[test]
fn slice4_functor_hybrid_pke_two_independent_pairs() {
    let src = r#"
level L1

scheme ToyKEM1 is KEM:
  fn keygen() -> (Int, Int):
    return (101, 101)
  fn encaps(pk: Int) -> (Int, Int):
    return (pk + 10, pk + 10)
  fn decaps(sk: Int, ct: Int) -> Int:
    return ct

scheme ToyDEM1 is SymEnc:
  fn encrypt(k: Int, m: Int) -> Int:
    return m + k + 1
  fn decrypt(k: Int, c: Int) -> Int:
    return c - k - 1

scheme ToyKEM2 is KEM:
  fn keygen() -> (Int, Int):
    return (500, 500)
  fn encaps(pk: Int) -> (Int, Int):
    return (pk + 77, pk + 77)
  fn decaps(sk: Int, ct: Int) -> Int:
    return ct

scheme ToyDEM2 is SymEnc:
  fn encrypt(k: Int, m: Int) -> Int:
    return m + k * 2 + 9
  fn decrypt(k: Int, c: Int) -> Int:
    return c - k * 2 - 9

scheme HybridPKE(K: KEM, D: SymEnc) is PKE:
  fn keygen() -> (Int, Int):
    return K.keygen()
  fn encrypt(pk: Int, m: Int) -> (Int, Int):
    (ct_kem, ss) = K.encaps(pk)
    ct_dem = D.encrypt(ss, m)
    return (ct_kem, ct_dem)
  fn decrypt(sk: Int, ct: (Int, Int)) -> Int:
    (ct_kem, ct_dem) = ct
    ss = K.decaps(sk, ct_kem)
    return D.decrypt(ss, ct_dem)

fn check() -> Bool:
  H1 = HybridPKE(ToyKEM1, ToyDEM1)
  H2 = HybridPKE(ToyKEM2, ToyDEM2)

  (pk1, sk1) = H1.keygen()
  (pk2, sk2) = H2.keygen()
  assert(pk1 == 101 and sk1 == 101)
  assert(pk2 == 500 and sk2 == 500)

  ct1 = H1.encrypt(pk1, 42)
  ct2 = H2.encrypt(pk2, 42)
  assert(ct1 != ct2)
  assert(ct1 == (111, 154))
  assert(ct2 == (577, 1205))

  out1 = H1.decrypt(sk1, ct1)
  out2 = H2.decrypt(sk2, ct2)
  assert(out1 == 42)
  assert(out2 == 42)
  true

check()
"#;
    let ast = parse_ok(src);

    // IR Pass 20 must allow functor scheme instantiation without E_SCHEME_INSTANTIATION_UNSUPPORTED
    let ir_res = lower_and_check(ast.clone());
    let inst_errs: Vec<_> = ir_res
        .diagnostics
        .iter()
        .filter(|d| {
            d.code == "E_SCHEME_INSTANTIATION_UNSUPPORTED" || d.code == "E_SCHEME_FUNCTOR_ARITY"
        })
        .collect();
    assert!(
        inst_errs.is_empty(),
        "functor scheme HybridPKE(ToyKEM, ToyDEM) must not fail instantiation check, got: {inst_errs:?}"
    );

    // Execute in both VM and AST
    let val = assert_vm_ast_eq("slice4_hybrid_pke_two_pairs", &ast);
    assert_eq!(val, Value::Bool(true));

    // Wrong arity on functor scheme must emit E_SCHEME_FUNCTOR_ARITY in IR and error in eval
    let bad_arity_src = r#"
level L1

scheme ToyKEM is KEM:
  fn keygen() -> (Int, Int):
    return (1, 1)
  fn encaps(pk: Int) -> (Int, Int):
    return (pk, pk)
  fn decaps(sk: Int, ct: Int) -> Int:
    return ct

scheme HybridPKE(K: KEM, D: SymEnc) is PKE:
  fn keygen() -> (Int, Int):
    return K.keygen()
  fn encrypt(pk: Int, m: Int) -> Int:
    return m
  fn decrypt(sk: Int, ct: Int) -> Int:
    return ct

fn bad() -> Int:
  H = HybridPKE(ToyKEM)
  return 0

bad()
"#;
    let bad_ast = parse_ok(bad_arity_src);
    let bad_ir = lower_and_check(bad_ast.clone());
    assert!(
        bad_ir
            .diagnostics
            .iter()
            .any(|d| d.code == "E_SCHEME_FUNCTOR_ARITY" && d.severity == Severity::Error),
        "expected E_SCHEME_FUNCTOR_ARITY for wrong arity functor call, got: {:?}",
        bad_ir.diagnostics
    );
    assert_vm_ast_err_contains("functor_arity_err", &bad_ast, "expects 2 scheme argument(s)");
}

#[test]
fn slice4_functor_hybrid_pke_with_real_mlkem_and_aes_gcm() {
    let src = r#"
level L1

scheme HybridPKE(K: KEM, D: SymEnc) is PKE:
  fn keygen() -> (Bytes, Bytes):
    return K.keygen()
  fn encrypt(pk: Bytes, m: Bytes) -> (Bytes, Bytes, Bytes, Bytes):
    (ct_kem, ss) = K.encaps(pk)
    key16 = ss[0..16]
    nonce = ss[16..28]
    (ct_dem, tag) = D.encrypt(key16, nonce, hex"", m)
    return (ct_kem, ct_dem, tag, nonce)
  fn decrypt(sk: Bytes, ct: (Bytes, Bytes, Bytes, Bytes)) -> Bytes:
    (ct_kem, ct_dem, tag, nonce) = ct
    ss = K.decaps(sk, ct_kem)
    key16 = ss[0..16]
    return D.decrypt(key16, nonce, hex"", ct_dem, tag)

fn check() -> Bool:
  H = HybridPKE(MLKEM, AES_GCM)
  (pk, sk) = H.keygen()
  msg = hex"000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f"
  assert(|msg| == 32)
  ct = H.encrypt(pk, msg)
  pt = H.decrypt(sk, ct)
  assert(pt == msg)
  true

check()
"#;
    let ast = parse_ok(src);

    let ir_res = lower_and_check(ast.clone());
    assert!(
        !ir_res
            .diagnostics
            .iter()
            .any(|d| d.code == "E_SCHEME_INSTANTIATION_UNSUPPORTED"),
        "HybridPKE(MLKEM, AES_GCM) must not trigger E_SCHEME_INSTANTIATION_UNSUPPORTED, got: {:?}",
        ir_res.diagnostics
    );

    let val = assert_vm_ast_eq("slice4_hybrid_pke_mlkem_aes_gcm", &ast);
    assert_eq!(val, Value::Bool(true));
}

#[test]
fn slice4_value_parameterized_scheme_shift_still_rejected() {
    let src = r#"
level L1

scheme Shift(n: Nat = 26):
  fn enc(x: Int) -> Int:
    return (x + n) % 26

fn bad() -> Int:
  return Shift(13).enc(1)

bad()
"#;
    let ast = parse_ok(src);

    let ir_res = lower_and_check(ast.clone());
    assert!(
        ir_res
            .diagnostics
            .iter()
            .any(|d| d.code == "E_SCHEME_INSTANTIATION_UNSUPPORTED" && d.severity == Severity::Error),
        "Shift(13) must STILL emit E_SCHEME_INSTANTIATION_UNSUPPORTED in IR, got: {:?}",
        ir_res.diagnostics
    );

    assert_vm_ast_err_contains(
        "shift_13_still_rejected",
        &ast,
        "parameterized scheme instantiation is not yet supported",
    );
}

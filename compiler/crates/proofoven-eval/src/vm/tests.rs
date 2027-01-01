#![cfg(test)]

use super::*;
use crate::{EvalOptions, EvalSession, Value, roast_file, roast_file_ast_only};
use proofoven_syntax::{Stmt, parse};

fn assert_vm_ast_eq(label: &str, src: &str) -> Value {
    let ast = parse(src).unwrap_or_else(|e| panic!("[{label}] parse failed: {e:?}"));
    let vm = roast_file(&ast, EvalOptions::default())
        .unwrap_or_else(|e| panic!("[{label}] VM failed: {e}"));
    let ast_only = roast_file_ast_only(&ast, EvalOptions::default())
        .unwrap_or_else(|e| panic!("[{label}] AST failed: {e}"));
    assert_eq!(vm.last_value, ast_only.last_value, "[{label}] value mismatch");
    assert_eq!(vm.prints, ast_only.prints, "[{label}] prints mismatch");
    assert_eq!(vm.logs, ast_only.logs, "[{label}] logs mismatch");
    vm.last_value
}

#[test]
fn vmval_and_op_are_compact_16_bytes() {
    assert!(
        std::mem::size_of::<VmVal>() <= 16,
        "VmVal size is {} bytes (expected <= 16)",
        std::mem::size_of::<VmVal>()
    );
    assert!(
        std::mem::size_of::<Op>() <= 16,
        "Op size is {} bytes (expected <= 16)",
        std::mem::size_of::<Op>()
    );
}

#[test]
fn fused_static_builtin_dispatch_opcodes_emitted() {
    let src = r#"
import std.crypto.{AES_GCM, SHA256}
import std.crypto.AES_GCM as G

fn run_ops(k: Bytes, n: Bytes, aad: Bytes, pt: Bytes) -> Bytes:
  (ct, tag) = AES_GCM.encrypt(k, n, aad, pt)
  (ct2, tag2) = G.encrypt(k, n, aad, pt)
  h = SHA256(ct || tag || ct2 || tag2)
  xs = []
  xs = push(xs, Byte(len(h)))
  x = xor_bytes(pt, pt)
  return SHA256(h || x)
"#;
    let ast = parse(src).unwrap();
    let mut sess = EvalSession::new(EvalOptions::default()).with_vm(true);
    sess.load_file(&ast).unwrap();
    sess.ensure_vm_compiled();
    let id = *sess.vm_fn_ids.get("run_ops").unwrap();
    let chunk = sess.vm_chunks[id].as_ref().unwrap();
    let has_direct_aes = chunk.code.iter().any(|op| {
        matches!(op, Op::CallBuiltinDirect { site_idx, .. }
            if chunk.builtin_sites[*site_idx as usize].builtin == "AES_GCM.encrypt")
    });
    let has_direct_sha = chunk.code.iter().any(|op| {
        matches!(op, Op::CallBuiltinDirect { site_idx, .. }
            if chunk.builtin_sites[*site_idx as usize].builtin == "SHA256")
    });
    let has_global_field = chunk
        .code
        .iter()
        .any(|op| matches!(op, Op::CallGlobalField { .. }));
    let has_local_push = chunk
        .code
        .iter()
        .any(|op| matches!(op, Op::StoreLocalPush { .. }));
    assert!(has_direct_aes, "expected CallBuiltinDirect for AES_GCM.encrypt");
    assert!(has_direct_sha, "expected CallBuiltinDirect for SHA256");
    assert!(has_global_field, "expected CallGlobalField for aliased G.encrypt");
    assert!(has_local_push, "expected StoreLocalPush for xs = push(xs, ...)");
}

#[test]
fn builtin_dispatch_shadowing_using_and_cow_parity() {
    // 1. Local shadowing of stdlib function and module
    let local_shadow = r#"
fn fake_sha(x: Bytes) -> Int:
  return 777

fn test_local_shadow(SHA256: Fn, AES_GCM: Map) -> (Int, Int):
  return (SHA256(hex"01"), AES_GCM.encrypt(hex"02"))

test_local_shadow(fake_sha, { encrypt: fake_sha })
"#;
    let v = assert_vm_ast_eq("local_shadow", local_shadow);
    assert_eq!(v, Value::Tuple(vec![Value::Int(777), Value::Int(777)]));

    // 2. Root global shadowing & mutation after compile
    let global_shadow = r#"
fn call_sha(x: Bytes) -> Bytes:
  return SHA256(x)

fn alt_sha(x: Bytes) -> Bytes:
  return hex"deadbeef"

a = call_sha(hex"00")
SHA256 = alt_sha
b = call_sha(hex"00")
(len(a), b)
"#;
    let v = assert_vm_ast_eq("global_shadow", global_shadow);
    assert_eq!(
        v,
        Value::Tuple(vec![
            Value::Int(32),
            Value::Bytes(vec![0xde, 0xad, 0xbe, 0xef])
        ])
    );

    // 3. Alias import shadowing another stdlib name (`import std.crypto.SHA3_256 as SHA256`)
    let alias_shadow = r#"
import std.crypto.SHA3_256 as SHA256
fn h(x: Bytes) -> Bytes:
  return SHA256(x)
h(hex"010203")
"#;
    assert_vm_ast_eq("alias_shadow", alias_shadow);

    // 4. `using` override on stdlib builtin (`using SHA256 = fake_h`)
    let using_src = r#"
fn fake_h(x: Bytes) -> Bytes:
  return hex"cafebabe"
fn do_hash(x: Bytes) -> Bytes:
  return SHA256(x)
"#;
    let ast = parse(using_src).unwrap();
    let call_file = parse(r#"do_hash(hex"1234")"#).unwrap();
    let call_expr = match &call_file.items[0].node {
        proofoven_syntax::TopDecl::Stmt(Stmt::Expr(e)) => e.clone(),
        _ => unreachable!(),
    };
    let mut opts = EvalOptions::default();
    opts.using_overrides
        .insert("SHA256".to_string(), "fake_h".to_string());
    let mut vm_s = EvalSession::new(opts.clone()).with_vm(true);
    vm_s.load_file(&ast).unwrap();
    let vm_v = vm_s.eval_expr(&call_expr).unwrap();
    let mut ast_s = EvalSession::new(opts).with_vm(false);
    ast_s.load_file(&ast).unwrap();
    let ast_v = ast_s.eval_expr(&call_expr).unwrap();
    assert_eq!(vm_v, Value::Bytes(vec![0xca, 0xfe, 0xba, 0xbe]));
    assert_eq!(vm_v, ast_v);

    // 4b. `using` override on stdlib module (`using AES_GCM = fake_aead`)
    let using_mod_src = r#"
fn fake_enc(k: Bytes, n: Bytes, a: Bytes, pt: Bytes) -> (Bytes, Bytes):
  return (hex"aaaa", hex"bbbb")
fake_aead = { encrypt: fake_enc }
fn do_aead(k: Bytes, n: Bytes, a: Bytes, pt: Bytes) -> (Bytes, Bytes):
  return AES_GCM.encrypt(k, n, a, pt)
"#;
    let mast = parse(using_mod_src).unwrap();
    let mcall_file = parse(r#"do_aead(hex"00", hex"00", hex"00", hex"00")"#).unwrap();
    let mcall_expr = match &mcall_file.items[0].node {
        proofoven_syntax::TopDecl::Stmt(Stmt::Expr(e)) => e.clone(),
        _ => unreachable!(),
    };
    let mut mopts = EvalOptions::default();
    mopts
        .using_overrides
        .insert("AES_GCM".to_string(), "fake_aead".to_string());
    let mut mvm_s = EvalSession::new(mopts.clone()).with_vm(true);
    mvm_s.load_file(&mast).unwrap();
    let mvm_v = mvm_s.eval_expr(&mcall_expr).unwrap();
    let mut mast_s = EvalSession::new(mopts).with_vm(false);
    mast_s.load_file(&mast).unwrap();
    let mast_v = mast_s.eval_expr(&mcall_expr).unwrap();
    assert_eq!(
        mvm_v,
        Value::Tuple(vec![
            Value::Bytes(vec![0xaa, 0xaa]),
            Value::Bytes(vec![0xbb, 0xbb])
        ])
    );
    assert_eq!(mvm_v, mast_v);

    // 5. Same heavy local passed twice + StoreLocalPush CoW aliasing
    let dup_and_cow = r#"
fn test_dup_and_cow() -> (Bytes, Int[*], Int[*]):
  pt = hex"00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff"
  z = xor_bytes(pt, pt)
  a = [1, 2]
  b = a
  a = push(a, 3)
  a = push(a, 4)
  return (z, a, b)
test_dup_and_cow()
"#;
    let v = assert_vm_ast_eq("dup_and_cow", dup_and_cow);
    assert_eq!(
        v,
        Value::Tuple(vec![
            Value::Bytes(vec![0u8; 48]),
            Value::List(vec![Value::Int(1), Value::Int(2), Value::Int(3), Value::Int(4)]),
            Value::List(vec![Value::Int(1), Value::Int(2)]),
        ])
    );
}

#[test]
fn b3_and_frontier_loops_inside_vm_fn_parity_and_speed() {
    let b3_fn = r#"
import std.crypto.{AES_GCM, ChaCha20_Poly1305, SHA256}

fn run_b3(n: Int) -> Bytes:
  k16 = hex"00010203 04050607 08090a0b 0c0d0e0f"
  k32 = hex"00010203 04050607 08090a0b 0c0d0e0f 10111213 14151617 18191a1b 1c1d1e1f"
  aad = hex"feedfacedeadbeef feedfacedeadbeef"
  pt = hex"0011223344556677 8899aabbccddeeff 0011223344556677 8899aabbccddeeff 0011223344556677 8899aabbccddeeff 0011223344556677 8899aabbccddeeff"
  n_prefix = hex"00010203 04050607 0000"
  last_h = hex"00"
  for i in 0..n:
    nonce = n_prefix || [Byte((i / 256) % 256), Byte(i % 256)]
    (ct1, tag1) = AES_GCM.encrypt(k16, nonce, aad, pt)
    assert(AES_GCM.decrypt(k16, nonce, aad, ct1, tag1) == pt)
    (ct2, tag2) = ChaCha20_Poly1305.encrypt(k32, nonce, aad, pt)
    assert(ChaCha20_Poly1305.decrypt(k32, nonce, aad, ct2, tag2) == pt)
    h = SHA256(ct1 || tag1 || ct2 || tag2)
    assert(|h| == 32)
    last_h = h
  return last_h

run_b3(50)
"#;
    assert_vm_ast_eq("b3_in_fn_50", b3_fn);

    let mixed_fn = r#"
import std.ec.{Ristretto255, BLS12_381}
import std.crypto.{MLKEM, Shamir}
import std.adv.PathORAM

fn run_mixed() -> (Bytes, Int, Int):
  G = Ristretto255.G
  p1 = 17 * G
  p2 = 25 * G
  p3 = p1 + p2
  assert(p3 == 42 * G)
  assert(std.ec.Ristretto255.is_on_curve(p3))
  G1 = BLS12_381.g1()
  b1 = BLS12_381.scalar_mul_g1(G1, 17)
  b2 = std.ec.BLS12_381.scalar_mul_g1(G1, 25)
  assert(BLS12_381.add_g1(b1, b2) == BLS12_381.scalar_mul_g1(G1, 42))
  (ek, dk) = MLKEM.keygen(768)
  (ct, ss1) = MLKEM.encaps(ek)
  ss2 = MLKEM.decaps(dk, ct)
  assert(ss1 == ss2)
  shares = Shamir.split(123456, 3, 5)
  rec = Shamir.reconstruct([shares[0], shares[2], shares[4]])
  st = PathORAM.init(16, 4)
  (st, wv, _p, _sz) = PathORAM.access(st, "write", 3, 999)
  (st, rv, _p2, _sz2) = PathORAM.access(st, "read", 3, 0)
  assert(wv == 999 and rv == 999)
  return (ss1, rec, rv)

run_mixed()
"#;
    assert_vm_ast_eq("mixed_crypto_frontier_in_fn", mixed_fn);
}

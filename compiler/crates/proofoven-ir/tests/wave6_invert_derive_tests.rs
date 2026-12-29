#![forbid(unsafe_code)]

//! Wave 6 / Phase 11 Step 6: Tier C static inverse derivation unit tests (§7.3).

use proofoven_ir::invert::{
    context_from_source_file, derive_inverse, format_fn_decl, FnDecl, NotInvertible,
};
use proofoven_syntax::parse;

fn derive(src: &str, name: &str, wrt: &str) -> Result<(FnDecl, String), NotInvertible> {
    let ast = parse(src).unwrap_or_else(|e| panic!("parse failed: {e:?}\n{src}"));
    let ctx = context_from_source_file(&ast);
    let decl = ctx
        .functions
        .get(name)
        .cloned()
        .unwrap_or_else(|| panic!("missing fn `{name}`"));
    let d = derive_inverse(&decl, wrt, &ctx)?;
    let formatted = format_fn_decl(&d);
    Ok((d, formatted))
}

fn expect_ok(src: &str, name: &str, wrt: &str) -> String {
    derive(src, name, wrt)
        .unwrap_or_else(|e| panic!("expected derivation to succeed: {e}"))
        .1
}

fn expect_err(src: &str, name: &str, wrt: &str) -> NotInvertible {
    match derive(src, name, wrt) {
        Ok((_, s)) => panic!("expected derivation to fail, got:\n{s}"),
        Err(e) => e,
    }
}

#[test]
fn positive_rules_xor_add_sub_mul_rot_pow_concat() {
    let xor = expect_ok(
        "fn f(x: Bits(64), k: Bits(64)) -> Bits(64):\n  x xor k\n",
        "f",
        "x",
    );
    assert!(xor.contains("fn f_inv"), "{xor}");
    assert!(xor.contains("x xor k"), "{xor}");

    let add = expect_ok(
        "fn f(x: Z_26, k: Z_26) -> Z_26:\n  x + k\n",
        "f",
        "x",
    );
    assert!(add.contains("x - k"), "{add}");

    let sub = expect_ok(
        "fn f(x: Z_26, k: Z_26) -> Z_26:\n  x - k\n",
        "f",
        "x",
    );
    assert!(sub.contains("x + k"), "{sub}");

    let mul_var = expect_ok(
        "fn f(x: Z_26, u: Z_26) -> Z_26:\n  x * u\n",
        "f",
        "x",
    );
    assert!(mul_var.contains("u^-1"), "{mul_var}");

    let mul_const = expect_ok(
        "fn f(x: Z_26) -> Z_26:\n  x * 5\n",
        "f",
        "x",
    );
    assert!(mul_const.contains("x * 21"), "{mul_const}");

    let rot = expect_ok(
        "fn f(x: Bits(64)) -> Bits(64):\n  x <<< 7\n",
        "f",
        "x",
    );
    assert!(rot.contains("x >>> 7"), "{rot}");

    let pow = expect_ok(
        "fn f(x: Z_17) -> Z_17:\n  x^7\n",
        "f",
        "x",
    );
    assert!(pow.contains("x ^ 7"), "{pow}");

    let concat = expect_ok(
        "fn f(x: Bits(64), k: Bits(64)) -> Bits(128):\n  x || k\n",
        "f",
        "x",
    );
    assert!(concat.contains("__bit_slice"), "{concat}");
}

#[test]
fn positive_rules_map_matrix_sbox_and_permutation() {
    let map = expect_ok(
        "sbox S(x: Byte) -> Byte = [0, 1, 2]\nfn f(x: Byte[16]) -> Byte[16]:\n  x.map(S)\n",
        "f",
        "x",
    );
    assert!(map.contains("map(S^-1)"), "{map}");

    let matrix = expect_ok(
        "field F = GF(2^8, X^8 + X^4 + X^3 + X + 1)\nconst M = Matrix(F, [[2, 1], [1, 2]])\nfn f(x: Byte[2]) -> Byte[2]:\n  M * x\n",
        "f",
        "x",
    );
    assert!(matrix.contains("M^-1"), "{matrix}");

    let perm = expect_ok(
        "fn f(s: Byte[4]) -> Byte[4]:\n  [ s[(i * 3) % 4] | i in 0..4 ]\n",
        "f",
        "s",
    );
    assert!(perm.contains("s["), "{perm}");
}

#[test]
fn positive_rules_chunks_flatten_and_straight_line_reverse_order() {
    let src = "fn f(x: Bits(64), k: Bits(64)) -> Bits(64):\n  st = chunks(x, 4)\n  st = st xor k\n  flatten(st)\n";
    let out = expect_ok(src, "f", "x");
    // Straight-line reverse order: output flattened, xor undone, chunks undone.
    assert!(out.contains("flatten"), "{out}");
    assert!(out.contains("chunks"), "{out}");
    assert!(out.contains("xor"), "{out}");
}

#[test]
fn positive_rules_feistel_and_loop_reverse() {
    let src = "fn f(rounds: Nat, F, block: (Bits(64), Bits(64)), keys: Bits(64)[*]) -> (Bits(64), Bits(64)):\n  (l, r) = block\n  for i in 0..rounds:\n    (l, r) = (r, l xor F(r, keys[i]))\n  return (l, r)\n";
    let out = expect_ok(src, "f", "block");
    assert!(out.contains("reversed(0..rounds)"), "{out}");
    assert!(out.contains("r xor F(l"), "{out}");

    let temp_feistel = "fn f(rounds: Nat, F, block: (Bits(64), Bits(64)), keys: Bits(64)[*]) -> (Bits(64), Bits(64)):\n  (l, r) = block\n  for i in 0..rounds:\n    next_l = r\n    next_r = l xor F(r, keys[i])\n    (l, r) = (next_l, next_r)\n  return (l, r)\n";
    let out2 = expect_ok(temp_feistel, "f", "block");
    assert!(out2.contains("reversed(0..rounds)"), "{out2}");
    assert!(out2.contains("r xor F(l"), "{out2}");
}

#[test]
fn negative_plain_int_modulo_rejected_with_hint_and_span() {
    let err = expect_err(
        "fn f(x: Int, k: Int) -> Int:\n  (x + k) % 26\n",
        "f",
        "x",
    );
    assert!(err.reason.contains("plain Int"), "{err}");
    assert!(err.hint.as_deref().unwrap_or("").contains("Z(n)"), "{err}");
    assert!(err.span.line > 0, "expected offending statement span, got {err:?}");

    // Plain Int addition without modulo is a bijection over integers.
    let ok = expect_ok("fn f(x: Int, k: Int) -> Int:\n  x + k\n", "f", "x");
    assert!(ok.contains("x - k"), "{ok}");
}

#[test]
fn negative_nonunit_multiplication_hash_branch_loop_random_slice() {
    let err = expect_err("fn f(x: Z_26) -> Z_26:\n  x * 2\n", "f", "x");
    assert!(err.reason.contains("not a unit"), "{err}");

    let err = expect_err(
        "fn f(x: Byte[16]) -> Byte[32]:\n  SHA256(x)\n",
        "f",
        "x",
    );
    assert!(err.reason.contains("SHA256") || err.reason.contains("hash"), "{err}");

    let err = expect_err(
        "fn f(x: Z_26) -> Z_26:\n  y = if x == Z_26(0) then Z_26(1) else Z_26(2)\n  y\n",
        "f",
        "x",
    );
    assert!(err.reason.contains("branch") || err.reason.contains("conditional"), "{err}");

    let err = expect_err(
        "fn f(x: Int) -> Int:\n  while false:\n    x = x + 1\n  x\n",
        "f",
        "x",
    );
    assert!(err.reason.contains("while"), "{err}");

    let err = expect_err(
        "fn f(x: Int) -> Int:\n  r <-$ uniform(0..10)\n  x + r\n",
        "f",
        "x",
    );
    assert!(err.reason.contains("randomness"), "{err}");

    let err = expect_err(
        "fn f(x: Byte[16]) -> Byte[4]:\n  x[0..4]\n",
        "f",
        "x",
    );
    assert!(err.reason.contains("slice") || err.reason.contains("reversible"), "{err}");

    let err = expect_err(
        "fn f(x: Int) -> Int:\n  for i in 0..x:\n    i\n  0\n",
        "f",
        "x",
    );
    assert!(
        err.reason.contains("loop") || err.reason.contains("not depend"),
        "{err}"
    );

    let err = expect_err("fn f(x: Int, k: Int) -> Int:\n  k\n", "f", "x");
    assert!(err.reason.contains("does not depend") || err.reason.contains("not injective"), "{err}");
}

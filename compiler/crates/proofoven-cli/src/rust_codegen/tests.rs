#![cfg(test)]

use super::*;
use proofoven_syntax::parse;

fn transpile_ok(src: &str) -> String {
    let ast = parse(src).unwrap_or_else(|e| panic!("parse failed: {e:?}"));
    try_transpile_to_safe_rust(&ast, "pre_codegen_opt_test.oven")
        .unwrap_or_else(|e| panic!("transpile failed: {e}"))
}

#[test]
fn simplifies_redundant_algebraic_identities_and_masks() {
    let src = r#"
const C_FOLD: Int = (10 + 20) * 2

fn f_xor_zero(x: Int) -> Int:
  return x xor 0

fn f_xor_self(x: Int) -> Int:
  return x xor x

fn f_add_zero(x: Int) -> Int:
  return (x + 0) * 1

fn f_double_mask(x: Int) -> Int:
  return (x & 0xFF) & 0xFF

fn f_double_not(b: Bool) -> Bool:
  return not (not b)

assert(C_FOLD == 60)
assert(f_xor_zero(42) == 42)
assert(f_xor_self(42) == 0)
assert(f_add_zero(99) == 99)
assert(f_double_mask(0x1234) == 0x34)
assert(f_double_not(true) == true)
"#;
    let rust = transpile_ok(src);
    assert!(
        rust.starts_with("#![forbid(unsafe_code)]"),
        "generated code must start with #![forbid(unsafe_code)]"
    );
    assert!(
        rust.contains("const C_FOLD: i64 = 60i64;"),
        "constant folding failed:\n{rust}"
    );
    assert!(
        rust.contains("fn f_xor_zero(mut x: i64) -> i64 {\n    return x;\n}"),
        "x xor 0 was not simplified:\n{rust}"
    );
    assert!(
        rust.contains("fn f_xor_self(mut x: i64) -> i64 {\n    return 0i64;\n}"),
        "x xor x was not simplified:\n{rust}"
    );
    assert!(
        rust.contains("fn f_add_zero(mut x: i64) -> i64 {\n    return x;\n}"),
        "(x + 0) * 1 was not simplified:\n{rust}"
    );
    // Double mask `(x & 0xFF) & 0xFF` must emit only a single `& 255i64`
    let mask_fn_start = rust.find("fn f_double_mask").expect("missing f_double_mask");
    let mask_fn_end = rust[mask_fn_start..].find("}\n").unwrap() + mask_fn_start;
    let mask_fn_body = &rust[mask_fn_start..mask_fn_end];
    assert_eq!(
        mask_fn_body.matches('&').count(),
        1,
        "double & 0xFF mask should collapse to a single mask:\n{mask_fn_body}"
    );
    assert!(
        rust.contains("fn f_double_not(mut b: bool) -> bool {\n    return b;\n}"),
        "not (not b) was not simplified:\n{rust}"
    );
}

#[test]
fn preserves_side_effecting_calls_in_zero_and_self_identities() {
    let src = r#"
fn tick(x: Int) -> Int:
  print(x)
  return x + 1

fn keep_mul_zero(x: Int) -> Int:
  return tick(x) * 0

fn keep_xor_self(x: Int) -> Int:
  return tick(x) xor tick(x)
"#;
    let rust = transpile_ok(src);
    assert!(rust.starts_with("#![forbid(unsafe_code)]"));

    let mul_start = rust.find("fn keep_mul_zero").expect("missing keep_mul_zero");
    let mul_end = rust[mul_start..].find("}\n").unwrap() + mul_start;
    let mul_body = &rust[mul_start..mul_end];
    assert!(
        mul_body.contains("tick(x)"),
        "tick(x) * 0 must NOT drop call:\n{mul_body}"
    );

    let xor_start = rust.find("fn keep_xor_self").expect("missing keep_xor_self");
    let xor_end = rust[xor_start..].find("}\n").unwrap() + xor_start;
    let xor_body = &rust[xor_start..xor_end];
    assert_eq!(
        xor_body.matches("tick(x)").count(),
        2,
        "tick(x) xor tick(x) must NOT drop calls:\n{xor_body}"
    );
}

#[test]
fn refuses_modular_ring_and_bigint_types() {
    for (ty_name, src) in [
        ("Z_26", "fn shift(x: Z_26) -> Z_26:\n  return x + 1\n"),
        ("Z_q", "fn add_mod(x: Z_q, y: Z_q) -> Z_q:\n  return x + y\n"),
        ("BigInt", "fn big_id(x: BigInt) -> BigInt:\n  return x\n"),
    ] {
        let ast = parse(src).unwrap_or_else(|e| panic!("parse failed for {ty_name}: {e:?}"));
        let err = try_transpile_to_safe_rust(&ast, "ring_test.oven")
            .expect_err(&format!("{ty_name} must be rejected instead of silently lowered to i64"));
        assert!(
            err.contains(ty_name) && err.contains("embedded-vm"),
            "unexpected error for {ty_name}: {err}"
        );
    }
}

#[test]
fn preserves_trapping_div_mod_and_index_in_zero_identities() {
    let src = r#"
fn div_trap_mul_zero() -> Int:
  return (1 / 0) * 0

fn mod_trap_mul_zero() -> Int:
  return (1 % 0) * 0

fn idx_trap_mul_zero(arr: Int[4], i: Int) -> Int:
  return arr[i] * 0
"#;
    let rust = transpile_ok(src);
    assert!(rust.starts_with("#![forbid(unsafe_code)]"));

    let div_start = rust.find("fn div_trap_mul_zero").expect("missing div_trap_mul_zero");
    let div_end = rust[div_start..].find("}\n").unwrap() + div_start;
    let div_body = &rust[div_start..div_end];
    assert!(
        div_body.contains("div_euclid"),
        "(1 / 0) * 0 must NOT be folded away:\n{div_body}"
    );

    let mod_start = rust.find("fn mod_trap_mul_zero").expect("missing mod_trap_mul_zero");
    let mod_end = rust[mod_start..].find("}\n").unwrap() + mod_start;
    let mod_body = &rust[mod_start..mod_end];
    assert!(
        mod_body.contains("rem_euclid"),
        "(1 % 0) * 0 must NOT be folded away:\n{mod_body}"
    );

    let idx_start = rust.find("fn idx_trap_mul_zero").expect("missing idx_trap_mul_zero");
    let idx_end = rust[idx_start..].find("}\n").unwrap() + idx_start;
    let idx_body = &rust[idx_start..idx_end];
    assert!(
        idx_body.contains("arr") && idx_body.contains("as usize"),
        "arr[i] * 0 must NOT be folded away:\n{idx_body}"
    );
}

#[test]
fn refuses_constant_time_annotated_functions() {
    let src_at = r#"
@constant_time
fn ct_xor(a: Byte, b: Byte) -> Byte:
  return a xor b
"#;
    let ast_at = parse(src_at).expect("parse @constant_time fn");
    let err_at = try_transpile_to_safe_rust(&ast_at, "ct_test.oven")
        .expect_err("@constant_time fn must not be transpiled");
    assert!(
        err_at.contains("ct_xor") && err_at.contains("@constant_time"),
        "unexpected error for @constant_time: {err_at}"
    );

    let src_bracket = r#"
[constant_time]
fn ct_add(a: Int, b: Int) -> Int:
  return a + b
"#;
    let ast_bracket = parse(src_bracket).expect("parse [constant_time] fn");
    let err_bracket = try_transpile_to_safe_rust(&ast_bracket, "ct_bracket_test.oven")
        .expect_err("[constant_time] fn must not be transpiled");
    assert!(
        err_bracket.contains("ct_add") && err_bracket.contains("@constant_time"),
        "unexpected error for [constant_time]: {err_bracket}"
    );
}

#[test]
fn synthesizes_oncelock_lut_for_pure_byte_sbox_and_avoids_clones() {
    let src = r#"
fn step_byte(x: Nat) -> Byte:
  acc = x & 0xFF
  for _ in 0..4:
    acc = ((acc << 1) xor 0x1B) & 0xFF
  return acc

fn map_block(s: Byte[*]) -> Byte[*]:
  [ step_byte(b) | b in s ]

blk = hex"00112233445566778899aabbccddeeff"
out = map_block(blk)
assert(|out| == 16)
"#;
    let rust = transpile_ok(src);
    assert!(rust.starts_with("#![forbid(unsafe_code)]"));
    assert!(
        rust.contains("OnceLock<[u8; 256]>"),
        "expected OnceLock<[u8; 256]> LUT for pure byte-domain fn:\n{rust}"
    );
    assert!(
        !rust.contains(".clone()"),
        "expected zero .clone() calls for fixed stack array pipeline:\n{rust}"
    );
    assert!(
        rust.contains("fn map_block(s: &[u8; 16]) -> [u8; 16]"),
        "expected specialized stack-array signature for map_block:\n{rust}"
    );
}

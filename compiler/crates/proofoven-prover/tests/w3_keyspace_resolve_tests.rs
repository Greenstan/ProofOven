use proofoven_ir::lower_and_check;
use proofoven_prover::keyspace::{dist_bits, game_keyspace_bits, NumericEnv};
use proofoven_prover::{prove_ir, ProverConfig, ProverReport};
use proofoven_syntax::{Spanned, Stmt, TopDecl};

fn compile_and_prove(src: &str) -> ProverReport {
    let ast = proofoven_syntax::parse(src)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}\nsource:\n{src}"));
    let compiled = lower_and_check(ast);
    prove_ir(&compiled.ir, &ProverConfig::default())
}

fn game_body(src: &str, game_name: &str) -> Vec<Spanned<Stmt>> {
    let ast = proofoven_syntax::parse(src)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}\nsource:\n{src}"));
    for item in ast.items {
        if let TopDecl::Game { name, body, .. } = item.node
            && name == game_name
        {
            return body;
        }
    }
    panic!("game {game_name} not found");
}

fn all_diags(rep: &ProverReport) -> Vec<&proofoven_ir::DiagnosticEnvelope> {
    let mut out: Vec<_> = rep.diagnostics.iter().collect();
    for t in &rep.theorems {
        out.extend(t.diagnostics.iter());
    }
    out
}

#[test]
fn aud_key_01_xor_concat_slice_and_index_entropy() {
    let env = NumericEnv::new();

    let xor_self = r#"
game G:
  b <-$ Bits(64)
  m <-$ Bits(64)
  return AES128.encrypt(key = b xor b, pt = m)
"#;
    assert_eq!(game_keyspace_bits(&game_body(xor_self, "G"), &env), Some(0.0));

    let xor_concat_self = r#"
game G:
  a <-$ Bits(32)
  b <-$ Bits(32)
  m <-$ Bits(64)
  return AES128.encrypt(key = (a || b) xor (a || b), pt = m)
"#;
    assert_eq!(
        game_keyspace_bits(&game_body(xor_concat_self, "G"), &env),
        Some(0.0)
    );

    let concat_self = r#"
game G:
  b <-$ Bits(64)
  m <-$ Bits(128)
  return AES128.encrypt(key = b || b, pt = m)
"#;
    assert_eq!(
        game_keyspace_bits(&game_body(concat_self, "G"), &env),
        Some(64.0)
    );

    let concat_byte_16 = r#"
game G:
  b <-$ Byte
  m <-$ Bits(128)
  k = b || b || b || b || b || b || b || b || b || b || b || b || b || b || b || b
  return AES128.encrypt(key = k, pt = m)
"#;
    assert_eq!(
        game_keyspace_bits(&game_body(concat_byte_16, "G"), &env),
        Some(8.0)
    );

    let byte_slice_one = r#"
game G:
  b <-$ Bits(128)
  m <-$ Bits(128)
  return AES128.encrypt(key = b[0..1], pt = m)
"#;
    assert_eq!(
        game_keyspace_bits(&game_body(byte_slice_one, "G"), &env),
        Some(8.0)
    );

    let bit_slice_one = r#"
game G:
  b <-$ Bits(128)
  m <-$ Bits(128)
  return AES128.encrypt(key = b[0:1], pt = m)
"#;
    assert_eq!(
        game_keyspace_bits(&game_body(bit_slice_one, "G"), &env),
        Some(1.0)
    );

    let bit_slice_eight = r#"
game G:
  b <-$ Bits(128)
  m <-$ Bits(128)
  return AES128.encrypt(key = b[0:8], pt = m)
"#;
    assert_eq!(
        game_keyspace_bits(&game_body(bit_slice_eight, "G"), &env),
        Some(8.0)
    );

    let bit_slice_repeat = r#"
game G:
  b <-$ Bits(128)
  m <-$ Bits(128)
  return AES128.encrypt(key = b[0:8] || b[0:8], pt = m)
"#;
    assert_eq!(
        game_keyspace_bits(&game_body(bit_slice_repeat, "G"), &env),
        Some(8.0)
    );

    let index_one_byte = r#"
game G:
  b <-$ Bits(128)
  m <-$ Bits(128)
  return AES128.encrypt(key = b[0], pt = m)
"#;
    assert_eq!(
        game_keyspace_bits(&game_body(index_one_byte, "G"), &env),
        Some(8.0)
    );

    let pad_assign = r#"
game G:
  k <-$ Bits(16)
  full_k = k || 0:112
  m <-$ Bits(128)
  return AES128.encrypt(key = full_k, pt = m)
"#;
    assert_eq!(
        game_keyspace_bits(&game_body(pad_assign, "G"), &env),
        Some(16.0)
    );

    let zero_key = r#"
game G:
  m <-$ Bits(128)
  return AES128.encrypt(key = 0:128, pt = m)
"#;
    assert_eq!(game_keyspace_bits(&game_body(zero_key, "G"), &env), Some(0.0));

    let branch_weak = r#"
game G:
  flag <-$ Bool
  k <-$ Bits(128)
  if flag:
    k <-$ Bits(16)
  m <-$ Bits(128)
  return AES128.encrypt(key = k, pt = m)
"#;
    assert_eq!(
        game_keyspace_bits(&game_body(branch_weak, "G"), &env),
        Some(16.0)
    );

    let qualified_call = r#"
game G:
  k <-$ Bits(16)
  m <-$ Bits(128)
  return std.crypto.AES128.encrypt(key = k, pt = m)
"#;
    assert_eq!(
        game_keyspace_bits(&game_body(qualified_call, "G"), &env),
        Some(16.0)
    );

    let hash_not_keyed = r#"
game G:
  msg <-$ Bits(16)
  return SHA256(msg)
"#;
    assert_eq!(
        game_keyspace_bits(&game_body(hash_not_keyed, "G"), &env),
        None
    );
}

#[test]
fn deep_lat_06_dist_bits_ranges_uniform_and_non_dist_fallback() {
    let env = NumericEnv::new();
    let src = r#"
game G:
  a <-$ 0..256
  b <-$ 0..=255
  c <-$ uniform(0..16)
  d <-$ uniform(8 + 8)
  e <-$ 8 + 8
  return (a, b, c, d, e)
"#;
    let stmts = game_body(src, "G");
    let bits: Vec<Option<f64>> = stmts
        .iter()
        .filter_map(|s| match &s.node {
            Stmt::Sample { dist, .. } => Some(dist_bits(&dist.node, &env)),
            _ => None,
        })
        .collect();
    assert_eq!(
        bits,
        vec![Some(8.0), Some(8.0), Some(4.0), Some(4.0), None]
    );
}

#[test]
fn r4_ir_03_04_and_aud_est_11_end_to_end_diagnostics() {
    let req_src = r#"
level L2
theorem bad_req
  requires PRF(Bogus)
  claim: Real ~= Ideal
  bound: Adv(PRF(Bogus))
proof:
  Real ~> Ideal by egg | loss: 0
"#;
    let req_rep = compile_and_prove(req_src);
    assert!(
        all_diags(&req_rep)
            .iter()
            .any(|d| d.code == "E_PROVER_UNKNOWN_ASSUMPTION_ARG"),
        "expected E_PROVER_UNKNOWN_ASSUMPTION_ARG for requires PRF(Bogus): {:?}",
        all_diags(&req_rep)
    );

    let nan_src = r#"
level L2
theorem bad_nan
  assuming PRF(NaN)
  claim: Real ~= Ideal
  bound: Adv(PRF(NaN))
proof:
  Real ~> Ideal by egg | loss: 0
"#;
    let nan_rep = compile_and_prove(nan_src);
    assert!(
        all_diags(&nan_rep)
            .iter()
            .any(|d| d.code == "E_PROVER_UNKNOWN_ASSUMPTION_ARG"),
        "expected E_PROVER_UNKNOWN_ASSUMPTION_ARG for assuming PRF(NaN): {:?}",
        all_diags(&nan_rep)
    );

    let disj_src = r#"
level L2
import std.assump.{DDH, MLWE}
theorem ok_disj_and_named
  assuming DDH(P256) | MLWE(256, 2, 3329, 2), MLWE(q=3329, k=1, n=256, eta=2)
  claim: Real ~= Ideal
  bound: Adv(DDH(P256)) + Adv(MLWE(256, 2, 3329, 2))
proof:
  Real ~> Ideal by egg | loss: 0
"#;
    let disj_rep = compile_and_prove(disj_src);
    assert!(
        !all_diags(&disj_rep)
            .iter()
            .any(|d| d.code == "E_PROVER_UNKNOWN_ASSUMPTION_ARG"),
        "disjunction and named MLWE args must resolve cleanly: {:?}",
        all_diags(&disj_rep)
    );
}

#[test]
fn h2_keyspace_all_15_entropy_bypass_probes_capped() {
    let probes: &[(&str, f64)] = &[
        ("k <-$ Bits(128)\n  k2 = k & 0", 0.0),
        ("k <-$ Bits(128)\n  k2 = k | 0xffffffffffffffffffffffffffffffff", 0.0),
        ("k <-$ Bits(128)\n  k2 = k * 0", 0.0),
        ("k <-$ Bits(128)\n  k2 = (k * 2) % 2", 0.0),
        ("k <-$ Bits(128)\n  k2 = k % 1", 0.0),
        ("k <-$ Bits(128)\n  k2 = k % 2", 1.0),
        ("k <-$ Bits(128)\n  k2 = k & 0xffff", 16.0),
        ("k <-$ Bits(128)\n  k2 = k >> 120", 8.0),
        ("k <-$ Bits(128)\n  k2 = k + (0 - k)", 0.0),
        ("k <-$ Bits(128)\n  k1 = k xor 0\n  k2 = k xor k1", 0.0),
        ("k <-$ Bits(16)\n  t = (k, 0:112)\n  (a, b) = t\n  k2 = a || b", 16.0),
        ("s <-$ Bits(16)\n  arr = [s, 0:112]\n  k2 = arr[0]", 16.0),
        ("k2 = make_weak_key()", 16.0),
        ("k2 <-$ Z(1)", 0.0),
        ("(a, b) <-$ Bits(16)\n  k2 = a || b", 16.0),
    ];
    for (idx, (stmts, max_expected)) in probes.iter().enumerate() {
        let src = format!(
            r#"
level L2
import std.assump.PRP
import std.sym.AES128
fn make_weak_key() -> Bits(128):
  s <-$ Bits(16)
  return s || 0:112
game Real_{idx}:
  m <-$ Bits(128)
  {stmts}
  return AES128.encrypt(key = k2, pt = m)
game Ideal_{idx}:
  c <-$ Bits(128)
  return c
theorem h2_probe_{idx}
  assuming PRP(AES128)
  claim: Real_{idx} ~= Ideal_{idx}
  bound: Adv(PRP(AES128))
proof:
  Real_{idx} ~> Ideal_{idx} by egg | loss: 0
refine h2_probe_{idx}:
  target: classical 128 bits
"#
        );
        let rep = compile_and_prove(&src);
        let t = rep
            .theorems
            .iter()
            .find(|t| t.theorem_name == format!("h2_probe_{idx}"))
            .unwrap_or_else(|| panic!("theorem h2_probe_{idx} not found"));
        let est = t.complexity.as_ref().expect("complexity estimate");
        assert!(
            est.overall_provable_bits <= *max_expected + 1e-6,
            "H2 probe #{idx} (`{stmts}`) expected <= {max_expected} b, got {} b",
            est.overall_provable_bits
        );
        assert!(
            !est.meets_target,
            "H2 probe #{idx} (`{stmts}`) must not meet 128 b target"
        );
    }
}

#[test]
fn limit6_keyspace_shl_div_pow_and_wide_bits256_mask() {
    let probes: &[(&str, f64)] = &[
        ("k <-$ Bits(128)\n  k2 = k << 127", 1.0),
        ("k <-$ Bits(128)\n  k2 = k << 128", 0.0),
        ("k <-$ Bits(128)\n  k2 = k / k", 0.0),
        ("k <-$ Bits(128)\n  k2 = k ^ 0", 0.0),
        (
            "k <-$ Bits(256)\n  k2 = k | 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
            0.0,
        ),
        (
            "k <-$ Bits(256)\n  k2 = k | 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000",
            16.0,
        ),
        ("k <-$ Bits(256)\n  k2 = k & 0xffff", 16.0),
        ("k <-$ Bits(256)\n  k2 = k << 248", 8.0),
    ];
    for (idx, (stmts, max_expected)) in probes.iter().enumerate() {
        let src = format!(
            r#"
level L2
import std.assump.PRP
import std.sym.AES128
game Real_L6_{idx}:
  m <-$ Bits(128)
  {stmts}
  return AES128.encrypt(key = k2, pt = m)
game Ideal_L6_{idx}:
  c <-$ Bits(128)
  return c
theorem l6_probe_{idx}
  assuming PRP(AES128)
  claim: Real_L6_{idx} ~= Ideal_L6_{idx}
  bound: Adv(PRP(AES128))
proof:
  Real_L6_{idx} ~> Ideal_L6_{idx} by egg | loss: 0
refine l6_probe_{idx}:
  target: classical 128 bits
"#
        );
        let rep = compile_and_prove(&src);
        let t = rep
            .theorems
            .iter()
            .find(|t| t.theorem_name == format!("l6_probe_{idx}"))
            .unwrap_or_else(|| panic!("theorem l6_probe_{idx} not found"));
        let est = t.complexity.as_ref().expect("complexity estimate");
        assert!(
            est.overall_provable_bits <= *max_expected + 1e-6,
            "Limit#6 probe #{idx} (`{stmts}`) expected <= {max_expected} b, got {} b",
            est.overall_provable_bits
        );
        assert!(
            !est.meets_target,
            "Limit#6 probe #{idx} (`{stmts}`) must not meet 128 b target"
        );
    }

    // Control: identity `k / 1` and `k ^ 1` preserve full 128-bit entropy.
    for (idx, op_expr) in ["k / 1", "k ^ 1"].iter().enumerate() {
        let src = format!(
            r#"
level L2
import std.assump.PRP
import std.sym.AES128
game Real_L6C_{idx}:
  m <-$ Bits(128)
  k <-$ Bits(128)
  k2 = {op_expr}
  return AES128.encrypt(key = k2, pt = m)
game Ideal_L6C_{idx}:
  c <-$ Bits(128)
  return c
theorem l6_ctrl_{idx}
  assuming PRP(AES128)
  claim: Real_L6C_{idx} ~= Ideal_L6C_{idx}
  bound: Adv(PRP(AES128))
proof:
  Real_L6C_{idx} ~> Ideal_L6C_{idx} by egg | loss: 0
refine l6_ctrl_{idx}:
  target: classical 128 bits
"#
        );
        let rep = compile_and_prove(&src);
        let t = rep
            .theorems
            .iter()
            .find(|t| t.theorem_name == format!("l6_ctrl_{idx}"))
            .unwrap();
        assert_eq!(
            t.complexity.as_ref().unwrap().overall_provable_bits,
            128.0,
            "Control `{op_expr}` must keep 128.0 b"
        );
    }
}

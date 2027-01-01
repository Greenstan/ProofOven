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

fn theorem_bits(rep: &ProverReport, name: &str) -> f64 {
    rep.theorems
        .iter()
        .find(|t| t.theorem_name == name)
        .unwrap_or_else(|| panic!("theorem {name} not found in {:?}", rep.theorems))
        .complexity
        .as_ref()
        .unwrap_or_else(|| panic!("theorem {name} missing complexity estimate"))
        .overall_provable_bits
}

#[test]
fn gw5_b5a_bit_interval_provenance_and_bitand_mask() {
    let env = NumericEnv::new();

    // Kimi:RT-3-9: `b & 0xff` on 8-bit `b` preserves 8.0 b (never `min(8.0, 0.0) = 0.0`).
    let byte_mask = r#"
game G:
  b <-$ Byte
  m <-$ Bits(128)
  return AES128.encrypt(key = b & 0xff, pt = m)
"#;
    assert_eq!(game_keyspace_bits(&game_body(byte_mask, "G"), &env), Some(8.0));

    // `k & 0xffffffffffffffff` on 128-bit `k` keeps low 64 bits.
    let half_mask = r#"
game G:
  k <-$ Bits(128)
  m <-$ Bits(128)
  return AES128.encrypt(key = k & 0xffffffffffffffff, pt = m)
"#;
    assert_eq!(game_keyspace_bits(&game_body(half_mask, "G"), &env), Some(64.0));

    // Kimi:RT-7-5: `(k << 64) | (k & 0xffffffffffffffff)` reuses bits [0, 64) -> 64.0 b.
    let shl_or_mask = r#"
game G:
  k <-$ Bits(128)
  m <-$ Bits(128)
  k2 = (k << 64) | (k & 0xffffffffffffffff)
  return AES128.encrypt(key = k2, pt = m)
"#;
    assert_eq!(game_keyspace_bits(&game_body(shl_or_mask, "G"), &env), Some(64.0));

    // `(k >> 64) | (k & 0xffffffffffffffff)` overlaps bits [0, 64) -> 64.0 b.
    let overlapping_shr_or = r#"
game G:
  k <-$ Bits(128)
  m <-$ Bits(128)
  k2 = (k >> 64) | (k & 0xffffffffffffffff)
  return AES128.encrypt(key = k2, pt = m)
"#;
    assert_eq!(
        game_keyspace_bits(&game_body(overlapping_shr_or, "G"), &env),
        Some(64.0)
    );

    // `(k >> 64) ^ (k & 0xffffffffffffffff)` also only touches output bits [0, 64) -> 64.0 b.
    let overlapping_shr_xor = r#"
game G:
  k <-$ Bits(128)
  m <-$ Bits(128)
  k2 = (k >> 64) xor (k & 0xffffffffffffffff)
  return AES128.encrypt(key = k2, pt = m)
"#;
    assert_eq!(
        game_keyspace_bits(&game_body(overlapping_shr_xor, "G"), &env),
        Some(64.0)
    );

    // Disjoint halves `((k >> 64) << 64) | (k & 0xffffffffffffffff)` cover all 128 bits.
    let disjoint_halves = r#"
game G:
  k <-$ Bits(128)
  m <-$ Bits(128)
  k2 = ((k >> 64) << 64) | (k & 0xffffffffffffffff)
  return AES128.encrypt(key = k2, pt = m)
"#;
    assert_eq!(
        game_keyspace_bits(&game_body(disjoint_halves, "G"), &env),
        Some(128.0)
    );

    // Shifted-out overlap `(k << 64) & 0xffffffffffffffff` leaves 0.0 b.
    let shl_mask_zero = r#"
game G:
  k <-$ Bits(128)
  m <-$ Bits(128)
  k2 = (k << 64) & 0xffffffffffffffff
  return AES128.encrypt(key = k2, pt = m)
"#;
    assert_eq!(game_keyspace_bits(&game_body(shl_mask_zero, "G"), &env), Some(0.0));

    // `(k & 0xff00) >> 8` retains source bits [8, 16) -> 8.0 b.
    let shifted_byte = r#"
game G:
  k <-$ Bits(128)
  m <-$ Bits(128)
  k2 = (k & 0xff00) >> 8
  return AES128.encrypt(key = k2, pt = m)
"#;
    assert_eq!(game_keyspace_bits(&game_body(shifted_byte, "G"), &env), Some(8.0));

    // Kimi:RT-7-6: overlapping slices `k[0:64] || k[32:64]` union to [0, 96) -> 96.0 b.
    let slice_overlap = r#"
game G:
  k <-$ Bits(128)
  m <-$ Bits(128)
  k2 = k[0:64] || k[32:64]
  return AES128.encrypt(key = k2, pt = m)
"#;
    assert_eq!(game_keyspace_bits(&game_body(slice_overlap, "G"), &env), Some(96.0));

    // Kimi:RT-7-6: triple duplicate slice `k[0:32] || k[0:32] || k[0:32]` -> 32.0 b.
    let slice_triple_dup = r#"
game G:
  k <-$ Bits(128)
  m <-$ Bits(128)
  k2 = k[0:32] || k[0:32] || k[0:32]
  return AES128.encrypt(key = k2, pt = m)
"#;
    assert_eq!(
        game_keyspace_bits(&game_body(slice_triple_dup, "G"), &env),
        Some(32.0)
    );
}

#[test]
fn gw5_b5a_mod_recv_match_and_conversion_builtins() {
    let env = NumericEnv::new();

    // DS:EXT-GW5-132 / Kimi:RT-7-2: `k % k` -> 0.0 b; `a % b` bounded by `min(a, b_max_bits)`.
    let mod_self = r#"
game G:
  k <-$ Bits(128)
  m <-$ Bits(128)
  return AES128.encrypt(key = k % k, pt = m)
"#;
    assert_eq!(game_keyspace_bits(&game_body(mod_self, "G"), &env), Some(0.0));

    let mod_small_divisor = r#"
game G:
  a <-$ Bits(128)
  b <-$ Bits(16)
  m <-$ Bits(128)
  return AES128.encrypt(key = a % b, pt = m)
"#;
    assert_eq!(
        game_keyspace_bits(&game_body(mod_small_divisor, "G"), &env),
        Some(16.0)
    );

    // DS:EXT-GW5-48: `Stmt::Recv` overwrites stale 128-bit entropy.
    let recv_overwrite = r#"
game G:
  k <-$ Bits(128)
  k <- 0:128
  m <-$ Bits(128)
  return AES128.encrypt(key = k, pt = m)
"#;
    assert_eq!(
        game_keyspace_bits(&game_body(recv_overwrite, "G"), &env),
        Some(0.0)
    );

    // DS:EXT-GW5-121: `Stmt::Match` binds pattern variables from scrutinee entropy.
    let match_bind = r#"
game G:
  s <-$ Bits(16)
  m <-$ Bits(128)
  k = 0:128
  match s:
    x => { k = x || 0:112 }
  return AES128.encrypt(key = k, pt = m)
"#;
    assert_eq!(game_keyspace_bits(&game_body(match_bind, "G"), &env), Some(16.0));

    // DS:EXT-GW5-87 / Kimi:RT-7-7: `bits(int(b), 128)` preserves 8.0 b.
    let cast_chain = r#"
game G:
  b <-$ Byte
  m <-$ Bits(128)
  k2 = bits(int(b), 128)
  return AES128.encrypt(key = k2, pt = m)
"#;
    assert_eq!(game_keyspace_bits(&game_body(cast_chain, "G"), &env), Some(8.0));

    // DS:EXT-GW5-98: `dist_bits` resolves `Z_q` with const `q`, `uniform(2^16)`, `Bits(16)`, `Byte`.
    let mut dist_env = NumericEnv::new();
    dist_env.insert("q".to_string(), 65536.0);
    let dist_src = r#"
game G:
  a <-$ Z_q
  b <-$ uniform(2^16)
  c <-$ Bits(16)
  d <-$ Byte
  return (a, b, c, d)
"#;
    let bits: Vec<Option<f64>> = game_body(dist_src, "G")
        .iter()
        .filter_map(|s| match &s.node {
            Stmt::Sample { dist, .. } => Some(dist_bits(&dist.node, &dist_env)),
            _ => None,
        })
        .collect();
    assert_eq!(bits, vec![Some(16.0), Some(16.0), Some(16.0), Some(8.0)]);
}

#[test]
fn gw5_b5a_helper_depth_5_and_depth_17_fail_closed() {
    // Depth 5 chain succeeds and tracks 16.0 b instead of cutting off at depth 4.
    let depth5_src = r#"
level L2
import std.assump.PRP
import std.sym.AES128
fn h5() -> Bits(128):
  s <-$ Bits(16)
  return s || 0:112
fn h4() -> Bits(128):
  return h5()
fn h3() -> Bits(128):
  return h4()
fn h2() -> Bits(128):
  return h3()
fn h1() -> Bits(128):
  return h2()
game Real_d5:
  m <-$ Bits(128)
  k = h1()
  return AES128.encrypt(key = k, pt = m)
game Ideal_d5:
  c <-$ Bits(128)
  return c
theorem depth5_thm
  assuming PRP(AES128)
  claim: Real_d5 ~= Ideal_d5
  bound: Adv(PRP(AES128))
proof:
  Real_d5 ~> Ideal_d5 by egg | loss: 0
refine depth5_thm:
  target: classical 128 bits
"#;
    let rep5 = compile_and_prove(depth5_src);
    assert!(
        (theorem_bits(&rep5, "depth5_thm") - 16.0).abs() < 1e-6,
        "depth 5 must track 16.0 b, got {}",
        theorem_bits(&rep5, "depth5_thm")
    );

    // Depth 17 chain exceeds MAX_HELPER_DEPTH (16) and fails closed to 0.0 b.
    let mut fns = String::new();
    fns.push_str("fn h17() -> Bits(128):\n  s <-$ Bits(128)\n  return s\n");
    for i in (1..=16).rev() {
        fns.push_str(&format!("fn h{i}() -> Bits(128):\n  return h{}()\n", i + 1));
    }
    let depth17_src = format!(
        r#"
level L2
import std.assump.PRP
import std.sym.AES128
{fns}
game Real_d17:
  m <-$ Bits(128)
  k = h1()
  return AES128.encrypt(key = k, pt = m)
game Ideal_d17:
  c <-$ Bits(128)
  return c
theorem depth17_thm
  assuming PRP(AES128)
  claim: Real_d17 ~= Ideal_d17
  bound: Adv(PRP(AES128))
proof:
  Real_d17 ~> Ideal_d17 by egg | loss: 0
refine depth17_thm:
  target: classical 128 bits
"#
    );
    let rep17 = compile_and_prove(&depth17_src);
    assert!(
        theorem_bits(&rep17, "depth17_thm") <= 1e-6,
        "depth 17 must fail closed to 0.0 b, got {}",
        theorem_bits(&rep17, "depth17_thm")
    );
}

#[test]
fn gw5_b5a_end_to_end_alias_sym_tuple_keygen_const_shadow_and_crhf() {
    let alias_src = r#"
level L2
type Key = Bits(16)
scheme AliasSym is SymEnc:
  fn encrypt(k: Key, m: Bits(128)) -> Bits(128):
    return k xor m
theorem alias_thm
  assuming PRP(AliasSym)
  claim: AliasSym is IND_CPA
  bound: Adv(PRP(AliasSym))
proof:
  AliasSym ~> Ideal by egg | loss: 0
refine alias_thm:
  target: classical 128 bits
"#;
    let alias_rep = compile_and_prove(alias_src);
    assert!(theorem_bits(&alias_rep, "alias_thm") <= 16.0 + 1e-6);

    let sym_tuple_src = r#"
level L2
scheme SymTuple8 is SymEnc:
  fn keygen() -> (Bits(8), Bits(8)):
    k1 <-$ Bits(8)
    k2 <-$ Bits(8)
    return (k1, k2)
theorem sym_tuple_thm
  assuming PRP(SymTuple8)
  claim: SymTuple8 is IND_CPA
  bound: Adv(PRP(SymTuple8))
proof:
  SymTuple8 ~> Ideal by egg | loss: 0
refine sym_tuple_thm:
  target: classical 128 bits
"#;
    let sym_rep = compile_and_prove(sym_tuple_src);
    assert!(
        (theorem_bits(&sym_rep, "sym_tuple_thm") - 16.0).abs() < 1e-6,
        "symmetric (Bits(8), Bits(8)) must yield 16.0 b, got {}",
        theorem_bits(&sym_rep, "sym_tuple_thm")
    );

    let keygen_double_src = r#"
level L2
scheme WeakGen is SymEnc:
  fn keygen() -> Bits(128):
    s <-$ Bits(8)
    return s || s || s || s || s || s || s || s || s || s || s || s || s || s || s || s
theorem keygen_double_thm
  assuming PRP(WeakGen)
  claim: WeakGen is IND_CPA
  bound: Adv(PRP(WeakGen))
proof:
  WeakGen ~> Ideal by egg | loss: 0
refine keygen_double_thm:
  target: classical 128 bits
"#;
    let kg_rep = compile_and_prove(keygen_double_src);
    assert!(
        theorem_bits(&kg_rep, "keygen_double_thm") <= 8.0 + 1e-6,
        "keygen() 8-bit concat doubling must cap at <= 8.0 b, got {}",
        theorem_bits(&kg_rep, "keygen_double_thm")
    );

    let shadow_src = r#"
level L2
import std.assump.RSA
module Inner:
  const N = 16
  theorem shadow_thm
    assuming RSA(N)
    claim: Real ~= Ideal
    bound: Adv(RSA(N))
  proof:
    Real ~> Ideal by egg | loss: 0
  refine shadow_thm:
    target: classical 128 bits
const N = 3072
"#;
    let shadow_rep = compile_and_prove(shadow_src);
    assert!(
        theorem_bits(&shadow_rep, "shadow_thm") <= 16.0 + 1e-6,
        "inner const N = 16 must shadow later root const N = 3072, got {}",
        theorem_bits(&shadow_rep, "shadow_thm")
    );

    let crhf_src = r#"
level L2
import std.assump.CRHF
theorem crhf_thm
  assuming CRHF(16)
  claim: Real ~= Ideal
  bound: Adv(CRHF(16))
proof:
  Real ~> Ideal by egg | loss: 0
refine crhf_thm:
  target: classical 128 bits
"#;
    let crhf_rep = compile_and_prove(crhf_src);
    assert!(
        theorem_bits(&crhf_rep, "crhf_thm") <= 8.0 + 1e-6,
        "CRHF(16) must cap classical security at <= 8.0 b, got {}",
        theorem_bits(&crhf_rep, "crhf_thm")
    );
}

#[test]
fn gw5_b5a_unknown_width_xor_with_narrow_literal_does_not_cap_width() {
    let mut env = NumericEnv::new();
    env.insert("lambda".to_string(), 128.0);
    // `s` has unknown max_width (param); XOR with 0xFF (8-bit literal) must NOT clamp s's
    // entropy down to 8 bits (combined_w_max(None, Some(8)) == None).
    let src = r#"
game G(s):
  m <-$ Bits(128)
  k = s xor 0xFF
  return AES128.encrypt(key = k, pt = m)
"#;
    assert_ne!(
        game_keyspace_bits(&game_body(src, "G"), &env),
        Some(8.0),
        "unknown-width XOR narrow literal must not cap entropy to 8 bits"
    );
}

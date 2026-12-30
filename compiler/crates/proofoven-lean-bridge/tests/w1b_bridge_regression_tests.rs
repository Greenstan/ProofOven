//! Wave W1-B regression tests for `proofoven-lean-bridge` (audit, runner, emit, V3 Slices 1-4, CoreV3Correct).

use proofoven_lean_bridge::audit::{
    extract_declared_axioms, extract_qualified_theorems, strip_comments_and_strings,
};
use proofoven_lean_bridge::certcheck_v3_bridge::find_lean_root;
use proofoven_lean_bridge::certcheck_v3_slices234::synthesize_any_v3_for_theorem;
use proofoven_lean_bridge::correct_v3::synthesize_correct_v3_for_ir;
use proofoven_lean_bridge::emit::emit_lean_certificate;
use proofoven_lean_bridge::runner::verify_lean_source;
use proofoven_prover::ProverConfig;

fn compile_and_prove(src: &str) -> (proofoven_ir::TypedIr, proofoven_prover::ProverReport) {
    let ast = proofoven_syntax::parse(src).expect("parse .oven source");
    let checked = proofoven_ir::lower_and_check(ast);
    let report = proofoven_prover::prove_ir(&checked.ir, &ProverConfig::default());
    (checked.ir, report)
}

#[test]
fn aud_lean_01_char_literal_quote_does_not_swallow_custom_axiom() {
    let lean = r#"
def quoteChar : Char := '"'
axiom sneaky_evil : False
theorem fake : False := sneaky_evil
"#;
    let stripped = strip_comments_and_strings(lean);
    assert!(
        stripped.contains("axiom sneaky_evil"),
        "char literal '\"' must NOT open a string and swallow `axiom sneaky_evil`: {stripped}"
    );
    let axioms = extract_declared_axioms(lean);
    assert!(
        axioms.contains(&"sneaky_evil".to_string()),
        "extract_declared_axioms must detect `sneaky_evil`, got: {axioms:?}"
    );
}

#[test]
fn aud_lean_02_arbitrary_attribute_blocks_do_not_hide_theorems_or_axioms() {
    let lean = r#"
namespace Foo
@[simp ] theorem t_spaced : True := trivial
@[inline, simp] protected theorem t_multi : True := trivial
@[deprecated "old"] private axiom hidden_ax : False
end Foo
"#;
    let thms = extract_qualified_theorems(lean);
    assert!(
        thms.contains(&"Foo.t_spaced".to_string()),
        "missing Foo.t_spaced in {thms:?}"
    );
    assert!(
        thms.contains(&"Foo.t_multi".to_string()),
        "missing Foo.t_multi in {thms:?}"
    );
    let axioms = extract_declared_axioms(lean);
    assert!(
        axioms.contains(&"Foo.hidden_ax".to_string()),
        "missing Foo.hidden_ax in {axioms:?}"
    );
}

#[test]
fn s17_a_12_verify_lean_source_fails_closed_without_print_axioms() {
    let lean_root = find_lean_root().expect("locate lean root");
    let src = "theorem no_audit : 1 + 1 = 2 := rfl\n";
    let res = verify_lean_source("NoAuditTest", src, &lean_root).expect("run lean");
    assert!(
        !res.axiom_audit_clean && !res.verified,
        "S17-A-12: Lean source with NO `#print axioms` must fail closed!"
    );

    let clean_src = "theorem audited_ok : 1 + 1 = 2 := rfl\n#print axioms audited_ok\n";
    let res_ok = verify_lean_source("AuditedOkTest", clean_src, &lean_root).expect("run lean");
    assert!(
        res_ok.axiom_audit_clean && res_ok.verified,
        "Audited theorem with `#print axioms` must verify cleanly: {res_ok:?}"
    );
}

#[test]
fn r3_brg_05_emit_fails_closed_on_zero_theorem_l3_and_admitted_l2() {
    let (ir_empty, rep_empty) = compile_and_prove("level L3\nconst X: Int = 1\n");
    let emitted_empty = emit_lean_certificate(&ir_empty, &rep_empty);
    assert!(
        emitted_empty.contains("throwError") && emitted_empty.contains("E_LEAN_NO_THEOREMS"),
        "0-theorem L3 file must emit fail-closed throwError: {emitted_empty}"
    );

    let l2_admit_src = r#"
level L2
game G0:
  return 0
game G1:
  return 1
theorem t_admit
  claim: G0 === G1
  bound: 0
proof:
  G0 ~> G1 by admit("unproved")
"#;
    let (ir_l2, rep_l2) = compile_and_prove(l2_admit_src);
    let emitted_l2 = emit_lean_certificate(&ir_l2, &rep_l2);
    assert!(
        emitted_l2.contains("throwError") && emitted_l2.contains("E_LEAN_UNVERIFIED_THEOREM"),
        "L2 admitted theorem must emit fail-closed throwError: {emitted_l2}"
    );
}

#[test]
fn aud_krn_11_and_12_and_cor_43_and_r5_prv_02_05_correct_v3_regressions() {
    // AUD-KRN-12: 1-byte `(Bits(8), Bits(8))` XOR picks `xor_scalar`, NOT `exhaustive`!
    let byte_xor = r#"
level L3
scheme ByteXor is SymEnc:
  fn keygen() -> Bits(8):
    k <-$ Bits(8)
    return k
  fn encrypt(m: Bits(8), k: Bits(8)) -> Bits(8):
    return m xor k
  fn decrypt(c: Bits(8), k: Bits(8)) -> Bits(8):
    return c xor k
"#;
    let (ir_bx, _) = compile_and_prove(byte_xor);
    let out_bx = synthesize_correct_v3_for_ir(&ir_bx);
    let bx = out_bx[0].1.as_ref().expect("ByteXor lowers");
    assert!(bx.rust_accepted);
    assert_eq!(
        bx.certificate.as_ref().unwrap().proof.kind_label(),
        "xor_scalar",
        "AUD-KRN-12: 1-byte XOR must use O(1) algebraic proof, not exhaustive"
    );

    // AUD-KRN-11: Cross-width `Bits(128) xor Bits(8)` must be rejected!
    let cross_width = r#"
level L3
scheme CrossWidthXor is SymEnc:
  fn keygen() -> Bits(8):
    k <-$ Bits(8)
    return k
  fn encrypt(m: Bits(128), k: Bits(8)) -> Bits(128):
    return m xor k
  fn decrypt(c: Bits(128), k: Bits(8)) -> Bits(128):
    return c xor k
"#;
    let (ir_cw, _) = compile_and_prove(cross_width);
    let out_cw = synthesize_correct_v3_for_ir(&ir_cw);
    assert!(
        out_cw[0].1.as_ref().map_or(true, |o| !o.rust_accepted),
        "AUD-KRN-11: Bits(128) xor Bits(8) must be rejected"
    );

    // AUD-COR-43: `Byte` `+` without `% 256` must NOT silently wrap as Ring(256)!
    let byte_add = r#"
level L3
scheme ByteAddWrap is SymEnc:
  fn keygen() -> Byte:
    k <-$ Byte
    return k
  fn encrypt(m: Byte, k: Byte) -> Byte:
    return m + k
  fn decrypt(c: Byte, k: Byte) -> Byte:
    return (c + 256 - k) % 256
"#;
    let (ir_ba, _) = compile_and_prove(byte_add);
    let out_ba = synthesize_correct_v3_for_ir(&ir_ba);
    assert!(
        out_ba[0].1.as_ref().map_or(true, |o| !o.rust_accepted),
        "AUD-COR-43: unreduced Byte + Byte must NOT certify as Ring(256)"
    );

    // R5-PRV-02: Z(17) Affine cipher `(3*m + k) % 17` / `(6*(c + 17 - k)) % 17` MUST pass!
    let affine_z17 = r#"
level L3
scheme AffineZ17 is SymEnc:
  fn keygen() -> Z(17):
    k <-$ Z(17)
    return k
  fn encrypt(m: Z(17), k: Z(17)) -> Z(17):
    return (3 * m + k) % 17
  fn decrypt(c: Z(17), k: Z(17)) -> Z(17):
    return (6 * (c + 17 - k)) % 17
"#;
    let (ir_aff, _) = compile_and_prove(affine_z17);
    let out_aff = synthesize_correct_v3_for_ir(&ir_aff);
    let aff = out_aff[0].1.as_ref().expect("AffineZ17 lowers");
    assert!(
        aff.rust_accepted,
        "R5-PRV-02: valid AffineZ17 must pass: {:?}",
        aff.failure_reason
    );

    // R5-PRV-05: Final-swap Feistel (`return (r, l)`) with `decrypt = encrypt^-1` MUST pass!
    let feistel_swap = r#"
level L3
fn rf(r: Bits(64), k: Bits(64)) -> Bits(64):
  return r xor k
scheme FeistelSwap is BlockCipher:
  fn encrypt(block: (Bits(64), Bits(64)), keys: Bits(64)[2]) -> (Bits(64), Bits(64)):
    (l, r) = block
    for i in 0..2:
      (l, r) = (r, l xor rf(r, keys[i]))
    return (r, l)
  decrypt = encrypt^-1
"#;
    let (ir_fs, _) = compile_and_prove(feistel_swap);
    let out_fs = synthesize_correct_v3_for_ir(&ir_fs);
    let fs = out_fs[0].1.as_ref().expect("FeistelSwap lowers");
    assert!(
        fs.rust_accepted,
        "R5-PRV-05: final-swap Feistel must pass: {:?}",
        fs.failure_reason
    );

    // AUD-COR-38: `if` followed by trailing statement must fail closed.
    let if_trail = r#"
level L3
scheme IfTrail is SymEnc:
  fn keygen() -> Z(10):
    k <-$ Z(10)
    return k
  fn encrypt(m: Z(10), k: Z(10)) -> Z(10):
    if m == 0:
      return (m + k) % 10
    else:
      return (m + k) % 10
    return 0
  fn decrypt(c: Z(10), k: Z(10)) -> Z(10):
    return (c + 10 - k) % 10
"#;
    let (ir_it, _) = compile_and_prove(if_trail);
    let out_it = synthesize_correct_v3_for_ir(&ir_it);
    assert!(
        out_it[0].1.as_ref().map_or(true, |o| !o.rust_accepted),
        "AUD-COR-38: trailing statement after `if` must fail closed"
    );

    // AUD-COR-41: Post-loop read of loop variable `k` sees final loop value, not input param `k`!
    let loop_shadow = r#"
level L3
scheme LoopShadow is SymEnc:
  fn keygen() -> Z(10):
    k <-$ Z(10)
    return k
  fn encrypt(m: Z(10), k: Z(10)) -> Z(10):
    x = m
    for k in 0..3:
      x = x
    return (x + k) % 10
  fn decrypt(c: Z(10), k: Z(10)) -> Z(10):
    return (c + 10 - k) % 10
"#;
    let (ir_ls, _) = compile_and_prove(loop_shadow);
    let out_ls = synthesize_correct_v3_for_ir(&ir_ls);
    assert!(
        out_ls[0].1.as_ref().map_or(true, |o| !o.rust_accepted),
        "AUD-COR-41: LoopShadow overwriting key param `k` must be rejected"
    );
}

#[test]
fn w1b_v3_slices_adversarial_regressions() {
    // R5-PRV-01: `q_V = 2^128` in Slice 2 MUST be rejected!
    let mac_qv_pow = r#"
level L3
import std.notions.EUF_CMA
import std.assump.PRF

module MacQvPow(secparam lambda = 128):
  stub F: (Bits(128), Bytes) -> Bits(128)
  scheme PrfMac is MAC:
    keygen() -> Bits(128):
      k <-$ Bits(128)
      return k
    tag(k: Bits(128), m: Bytes) -> Bits(128):
      return F(k, m)
    verify(k: Bits(128), m: Bytes, t: Bits(128)) -> Bool:
      return t == F(k, m)
  reduction R_Mac(A) for PRF(F):
    distinguish(f):
      Q = {}
      m_q <- A.query()
      Q = Q union {m_q}
      t_q = f(m_q)
      (m, t) <- A.forge(t_q)
      return t == f(m) and not (m in Q)
  theorem mac_qv_pow
    assuming PRF(F)
    threat chosen-message adversary (PPT)
    claim: PrfMac is EUF_CMA
    bound: Adv(PRF(F)) + 16 / 2^128
  proof:
    by reduce PRF(F) using R_Mac
    by bad_event(forge_guess) | loss: 16 / 2^128
  refine mac_qv_pow:
    profile: q_T = 16, q_V = 2^128
    target: classical 124 bits
"#;
    let (ir, rep) = compile_and_prove(mac_qv_pow);
    let out = synthesize_any_v3_for_theorem(&ir, &rep.theorems[0]);
    assert!(
        !out.rust_accepted,
        "R5-PRV-01: q_V = 2^128 must fail closed, not fall back to 16"
    );

    // R5-PRV-03: External + inline refine split-brain MUST be rejected!
    let split_refine = r#"
level L3
import std.notions.EUF_CMA
import std.assump.PRF

module MacSplit(secparam lambda = 128):
  stub F: (Bits(128), Bytes) -> Bits(128)
  scheme PrfMac is MAC:
    keygen() -> Bits(128):
      k <-$ Bits(128)
      return k
    tag(k: Bits(128), m: Bytes) -> Bits(128):
      return F(k, m)
    verify(k: Bits(128), m: Bytes, t: Bits(128)) -> Bool:
      return t == F(k, m)
  reduction R_Mac(A) for PRF(F):
    distinguish(f):
      Q = {}
      m_q <- A.query()
      Q = Q union {m_q}
      t_q = f(m_q)
      (m, t) <- A.forge(t_q)
      return t == f(m) and not (m in Q)
  refine mac_split:
    profile: q_T = 16, q_V = 16
  theorem mac_split
    assuming PRF(F)
    threat chosen-message adversary (PPT)
    claim: PrfMac is EUF_CMA
    bound: Adv(PRF(F)) + 16 / 2^128
  proof:
    by reduce PRF(F) using R_Mac
    by bad_event(forge_guess) | loss: 16 / 2^128
  refine:
    profile: q_T = 16, q_V = 1000000
"#;
    let (ir2, rep2) = compile_and_prove(split_refine);
    let out2 = synthesize_any_v3_for_theorem(&ir2, &rep2.theorems[0]);
    assert!(
        !out2.rust_accepted,
        "R5-PRV-03: external + inline refine split-brain must be rejected"
    );
}

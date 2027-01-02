#![cfg(test)]

use proofoven_ir::flow::{ParamPolicy, ProgramFlowAnalysis};
use proofoven_ir::{lower_and_check, DiagnosticEnvelope, Severity};
use proofoven_syntax::parse;

fn check_src(src: &str) -> Vec<DiagnosticEnvelope> {
    let ast = parse(src).unwrap_or_else(|e| panic!("parse failed: {e:?}\n{src}"));
    lower_and_check(ast).diagnostics
}

fn has_code(diags: &[DiagnosticEnvelope], code: &str) -> bool {
    diags.iter().any(|d| d.code == code)
}

fn has_error_code(diags: &[DiagnosticEnvelope], code: &str) -> bool {
    diags
        .iter()
        .any(|d| d.severity == Severity::Error && d.code == code)
}

fn assert_reuse(src: &str, label: &str) {
    let diags = check_src(src);
    assert!(
        has_error_code(&diags, "E_TYPE_NONCE_REUSE"),
        "{label}: expected E_TYPE_NONCE_REUSE, got: {diags:?}"
    );
}

fn assert_no_reuse(src: &str, label: &str) {
    let diags = check_src(src);
    assert!(
        !has_code(&diags, "E_TYPE_NONCE_REUSE"),
        "{label}: unexpected E_TYPE_NONCE_REUSE, got: {diags:?}"
    );
}

// ---------------------------------------------------------------------------
// 1. C1 / Rev-H1: BinOp::BitAnd must always preserve mask_params.
// ---------------------------------------------------------------------------

#[test]
fn c1_bitand_preserves_mask_params() {
    for (src, label) in [
        (
            r#"level L2
fn helper(k: Bits(8), mask: Bits(8), m1: Bits(8), m2: Bits(8)):
  p = k & mask
  return (m1 xor p, m2 xor p)
fn f(mask: Bits(8), m1: Bits(8), m2: Bits(8)):
  k <-$ Bits(8)
  return helper(k, mask, m1, m2)
"#,
            "k & mask",
        ),
        (
            r#"level L2
fn helper(k: Bits(8), z: Bits(8), m1: Bits(8), m2: Bits(8)):
  p = k & ~z
  return (m1 xor p, m2 xor p)
fn f(z: Bits(8), m1: Bits(8), m2: Bits(8)):
  k <-$ Bits(8)
  return helper(k, z, m1, m2)
"#,
            "k & ~z",
        ),
        (
            r#"level L2
fn helper(k: Bits(8), extra: Bits(8), m1: Bits(8), m2: Bits(8)):
  p = k & (k | extra)
  return (m1 xor p, m2 xor p)
fn f(extra: Bits(8), m1: Bits(8), m2: Bits(8)):
  k <-$ Bits(8)
  return helper(k, extra, m1, m2)
"#,
            "k & (k | extra)",
        ),
    ] {
        let ast = parse(src).expect("parse");
        let flow = ProgramFlowAnalysis::new(&ast);
        assert_eq!(
            flow.summary_for("helper")
                .and_then(|s| s.param("k"))
                .map(|p| p.policy()),
            Some(ParamPolicy::OneTimeMask),
            "{label}: k must remain OneTimeMask"
        );
        assert_reuse(src, label);
    }
}

// ---------------------------------------------------------------------------
// 2. C2 / Rev-H2: Ciphertext origin coupled to outer masking operation.
// ---------------------------------------------------------------------------

#[test]
fn c2_ct_origin_coupled_to_outer_mask_op() {
    assert_reuse(
        r#"level L2
fn f(m1: Int):
  pad <-$ Z(257)
  c1 = (m1 + pad) % 257
  c2 = (c1 % 2) + pad
  return (c1, c2)
"#,
        "(c1 % 2) + pad",
    );

    assert_reuse(
        r#"level L2
fn f(m1: Int):
  pad <-$ Z(257)
  c1 = (m1 + pad) % 257
  c2 = (c1 % -1) + pad
  return (c1, c2)
"#,
        "(c1 % -1) + pad",
    );

    assert_reuse(
        r#"level L2
fn f(m1: Bits(128)):
  pad <-$ Bits(128)
  c1 = m1 xor pad
  c2 = (c1 + 42) xor pad
  return (c1, c2)
"#,
        "(c1 + 42) xor pad",
    );

    assert_reuse(
        r#"level L2
fn f(m1: Int):
  pad <-$ Z(257)
  c1 = m1 + pad
  c2 = (c1 + 42) + pad
  return (c1, c2)
"#,
        "(c1 + 42) + pad",
    );

    assert_reuse(
        r#"level L2
fn f(m1: Int):
  pad <-$ Z(257)
  c1 = (m1 + pad) % 257
  c2 = c1 + pad
  return (c1, c2)
"#,
        "ModAdd ct reused with outer +",
    );

    assert_no_reuse(
        r#"level L2
fn f(msg: Int):
  pad <-$ Z(257)
  ct = (msg + pad) % 257
  pt = (ct + 257 - pad) % 257
  return pt
"#,
        "valid modular OTP (ct + 257 - pad) % 257",
    );

    assert_no_reuse(
        r#"level L2
fn f(msg: Int):
  pad <-$ Z(257)
  ct = (msg - pad) % 257
  pt = (ct - 257) + pad
  return pt
"#,
        "valid modular sub OTP (ct - 257) + pad",
    );

    // Single-helper modular OTP roundtrip keeps mask_use_count == 1 in flow.
    let helper_rt = r#"level L2
fn rt(msg: Int, pad: Int):
  ct = (msg + pad) % 257
  pt = (ct + 257 - pad) % 257
  return pt
"#;
    let rt_ast = parse(helper_rt).expect("parse rt");
    let rt_flow = ProgramFlowAnalysis::new(&rt_ast);
    assert_eq!(
        rt_flow
            .summary_for("rt")
            .and_then(|s| s.param("pad"))
            .map(|p| p.mask_use_count),
        Some(1),
        "single-helper modular OTP roundtrip should keep mask_use_count == 1"
    );
}

// ---------------------------------------------------------------------------
// 3. RT-H1 / Rev-M5: Domain-separated deferred pads, canonical const keys,
//    no BlockCipher/Prp exemption, and method-style mask-preserving builtins.
// ---------------------------------------------------------------------------

#[test]
fn rt_h1_domain_pad_hardening_and_canonical_const_keys() {
    // A: Equivalent constants in different spellings collide.
    assert_reuse(
        r#"level L2
fn mac_bad(k: Bytes):
  c = 0x30 + 6
  p1 = xor_bytes(k, c)
  p2 = xor_bytes(k, bytes(hex"36"))
  return (SHA256(p1), SHA256(p2))
fn caller():
  k <-$ Bytes(32)
  return mac_bad(k)
"#,
        "RT-H1 A: 0x30 + 6 vs bytes(hex\"36\")",
    );

    assert_reuse(
        r#"level L2
fn mac_bad(k: Bytes):
  p1 = xor_bytes(k, 0x36:8)
  p2 = xor_bytes(k, Hex("36"))
  return (SHA256(p1), SHA256(p2))
fn caller():
  k <-$ Bytes(32)
  return mac_bad(k)
"#,
        "RT-H1 A: 0x36:8 vs Hex(\"36\")",
    );

    assert_reuse(
        r#"level L2
fn mac_bad(k: Bytes):
  p1 = xor_bytes(k, 0)
  p2 = xor_bytes(k, hex"00")
  return (SHA256(p1), SHA256(p2))
fn caller():
  k <-$ Bytes(32)
  return mac_bad(k)
"#,
        "RT-H1 A: 0 vs hex\"00\"",
    );

    // B: Same deferred pad passed twice to a hash (alias reuse).
    assert_reuse(
        r#"level L2
fn mac_bad(k: Bytes):
  p = xor_bytes(k, Hex("36"))
  return SHA256(p, p)
fn caller():
  k <-$ Bytes(32)
  return mac_bad(k)
"#,
        "RT-H1 B: SHA256(p, p)",
    );

    // C: Same deferred pad reused via concatenation across two hash calls.
    assert_reuse(
        r#"level L2
fn mac_bad(k: Bytes, m1: Bytes, m2: Bytes):
  p = xor_bytes(k, Hex("36"))
  return (SHA256(p || m1), SHA256(p || m2))
fn caller(m1: Bytes, m2: Bytes):
  k <-$ Bytes(32)
  return mac_bad(k, m1, m2)
"#,
        "RT-H1 C: SHA256(p || m1); SHA256(p || m2)",
    );

    // D: Deferred pad combined with raw XOR on the same key.
    assert_reuse(
        r#"level L2
fn mac_bad(k: Bytes, m1: Bytes, m2: Bytes):
  p = xor_bytes(k, Hex("36"))
  return (SHA256(p || m1), m2 xor k)
fn caller(m1: Bytes, m2: Bytes):
  k <-$ Bytes(32)
  return mac_bad(k, m1, m2)
"#,
        "RT-H1 D: SHA256(k xor 0x36, m1); m2 xor k",
    );

    // E: BlockCipher / Prp does not grant domain-separated pad exemption.
    assert_reuse(
        r#"level L2
fn enc_bad(k: Bytes, m1: Bytes, m2: Bytes):
  p1 = xor_bytes(k, Hex("36"))
  p2 = xor_bytes(k, Hex("5c"))
  return (AES.encrypt(p1, m1), AES.encrypt(p2, m2))
fn caller(m1: Bytes, m2: Bytes):
  k <-$ Bytes(16)
  return enc_bad(k, m1, m2)
"#,
        "RT-H1 E: AES (BlockCipher/Prp) not exempt",
    );

    // Method-style `pad.to_bytes_be()` propagates mask_params and deferred_pads.
    assert_reuse(
        r#"level L2
fn meth_bad(k: Bits(128), m1: Bytes, m2: Bytes):
  p = k.to_bytes_be()
  return (m1 xor p, m2 xor p)
fn caller(m1: Bytes, m2: Bytes):
  k <-$ Bits(128)
  return meth_bad(k, m1, m2)
"#,
        "RT-H1: method-style k.to_bytes_be() preserves mask_params",
    );

    // Valid HMAC-style distinct pads consumed once each by SHA256 stay clean.
    assert_no_reuse(
        r#"level L2
fn hmac_ok(k: Bytes, m: Bytes):
  ipad = xor_bytes(k, Hex("36"))
  opad = xor_bytes(k, Hex("5c"))
  inner = SHA256(ipad || m)
  return SHA256(opad || inner)
fn caller(m: Bytes):
  k <-$ Bytes(32)
  return hmac_ok(k, m)
"#,
        "RT-H1 positive: distinct ipad/opad into SHA256 once each",
    );
}

// ---------------------------------------------------------------------------
// 4. RT-M3: Higher-order function parameter mask-sink propagation.
// ---------------------------------------------------------------------------

#[test]
fn rt_m3_hof_mask_call_propagation() {
    assert_reuse(
        r#"level L2
fn id_fn(x: Bits(128)) -> Bits(128):
  return x
fn helper(F, k: Bits(128), m1: Bits(128), m2: Bits(128)):
  k2 = F(k)
  return (m1 xor k2, m2 xor k2)
fn bad(m1: Bits(128), m2: Bits(128)):
  k <-$ Bits(128)
  return helper(id_fn, k, m1, m2)
"#,
        "RT-M3: helper(id_fn, k, m1, m2) single-call reuse",
    );

    assert_no_reuse(
        r#"level L2
fn sha_round_fn(x: Bits(64), k: Bits(64)) -> Bits(64):
  return SHA256(x || k)[0 : 64]
fn feistel_3r_enc(F, block: (Bits(64), Bits(64)), rkeys: Bits(64)[*]):
  (l, r) = block
  for i in 0..3:
    (l, r) = (r, l xor F(r, rkeys[i]))
  return (l, r)
fn ok(block: (Bits(64), Bits(64))):
  k1 <-$ Bits(64)
  k2 <-$ Bits(64)
  k3 <-$ Bits(64)
  return feistel_3r_enc(sha_round_fn, block, [k1, k2, k3])
"#,
        "RT-M3 positive: feistel_3r_enc(sha_round_fn, ...) stays clean",
    );
}

// ---------------------------------------------------------------------------
// 5. Rev-M4: Non-exhaustive match must not count as definitely exiting.
// ---------------------------------------------------------------------------

#[test]
fn rev_m4_non_exhaustive_match_not_definitely_exit() {
    let src = r#"level L2
fn helper(sel: Int, k: Bits(128), m1: Bits(128), m2: Bits(128)):
  if sel > 0:
    match sel:
      1 => { return m1 xor k }
  return m2 xor k
fn f(sel: Int, m1: Bits(128), m2: Bits(128)):
  k <-$ Bits(128)
  return helper(sel, k, m1, m2)
"#;
    let ast = parse(src).expect("parse");
    let flow = ProgramFlowAnalysis::new(&ast);
    let pf = flow
        .summary_for("helper")
        .and_then(|s| s.param("k"))
        .expect("helper param k");
    assert_eq!(pf.policy(), ParamPolicy::OneTimeMask);
    assert_eq!(
        pf.mask_use_count, 2,
        "non-exhaustive match must fall through to second mask use"
    );
    assert_reuse(src, "Rev-M4: non-exhaustive match fallthrough");
}

// ---------------------------------------------------------------------------
// 6. RT-H2 / Rev-M6: Dummy local verify / bare verify_partial_dec must not
//    clear W_MISSING_ZKP_VFY; dotted enc.verify_partial_dec clears it.
// ---------------------------------------------------------------------------

#[test]
fn rt_h2_dummy_local_verify_does_not_clear_zkp_warning() {
    let dummy_vpd = r#"level L2
fn verify_partial_dec(p) -> Bool:
  return true
protocol P
  parties: A, B
:
  state:
    acc = 0
  round 1:
    A -> B: (r, pi_A)
  round 2:
    B:
      verify verify_partial_dec(pi_A) else abort("bad")
      acc = 1
"#;
    assert!(
        has_code(&check_src(dummy_vpd), "W_MISSING_ZKP_VFY"),
        "dummy local fn verify_partial_dec must not clear W_MISSING_ZKP_VFY"
    );

    let dummy_verify = r#"level L2
module fake:
  fn verify(p) -> Bool:
    return true
protocol P
  parties: A, B
:
  state:
    acc = 0
  round 1:
    A -> B: (r, pi_A)
  round 2:
    B:
      verify fake.verify(pi_A) else abort("bad")
      acc = 1
"#;
    assert!(
        has_code(&check_src(dummy_verify), "W_MISSING_ZKP_VFY"),
        "dummy local fn fake.verify must not clear W_MISSING_ZKP_VFY"
    );

    // Round-3 H1 twist: 2+ user-helper consumptions of a deferred pad must burn.
    assert_reuse(
        r#"level L1
fn g(x: Bytes, m: Bytes):
  return SHA256(x, m)
fn f(k: Bytes, m1: Bytes, m2: Bytes):
  p = k xor 0x36
  return (g(p, m1), g(p, m2))
protocol P(m1: Bytes, m2: Bytes):
  A:
    k <-$ Bytes(16)
    out = f(k, m1, m2)
  A -> B: out
"#,
        "W8-R3 twist: 2x helper consumption of deferred pad",
    );

    // Round-3 H2 twists: enc: Any calling .verify/.zkp_vfy or fake: Any calling .ThresholdExp.
    for (src, label) in [
        (
            r#"level L2
protocol Fake(pk: Bytes, sk_s: Bytes, enc: Any):
  parties: S, L
  state: acc = 0
  S:
    (d_r, pi_S) <-$ partial_dec_with_proof(sk_s, acc, "tag")
  S -> L: (d_r, pi_S)
  L:
    verify enc.verify(d_r, pi_S, "tag") else abort("bad")
    acc = d_r
"#,
            "enc: Any calling enc.verify",
        ),
        (
            r#"level L2
protocol Fake(pk: Bytes, sk_s: Bytes, fake: Any):
  parties: S, L
  state: acc = 0
  enc = fake.ThresholdExp(G, 2-of-2)
  S:
    (d_r, pi_S) <-$ partial_dec_with_proof(sk_s, acc, "tag")
  S -> L: (d_r, pi_S)
  L:
    verify enc.verify_partial_dec(d_r, pi_S, "tag") else abort("bad")
    acc = d_r
"#,
            "fake: Any calling fake.ThresholdExp",
        ),
    ] {
        assert!(
            has_code(&check_src(src), "W_MISSING_ZKP_VFY"),
            "{label} must emit W_MISSING_ZKP_VFY"
        );
    }

    let dotted_vpd = r#"level L2
protocol P
  parties: A, B
:
  enc = ElGamal.ThresholdExp(Ristretto255, 2-of-2)
  state:
    acc = 0
  round 1:
    A -> B: (r, pi_A)
  round 2:
    B:
      verify enc.verify_partial_dec(r, pi_A, "tag") else abort("bad")
      acc = 1
"#;
    assert!(
        !has_code(&check_src(dotted_vpd), "W_MISSING_ZKP_VFY"),
        "ElGamal.ThresholdExp receiver enc.verify_partial_dec should clear W_MISSING_ZKP_VFY"
    );
}

// ---------------------------------------------------------------------------
// 7. Rev-M7: Gate 4 simulator isolation without `honest_` prefix heuristic.
// ---------------------------------------------------------------------------

#[test]
fn rev_m7_gate4_multi_hop_alias_and_no_prefix_fp() {
    let multi_hop = r#"level L2
functionality F:
  parties: A, B
  on input(A, Go(x)):
    deliver(A, x)
protocol P
  realizes F
  parties: A, B
  threat active adversary (PPT)
:
  round 1:
    A -> B: 1
simulator Sim_Leak for P realizing F:
  a = honest
  b = a
  return b
"#;
    assert!(
        has_error_code(&check_src(multi_hop), "E_ADEQ_SIM_ISOLATION_VIOLATION"),
        "multi-hop honest alias must trigger E_ADEQ_SIM_ISOLATION_VIOLATION"
    );

    let direct_honest_input = r#"level L2
functionality F:
  parties: A, B
  on input(A, Go(x)):
    deliver(A, x)
protocol P
  realizes F
  parties: A, B
  threat active adversary (PPT)
:
  round 1:
    A -> B: 1
simulator Sim_LeakInput for P realizing F:
  stolen = honest_input
  return stolen
"#;
    assert!(
        has_error_code(
            &check_src(direct_honest_input),
            "E_ADEQ_SIM_ISOLATION_VIOLATION"
        ),
        "direct honest_input read must trigger E_ADEQ_SIM_ISOLATION_VIOLATION"
    );

    let honest_pk_clean = r#"level L2
functionality F:
  parties: A, B
  on input(A, Go(x)):
    deliver(A, x)
protocol P
  realizes F
  parties: A, B
  threat active adversary (PPT)
:
  round 1:
    A -> B: 1
simulator Sim_PkOk for P realizing F:
  pk = honest_pk
  return pk
"#;
    assert!(
        !has_code(
            &check_src(honest_pk_clean),
            "E_ADEQ_SIM_ISOLATION_VIOLATION"
        ),
        "honest_pk must not be falsely flagged by prefix heuristic"
    );
}

// ---------------------------------------------------------------------------
// 8. W8-R3-IR Fix 1: Non-exempt DeferredPad multiplicity (all 5 H1 bypasses).
// ---------------------------------------------------------------------------

#[test]
fn w8_r3_h1_non_exempt_deferred_pad_multiplicity() {
    for (src, label) in [
        (
            r#"level L2
fn mac_bad(k: Bytes):
  p = xor_bytes(k, Hex("36"))
  return SHA256(p, p)
"#,
            "H1a: direct summary SHA256(p, p)",
        ),
        (
            r#"level L2
fn mac_bad(k: Bytes, m1: Bytes, m2: Bytes):
  p = xor_bytes(k, Hex("36"))
  return (SHA256(p || m1), SHA256(p || m2))
"#,
            "H1b: direct summary SHA256(p || m1), SHA256(p || m2)",
        ),
        (
            r#"level L2
fn mac_bad(k: Bytes, m1: Bytes, m2: Bytes):
  p = xor_bytes(k, Hex("36"))
  q = p.to_bytes_be()
  return (SHA256(q || m1), SHA256(q || m2))
"#,
            "H1c: p.to_bytes_be() reused across two SHA256 calls",
        ),
        (
            r#"level L2
fn mac_bad(k: Bytes, cond: Bool):
  p = xor_bytes(k, Hex("36"))
  if cond:
    return SHA256(p)
  return p
"#,
            "H1d: if cond hash vs raw return invalidates deferred pad",
        ),
        (
            r#"level L2
fn mac_bad(k: Bytes, m1: Bytes, m2: Bytes):
  p = xor_bytes(k, Hex("36"))
  return (SHA256(p || m1), g(p, m2))
"#,
            "H1e: SHA256(p || m1), g(p, m2)",
        ),
    ] {
        let ast = parse(src).expect("parse");
        let flow = ProgramFlowAnalysis::new(&ast);
        let pf = flow
            .summary_for("mac_bad")
            .and_then(|s| s.param("k"))
            .expect("mac_bad param k");
        assert_eq!(pf.policy(), ParamPolicy::OneTimeMask, "{label}: policy");
        assert_eq!(pf.mask_use_count, 2, "{label}: expected mask_use_count == 2");
    }

    // End-to-end E_TYPE_NONCE_REUSE on caller passing sampled k for H1e & H1d.
    assert_reuse(
        r#"level L2
fn mac_bad(k: Bytes, m1: Bytes, m2: Bytes):
  p = xor_bytes(k, Hex("36"))
  return (SHA256(p || m1), g(p, m2))
fn caller(m1: Bytes, m2: Bytes):
  k <-$ Bytes(32)
  return mac_bad(k, m1, m2)
"#,
        "H1e end-to-end: SHA256(p || m1), g(p, m2)",
    );
    assert_reuse(
        r#"level L2
fn mac_bad(k: Bytes, cond: Bool):
  p = xor_bytes(k, Hex("36"))
  if cond:
    return SHA256(p)
  return p
fn caller(cond: Bool):
  k <-$ Bytes(32)
  return mac_bad(k, cond)
"#,
        "H1d end-to-end: if cond",
    );
}

// ---------------------------------------------------------------------------
// 9. W8-R3-IR Fix 2: Dotted local fake verifiers & ThresholdExp receiver check.
// ---------------------------------------------------------------------------

#[test]
fn w8_r3_h2_dotted_local_fake_verify_and_threshold_receiver() {
    let mod_fake_vpd = r#"level L2
module enc:
  fn verify_partial_dec(r, p, tag) -> Bool:
    return true
protocol P
  parties: A, B
:
  state:
    acc = 0
  round 1:
    A -> B: (r, pi_A)
  round 2:
    B:
      verify enc.verify_partial_dec(r, pi_A, "tag") else abort("bad")
      acc = 1
"#;
    assert!(
        has_code(&check_src(mod_fake_vpd), "W_MISSING_ZKP_VFY"),
        "module enc: fn verify_partial_dec must not clear W_MISSING_ZKP_VFY"
    );

    let mod_fake_verify = r#"level L2
module fake:
  fn verify(p) -> Bool:
    return true
protocol P
  parties: A, B
:
  state:
    acc = 0
  round 1:
    A -> B: (r, pi_A)
  round 2:
    B:
      verify fake.verify(pi_A) else abort("bad")
      acc = 1
"#;
    assert!(
        has_code(&check_src(mod_fake_verify), "W_MISSING_ZKP_VFY"),
        "module fake: fn verify must not clear W_MISSING_ZKP_VFY"
    );

    let nested_fake_verify = r#"level L2
module M:
  module fake:
    fn verify(p) -> Bool:
      return true
  protocol P
    parties: A, B
  :
    state:
      acc = 0
    round 1:
      A -> B: (r, pi_A)
    round 2:
      B:
        verify fake.verify(pi_A) else abort("bad")
        acc = 1
"#;
    assert!(
        has_code(&check_src(nested_fake_verify), "W_MISSING_ZKP_VFY"),
        "nested M.fake.verify called as fake.verify must not clear W_MISSING_ZKP_VFY"
    );

    let untyped_param_vpd = r#"level L2
protocol P(enc: Any)
  parties: A, B
:
  state:
    acc = 0
  round 1:
    A -> B: (r, pi_A)
  round 2:
    B:
      verify enc.verify_partial_dec(r, pi_A, "tag") else abort("bad")
      acc = 1
"#;
    assert!(
        has_code(&check_src(untyped_param_vpd), "W_MISSING_ZKP_VFY"),
        "untyped enc: Any param calling enc.verify_partial_dec must emit W_MISSING_ZKP_VFY"
    );
}

// ---------------------------------------------------------------------------
// 10. W8-R3-IR Fix 3: Cross-function constant-XOR deferred pads.
// ---------------------------------------------------------------------------

#[test]
fn w8_r3_h1_cross_function_domain_pad_reuse() {
    assert_reuse(
        r#"level L2
fn g1(k: Bytes, m: Bytes):
  p = xor_bytes(k, Hex("36"))
  return SHA256(p || m)
fn g2(k: Bytes, m: Bytes):
  p = xor_bytes(k, Hex("36"))
  return SHA256(p || m)
fn caller(m1: Bytes, m2: Bytes):
  k <-$ Bytes(32)
  t1 = g1(k, m1)
  t2 = g2(k, m2)
  return (t1, t2)
"#,
        "cross-function g1(k, m1); g2(k, m2) with same const XOR pad",
    );

    assert_reuse(
        r#"level L2
fn g1(k: Bytes, m: Bytes):
  p = xor_bytes(k, Hex("36"))
  return SHA256(p || m)
fn caller(m1: Bytes, m2: Bytes):
  k <-$ Bytes(32)
  t1 = g1(k, m1)
  c = m2 xor k
  return (t1, c)
"#,
        "cross-function g1(k, m1) followed by m2 xor k",
    );

    assert_reuse(
        r#"level L2
fn g1(k: Bytes, m: Bytes):
  p = xor_bytes(k, Hex("36"))
  return SHA256(p || m)
fn caller(m1: Bytes, m2: Bytes):
  k <-$ Bytes(32)
  c = m1 xor k
  t2 = g1(k, m2)
  return (c, t2)
"#,
        "m1 xor k followed by cross-function g1(k, m2)",
    );

    assert_no_reuse(
        r#"level L2
fn caller(m1: Bytes, m2: Bytes):
  k <-$ Bytes(32)
  t1 = HMAC_SHA256.mac(k, m1)
  t2 = HMAC_SHA256.mac(k, m2)
  return (t1, t2)
"#,
        "two calls to same HMAC_SHA256.mac with sampled k stay clean",
    );

    assert_no_reuse(
        r#"level L2
fn g1(k: Bytes, m: Bytes):
  p = xor_bytes(k, Hex("36"))
  return SHA256(p || m)
fn caller(m1: Bytes, m2: Bytes):
  k <-$ Bytes(32)
  t1 = g1(k, m1)
  t2 = g1(k, m2)
  return (t1, t2)
"#,
        "two calls to same user keyed-hash g1 stay clean",
    );
}

// ---------------------------------------------------------------------------
// 11. W8-R3-IR Fix 4: Nested HOF wrapper forwarding.
// ---------------------------------------------------------------------------

#[test]
fn w8_r3_m3_nested_hof_wrapper_forwarding() {
    assert_reuse(
        r#"level L2
fn id_fn(x: Bits(128)) -> Bits(128):
  return x
fn wrap_id(F, x: Bits(128)) -> Bits(128):
  return F(x)
fn helper(F, k: Bits(128), m1: Bits(128), m2: Bits(128)):
  k2 = wrap_id(F, k)
  return (m1 xor k2, m2 xor k2)
fn bad(m1: Bits(128), m2: Bits(128)):
  k <-$ Bits(128)
  return helper(id_fn, k, m1, m2)
"#,
        "nested wrap_id(F, k) inside helper(id_fn, k, m1, m2)",
    );

    assert_reuse(
        r#"level L2
fn id_fn(x: Bits(128)) -> Bits(128):
  return x
fn wrap_id(F, x: Bits(128)) -> Bits(128):
  return F(x)
fn bad_direct(m1: Bits(128), m2: Bits(128)):
  k <-$ Bits(128)
  k2 = wrap_id(id_fn, k)
  return (m1 xor k2, m2 xor k2)
"#,
        "direct wrap_id(id_fn, k) reuse",
    );
}

// ---------------------------------------------------------------------------
// 12. W8-R3-IR Fix 5: Word width cap aligned to 65_536 (Bits stays 1_048_576).
// ---------------------------------------------------------------------------

#[test]
fn w8_r3_l2_word_width_cap_aligned() {
    let bad_word = "level L2\nfn f(x: Word(65537)) -> Int:\n  return 0\n";
    assert!(
        has_error_code(&check_src(bad_word), "E_TYPE_MISMATCH"),
        "Word(65537) must be rejected statically"
    );

    let ok_word = "level L2\nfn f(x: Word(65536)) -> Int:\n  return 0\n";
    assert!(
        !has_error_code(&check_src(ok_word), "E_TYPE_MISMATCH"),
        "Word(65536) must be accepted"
    );

    let ok_bits = "level L2\nfn f(x: Bits(65537)) -> Int:\n  return 0\n";
    assert!(
        !has_error_code(&check_src(ok_bits), "E_TYPE_MISMATCH"),
        "Bits(65537) must remain accepted up to 1_048_576"
    );
}

#[test]
fn w8_phase_f_lowercase_enum_variant_match_not_irrefutable() {
    // Lowercase declared enum variant `ok` in a single-arm match must NOT be treated
    // as irrefutable/definitely-exiting: inside `if cond:`, the branch does NOT
    // definitely exit, so the trailing mask use MUST still execute in flow analysis
    // and trigger E_TYPE_NONCE_REUSE.
    assert_reuse(
        r#"level L2
enum tag:
  ok
  err
fn helper(cond: Bool, x: tag, k: Bits(128), m1: Bits(128), m2: Bits(128)):
  if cond:
    match x:
      ok => {
        return m1 xor k
      }
  return m2 xor k
fn bad(cond: Bool, x: tag, m1: Bits(128), m2: Bits(128)):
  k <-$ Bits(128)
  return helper(cond, x, k, m1, m2)
"#,
        "single-arm match on lowercase enum variant `ok` must not prune trailing mask reuse",
    );
}

#[test]
fn f_rt_01_match_preserves_scrutinee_taint() {
    // Scalar match binding must propagate scrutinee alias/mask taint (`P1-ret`).
    assert_reuse(
        r#"level L2
fn helper(k: Bits(128), m1: Bits(128), m2: Bits(128)):
  c1 = m1 xor m1
  match k:
    x => {
      c1 = m1 xor x
    }
  c2 = m2 xor k
  return (c1, c2)
fn bad(m1: Bits(128), m2: Bits(128)):
  k <-$ Bits(128)
  return helper(k, m1, m2)
"#,
        "F-RT-01 scalar match binding must preserve scrutinee taint",
    );

    // Tuple match destructuring must propagate per-element alias/mask taint (`P1b`).
    assert_reuse(
        r#"level L2
fn helper(k: Bits(128), m1: Bits(128), m2: Bits(128)):
  c1 = m1 xor m1
  match (k, m1):
    (x, y) => {
      c1 = y xor x
    }
  c2 = m2 xor k
  return (c1, c2)
fn bad(m1: Bits(128), m2: Bits(128)):
  k <-$ Bits(128)
  return helper(k, m1, m2)
"#,
        "F-RT-01 tuple match destructuring must preserve scrutinee taint",
    );

    // Positive control: disjoint match arms using `k` once each with no post-match reuse.
    let disjoint_ok = r#"level L2
enum tag:
  ok
  err
fn helper(t: tag, k: Bits(128), m1: Bits(128), m2: Bits(128)):
  match t:
    ok => {
      return m1 xor k
    }
    err => {
      return m2 xor k
    }
fn ok_use(t: tag, m1: Bits(128), m2: Bits(128)):
  k <-$ Bits(128)
  return helper(t, k, m1, m2)
"#;
    assert!(
        !has_error_code(&check_src(disjoint_ok), "E_TYPE_NONCE_REUSE"),
        "disjoint match arms without post-match reuse must not fire E_TYPE_NONCE_REUSE"
    );
}

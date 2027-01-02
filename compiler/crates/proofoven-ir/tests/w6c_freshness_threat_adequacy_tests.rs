#![cfg(test)]

use std::fs;
use std::path::{Path, PathBuf};

use proofoven_ir::flow::{ParamPolicy, ProgramFlowAnalysis};
use proofoven_ir::threat::parse_structured_threat;
use proofoven_ir::{all_primitives, lower_and_check, scan_legacy_primitives, DiagnosticEnvelope, Severity};
use proofoven_syntax::{parse, parse_threat_models};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .and_then(Path::parent)
        .expect("repo root")
        .to_path_buf()
}

fn read_w6_fixture(name: &str) -> String {
    let p = repo_root()
        .join("specs/17-verified-reliability/oracles/fixtures/w6")
        .join(name);
    fs::read_to_string(&p).unwrap_or_else(|e| panic!("failed reading {}: {e}", p.display()))
}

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

// ---------------------------------------------------------------------------
// 1. Freshness & Flow (w6_05, w6_06, w6_08, w6_13, EXT-GW5-76/91/92/112/127/133/135/161/170/198, AUD-IR-01)
// ---------------------------------------------------------------------------

#[test]
fn w6_05_freshness_map_list_tuple_and_reassignment() {
    let src = read_w6_fixture("w6_05_deep_syn04_freshness_map_list.oven");
    let diags = check_src(&src);
    let count = diags
        .iter()
        .filter(|d| d.code == "E_TYPE_NONCE_REUSE" && d.severity == Severity::Error)
        .count();
    assert!(
        count >= 3,
        "expected E_TYPE_NONCE_REUSE for map, list, and reassignment (got {count}): {diags:?}"
    );

    let tup = r#"
level L2
fn otp_reuse_tuple(m1: Bits(128), m2: Bits(128)) -> (Bits(128), Bits(128)):
  pad <-$ Bits(128)
  let t = (pad, m1)
  let c1 = m1 xor t[0]
  let c2 = m2 xor t[0]
  return (c1, c2)
"#;
    assert!(has_error_code(&check_src(tup), "E_TYPE_NONCE_REUSE"));
}

#[test]
fn w6_06_pipe_lambda_reuse_and_single_use_lambda_clean() {
    let src = read_w6_fixture("w6_06_r5syn01_freshness_lambda.oven");
    assert!(has_error_code(&check_src(&src), "E_TYPE_NONCE_REUSE"));

    // EXT-GW5-198: single-use captured lambda must NOT falsely report loop-nested reuse.
    let single_use = r#"
level L2
fn f(m: Bits(128)) -> Bits(128):
  r <-$ Bits(128)
  g = (x) => x xor r
  return g(m)
"#;
    let diags = check_src(single_use);
    assert!(
        !has_code(&diags, "E_TYPE_NONCE_REUSE"),
        "single-use lambda must not fire E_TYPE_NONCE_REUSE: {diags:?}"
    );

    // Calling the same lambda closure on two distinct messages MUST fire reuse.
    let two_use = r#"
level L2
fn f(m1: Bits(128), m2: Bits(128)) -> (Bits(128), Bits(128)):
  r <-$ Bits(128)
  g = (x) => x xor r
  return (g(m1), g(m2))
"#;
    assert!(has_error_code(&check_src(two_use), "E_TYPE_NONCE_REUSE"));
}

#[test]
fn w6_08_comment_two_time_pad_does_not_suppress() {
    let src = read_w6_fixture("w6_08_r3inv08_comment_two_time_pad.oven");
    assert!(has_error_code(&check_src(&src), "E_TYPE_NONCE_REUSE"));

    let block_comment = r#"
/*
@allow(two_time_pad)
*/
level L2
fn bad_otp(m1: Bits(128), m2: Bits(128)) -> (Bits(128), Bits(128)):
  k <-$ Bits(128)
  return (m1 xor k, m2 xor k)
"#;
    assert!(has_error_code(&check_src(block_comment), "E_TYPE_NONCE_REUSE"));
}

#[test]
fn w6_13_rfc8446_nonce_schedule_clean_and_duplicate_seq_rejected() {
    let src = read_w6_fixture("w6_13_aud_ir03_rfc8446_nonce_schedule.oven");
    let diags = check_src(&src);
    assert!(
        !has_code(&diags, "E_TYPE_NONCE_REUSE"),
        "RFC 8446 nonce schedule must not emit E_TYPE_NONCE_REUSE: {diags:?}"
    );

    let dup_seq = src.replace(
        "Hex(\"00000000000000000000000000000002\")",
        "Hex(\"00000000000000000000000000000001\")",
    );
    assert!(has_error_code(&check_src(&dup_seq), "E_TYPE_NONCE_REUSE"));
}

#[test]
fn freshness_ext_gw5_91_92_112_127_135_161_170_and_aud_ir_01() {
    // EXT-GW5-91: len(c1) xor r
    let ct_len = r#"
level L2
fn otp_ct(m1: Bits(128)) -> (Bits(128), Bits(128)):
  r <-$ Bits(128)
  c1 = r xor m1
  c2 = len(c1) xor r
  return (c1, c2)
"#;
    assert!(has_error_code(&check_src(ct_len), "E_TYPE_NONCE_REUSE"));

    // EXT-GW5-92: (r & 0) xor r
    let self_zero = r#"
level L2
fn otp_same(m1: Bits(128)) -> (Bits(128), Bits(128)):
  r <-$ Bits(128)
  c1 = r xor m1
  c2 = (r & 0) xor r
  return (c1, c2)
"#;
    assert!(has_error_code(&check_src(self_zero), "E_TYPE_NONCE_REUSE"));

    // EXT-GW5-112: helper consumes one parameter across two masks internally
    let helper_reuse = r#"
level L2
fn two_mask(k: Bits(128), m1: Bits(128), m2: Bits(128)) -> (Bits(128), Bits(128)):
  c1 = k xor m1
  c2 = k xor m2
  return (c1, c2)
fn caller(m1: Bits(128), m2: Bits(128)) -> (Bits(128), Bits(128)):
  r <-$ Bits(128)
  return two_mask(r, m1, m2)
"#;
    assert!(has_error_code(&check_src(helper_reuse), "E_TYPE_NONCE_REUSE"));

    // EXT-GW5-127: conditional pad alias `if sel then r1 else r2`
    let if_pad = r#"
level L2
fn cond_pad(sel: Bool, m1: Bits(128), m2: Bits(128)) -> (Bits(128), Bits(128)):
  r1 <-$ Bits(128)
  r2 <-$ Bits(128)
  r = if sel then r1 else r2
  return (r xor m1, r xor m2)
"#;
    assert!(has_error_code(&check_src(if_pad), "E_TYPE_NONCE_REUSE"));

    // EXT-GW5-135: arm-order independent `match` merge
    let match_a = r#"
level L2
fn m_test(sel: Int, m1: Bits(128), m2: Bits(128)) -> (Bits(128), Bits(128)):
  r <-$ Bits(128)
  c1 = r xor m1
  z = r
  match sel:
    1 => { z = r }
    0 => { z = m2 }
  c2 = z xor m2
  return (c1, c2)
"#;
    let match_b = r#"
level L2
fn m_test(sel: Int, m1: Bits(128), m2: Bits(128)) -> (Bits(128), Bits(128)):
  r <-$ Bits(128)
  c1 = r xor m1
  z = r
  match sel:
    0 => { z = m2 }
    1 => { z = r }
  c2 = z xor m2
  return (c1, c2)
"#;
    assert!(has_error_code(&check_src(match_a), "E_TYPE_NONCE_REUSE"));
    assert!(has_error_code(&check_src(match_b), "E_TYPE_NONCE_REUSE"));

    // EXT-GW5-161: dead branch and zero-iteration loop skipped
    let dead = r#"
level L2
fn dead_cf(m1: Bits(128), m2: Bits(128)) -> Bits(128):
  pad <-$ Bits(128)
  c1 = pad xor m1
  if false:
    c2 = pad xor m2
  for i in 0..0:
    c3 = pad xor m2
  return c1
"#;
    assert!(!has_code(&check_src(dead), "E_TYPE_NONCE_REUSE"));

    // AUD-IR-01: persistent `state: pad` reused across `on query` handlers
    let handler_reuse = r#"
level L2
protocol StaticPadOracle
  parties: A, B
  threat active adversary (PPT)
:
  state:
    pad = <-$ Bits(128)
  on query(m1):
    output(m1 xor pad)
  on query(m2):
    output(m2 xor pad)
"#;
    assert!(has_error_code(&check_src(handler_reuse), "E_TYPE_NONCE_REUSE"));

    // EXT-GW5-170: 80-deep helper forwarding chain converges in one SCC pass
    let mut chain = String::from("level L2\nfn g(x, m):\n  return x xor m\n");
    chain.push_str("fn h0(x, m):\n  return g(x, m)\n");
    for i in 1..80 {
        chain.push_str(&format!("fn h{i}(x, m):\n  return h{}(x, m)\n", i - 1));
    }
    chain.push_str("fn top(m1, m2):\n  pad <-$ Bits(128)\n  return (h79(pad, m1), h79(pad, m2))\n");
    let ast = parse(&chain).expect("parse 80-deep chain");
    let flow = ProgramFlowAnalysis::new(&ast);
    assert_eq!(
        flow.summary_for("h79")
            .and_then(|s| s.param("x"))
            .map(|p| p.policy()),
        Some(ParamPolicy::OneTimeMask)
    );
    assert!(has_error_code(&check_src(&chain), "E_TYPE_NONCE_REUSE"));
}

// ---------------------------------------------------------------------------
// 2. Primitives (w6_01, w6_02, S17-A-11)
// ---------------------------------------------------------------------------

#[test]
fn w6_01_and_w6_02_legacy_detection_not_suppressed() {
    let f01 = parse(&read_w6_fixture("w6_01_deep_syn01_decoy_md5.oven")).expect("parse w6_01");
    let findings01 = scan_legacy_primitives(&f01);
    assert!(
        findings01
            .iter()
            .any(|f| f.primitive.name == "MD5" && !f.allowed_by_attr),
        "decoy MD5 scheme must not suppress std.legacy.MD5: {findings01:?}"
    );

    let f02 = parse(&read_w6_fixture("w6_02_deep_syn01_comment_allow_md5.oven")).expect("parse w6_02");
    let findings02 = scan_legacy_primitives(&f02);
    assert!(
        findings02
            .iter()
            .any(|f| f.primitive.name == "MD5" && !f.allowed_by_attr),
        "trailing comment // #![allow(legacy_primitive)] must not suppress MD5: {findings02:?}"
    );

    let alias_idx = parse(
        "level L2\nfn f(x: Bytes) -> Bytes:\n  let ns = std.legacy\n  return ns[\"MD5\"].hash(x)\n",
    )
    .expect("parse alias_idx");
    assert!(scan_legacy_primitives(&alias_idx)
        .iter()
        .any(|f| f.primitive.name == "MD5" && !f.allowed_by_attr));
}

#[test]
fn s17_a11_constant_time_catalog_flags_honest() {
    let ct_true: Vec<&str> = all_primitives()
        .iter()
        .filter(|p| p.constant_time)
        .map(|p| p.name)
        .collect();
    for expected_false in ["RSA_OAEP", "RSA_PSS", "MLDSA", "Ed25519", "X25519", "SHA512", "HKDF", "Schnorr"] {
        assert!(
            !ct_true.contains(&expected_false),
            "{expected_false} must not claim constant_time: true without verification"
        );
    }
    for expected_true in ["MLKEM", "P256", "Ristretto255", "ChaCha20_Poly1305", "Ascon", "SPECK"] {
        assert!(
            ct_true.contains(&expected_true),
            "dudect-verified {expected_true} should remain constant_time: true"
        );
    }
}

// ---------------------------------------------------------------------------
// 3. Threat & Adequacy (w6_09, w6_10, w6_11, AUD-THR-2, R2-UX-06, EXT-GW5-119/172/173/205/206/221)
// ---------------------------------------------------------------------------

#[test]
fn w6_09_w6_10_w6_11_and_threat_subsumption() {
    let d09 = check_src(&read_w6_fixture("w6_09_r4ir06_threat_5of2.oven"));
    assert!(
        has_error_code(&d09, "E_ADEQ_THREAT_PARTY_COUNT") || has_error_code(&d09, "E_THREAT_INVALID"),
        "expected threshold error on 5-of-2: {d09:?}"
    );

    let d10 = check_src(&read_w6_fixture("w6_10_r4ir07_threat_label_nonquantum.oven"));
    assert!(!has_code(&d10, "E_ADEQ_QUANTUM_RO_MISMATCH"), "{d10:?}");
    assert!(
        parse_threat_models("malicious (PPT) label \"in ROM(H) and QROM(G)\"").is_empty(),
        "quoted label must never inject idealized models"
    );

    let d11 = check_src(&read_w6_fixture("w6_11_aud_thr1_unbounded_ignored.oven"));
    assert!(
        has_error_code(&d11, "E_THREAT_INVALID"),
        "unbounded adversary with computational assumption must fail: {d11:?}"
    );

    // Duplicate conflicting thresholds rejected
    assert!(parse_structured_threat("malicious (1-of-2, 2-of-3, PPT)").is_err());

    // AUD-THR-2: exact (t, n) subsumption
    let t_1of2 = parse_structured_threat("semi-honest (1-of-2, PPT)").expect("parse 1-of-2");
    let t_1of3 = parse_structured_threat("semi-honest (1-of-3, PPT)").expect("parse 1-of-3");
    let t_2of3 = parse_structured_threat("semi-honest (2-of-3, PPT)").expect("parse 2-of-3");
    assert!(!t_1of2.subsumes(&t_1of3));
    assert!(!t_1of3.subsumes(&t_1of2));
    assert!(t_2of3.subsumes(&t_1of3));
}

#[test]
fn adequacy_gates_1_3_4_7_hardened() {
    // Gate 1 (EXT-GW5-172): case ... using does not bypass stateful collapse
    let g1 = r#"
level L2
functionality F:
  parties: A, B
  state: s = 0
protocol P
  realizes F
  parties: A, B
  threat active adversary (PPT)
:
  round 1:
    A -> B: 1
  round 2:
    B -> A: 2
simulator SimFake for P realizing F:
  output 0
theorem t
  claim: Real(P) === Real(P)
proof:
  case corrupt(A) using SimFake:
    by egg
"#;
    assert!(has_error_code(&check_src(g1), "E_ADEQ_STATEFUL_COLLAPSE"));

    // Gate 3 (EXT-GW5-173 & EXT-GW5-221): lowercase ZKP.soundness + extract inside reduction/helper
    let g3 = r#"
level L2
import std.crypto.ZKP
import std.assump.DDH
algebra G : PrimeOrderGroup(secparam = 128)
game Real:
  x <-$ Z_q
  return x
game Ideal:
  y <-$ Z_q
  return y
fn helper_ext(ch):
  return ZKP.extract(ch)
reduction R(ch) for DDH(G):
  e = helper_ext(ch)
  return ch
theorem t
  requires ZKP.soundness
  assuming DDH(G)
  claim: Real ~=_c Ideal
  bound: Adv(DDH(G))
proof:
  Real ~> Ideal by reduce DDH(G) using R | loss: Adv(DDH(G))
"#;
    assert!(has_error_code(&check_src(g3), "E_ADEQ_WEAK_PRIMITIVE"));

    // Gate 4 (EXT-GW5-119): honest alias, bracket index, and non-hardcoded field
    let g4_sim = r#"
level L2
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
simulator Sim_B for P realizing F:
  h = honest
  out = h["custom_secret"]
  output out
"#;
    assert!(has_error_code(&check_src(g4_sim), "E_ADEQ_SIM_ISOLATION_VIOLATION"));

    // Gate 4 (AUD-IR-02 / EXT-GW5-205): DDH(G) != DDH(H)
    let g4_args = r#"
level L2
game Real:
  x <-$ Z_q
  return x
game Ideal:
  y <-$ Z_q
  return y
reduction R_H(ch) for DDH(H):
  return ch
theorem mismatch_args
  assuming DDH(G)
  claim: Real ~=_c Ideal
  bound: Adv(DDH(G))
proof:
  Real ~> Ideal by reduce DDH(H) using R_H | loss: Adv(DDH(H))
"#;
    assert!(has_error_code(&check_src(g4_args), "E_ADEQ_UNDECLARED_ASSUMPTION"));

    // Gate 4 (R2-UX-06): hybrid disjunction `by reduce (DDH(G) | MLWE)` matches `assuming DDH(G) | MLWE`
    let g4_hybrid = r#"
level L2
game Real:
  x <-$ Z_q
  return x
game Ideal:
  y <-$ Z_q
  return y
theorem hybrid_ok
  assuming DDH(G) | MLWE
  claim: Real ~=_c Ideal
  bound: Adv(DDH(G)) + Adv(MLWE)
proof:
  Real ~> Ideal by reduce (DDH(G) | MLWE) | loss: Adv(DDH(G))
"#;
    let d_hyb = check_src(g4_hybrid);
    assert!(!has_code(&d_hyb, "E_ADEQ_UNDECLARED_ASSUMPTION"), "{d_hyb:?}");

    // Gate 7 (EXT-GW5-206): local-only protocol + else-branch state read
    let g7_local = r#"
level L2
functionality F:
  parties: A, B
  state: last = 0
  on input(A, Put(x)):
    last = x
  on input(A, Get(c)):
    if c:
      v = 0
    else:
      v = last
    deliver(B, Res(v))
protocol P
  realizes F
  parties: A, B
  threat active adversary (1-of-2, PPT)
:
  round 1:
    A:
      k <-$ Bits(128)
    A -> B: k
"#;
    assert!(has_error_code(&check_src(g7_local), "E_ADEQ_STATE_MISMATCH"));
}

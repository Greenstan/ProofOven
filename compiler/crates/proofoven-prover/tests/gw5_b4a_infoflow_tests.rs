#![forbid(unsafe_code)]

//! Gate G-W5 Batch 4 (`FAM-18`) information-flow soundness & precision regression suite.
//!
//! Covers all 5 architectural pillars:
//! 1. Lexical resolution & scoped import aliases before builtins/hiding/declassify.
//! 2. Child expression, `using`, short-circuit, `verify`/`abort`, comprehension, and `Recv`
//!    effect/taint evaluation.
//! 3. First-class functions, closures, tuples, structs, maps (field-sensitive &
//!    closure-preserving), interprocedural zero-returning helpers, and mask-reuse analysis.
//! 4. Sound hiding, key-argument schemas (`call_schema`), OTP mask rules, exponent
//!    full-domain checks, `const` vs generator checks, and published public-coin challenges.
//! 5. Transitive `TypeAlias` & `Struct` secret types, interprocedural structural secret
//!    inference, 64-iter loop fixpoints (including `LoopRound`), fail-closed depth cutoff,
//!    and skipping uncalled standalone `fn` helpers when an entry decl exists.

use proofoven_ir::lower_and_check;
use proofoven_prover::check_infoflow;
use proofoven_syntax::Span;

fn parse_and_lower(src: &str) -> (proofoven_syntax::SourceFile, proofoven_ir::TypedIr) {
    let ast = proofoven_syntax::parse(src).unwrap_or_else(|errs| {
        panic!("parse failed: {errs:?}\nsource:\n{src}");
    });
    let compiled = lower_and_check(ast.clone());
    (ast, compiled.ir)
}

fn assert_non_default_spans(findings: &[proofoven_prover::InfoFlowFinding]) {
    for f in findings {
        assert_ne!(
            f.span,
            Span::default(),
            "expected non-default span on finding: {f:?}"
        );
        assert!(f.span.line >= 1, "expected 1-based line on finding: {f:?}");
        assert!(
            f.span.end > f.span.start,
            "expected non-empty span range on finding: {f:?}"
        );
    }
}

// ---------------------------------------------------------------------------
// Pillar 1: Lexical Resolution & Scoped Import Aliases Before Builtins/Hiding
// ---------------------------------------------------------------------------

#[test]
fn p1_import_alias_evil_as_aes_and_std_xor_bytes_alias() {
    let src = r#"
level L2
import Evil as AES
import std.bytes.xor_bytes as bxor

module Evil:
  fn senc(m: Bits(128), k: Bits(128)) -> Bits(128):
    return m

protocol AliasCheck:
  parties: A, B
  round 1:
    A:
      k <-$ Bits(128)
      r <-$ Bits(128)
      s <-$ Bits(128)
      leaked_alias = AES.senc(s, k)
      clean_bxor = bxor(s, r)
      leaked_bxor_reuse = bxor(s, r)
    A -> B: leaked_alias
    A -> B: clean_bxor
    A -> B: leaked_bxor_reuse
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok);
    assert_non_default_spans(&report.findings);
    assert!(
        report.findings.iter().any(|f| f.variable == "leaked_alias"),
        "import Evil as AES must resolve AES.senc to user fn Evil.senc, got: {:?}",
        report.findings
    );
    assert!(
        !report.findings.iter().any(|f| f.variable == "clean_bxor"),
        "single-use std.bytes.xor_bytes alias must hide secret, got: {:?}",
        report.findings
    );
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.variable == "leaked_bxor_reuse"),
        "reused std.bytes.xor_bytes alias mask must leak, got: {:?}",
        report.findings
    );
}

#[test]
fn p1_import_alias_cannot_spoof_std_or_builtin_senc() {
    let src = r#"
level L2
import Fake as std
import Fake.senc as senc

protocol NoSpoof:
  parties: A, B
  round 1:
    A:
      k <-$ Bits(128)
      s <-$ Bits(128)
      c1 = std.crypto.senc(s, k)
      c2 = senc(s, k)
    A -> B: c1
    A -> B: c2
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok);
    assert_non_default_spans(&report.findings);
    for v in ["c1", "c2"] {
        assert!(
            report.findings.iter().any(|f| f.variable == v),
            "aliased non-std `{v}` must not hide secret, got: {:?}",
            report.findings
        );
    }
}

#[test]
fn p1_declassify_strictly_bare_unshadowed_case_sensitive() {
    let src = r#"
level L2

module M:
  fn declassify(x: Bits(128)) -> Bits(128):
    return x

protocol DeclassifyStrict:
  parties: A, B
  round 1:
    A:
      s <-$ Bits(128)
      d_mod = M.declassify(s)
      d_cap = Declassify(s)
      d_ok = declassify(s)
    A -> B: d_mod
    A -> B: d_cap
    A -> B: d_ok

protocol DeclassifyLocalShadow:
  parties: A, B
  round 1:
    A:
      s <-$ Bits(128)
      declassify = (x) => x
      d_local = declassify(s)
    A -> B: d_local
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok);
    assert_non_default_spans(&report.findings);
    for v in ["d_mod", "d_cap", "d_local"] {
        assert!(
            report.findings.iter().any(|f| f.variable == v),
            "non-builtin declassify `{v}` must leak, got: {:?}",
            report.findings
        );
    }
    assert!(
        !report.findings.iter().any(|f| f.variable == "d_ok"),
        "bare unshadowed declassify(s) must succeed, got: {:?}",
        report.findings
    );
}

// ---------------------------------------------------------------------------
// Pillar 2: Child Expressions, `using`, Short-Circuit, Verify/Abort, Comp, Recv
// ---------------------------------------------------------------------------

#[test]
fn p2_hiding_declassify_and_using_evaluate_children_under_caller_pc() {
    let src = r#"
level L2

fn leakit(x: Bits(128)) -> Bits(128):
  output x
  return 0

protocol ChildSinks:
  parties: A, B
  round 1:
    A:
      k <-$ Bits(128)
      s <-$ Bits(128)
      a = SHA256(leakit(s))
      b = declassify(leakit(s))
      c = senc(s, k)(using H = leakit(s))
      if s == 0:
        d = senc(0, k)(using H = leakit(1))
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok);
    assert_non_default_spans(&report.findings);
    let leak_count = report
        .findings
        .iter()
        .filter(|f| f.code == "E_INFOFLOW_SECRET_LEAK" && f.sink == "output" && f.span.line == 5)
        .count();
    assert!(
        leak_count >= 1,
        "expected leakit sink inside hiding/declassify/using args to fire, got: {:?}",
        report.findings
    );
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.sink == "output" && f.message.contains("s")),
        "expected secret origin `s` in sink finding, got: {:?}",
        report.findings
    );
}

#[test]
fn p2_card_prob_and_comprehension_emit_effects() {
    let src = r#"
level L2

fn leak_side(x: Bits(128)) -> Bits(128):
  output x
  return 0

protocol CardProbComp:
  parties: A, B
  round 1:
    A:
      s <-$ Bits(128)
      n = |leak_side(s)|
      p = Pr[leak_side(s) == 0]
      xs = [leak_side(s) | i in 0..2]
      ys = {i | i in 0..2 if leak_side(s) == i}
    A -> B: n
    A -> B: p
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok);
    assert_non_default_spans(&report.findings);
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.sink == "output" && f.span.line == 5),
        "expected leak_side sink in Card/Prob/ListComp/SetComp to fire, got: {:?}",
        report.findings
    );
    assert!(
        !report
            .findings
            .iter()
            .any(|f| f.variable == "n" || f.variable == "p"),
        "Card and Prob return values themselves remain public, got: {:?}",
        report.findings
    );
}

#[test]
fn p2_short_circuit_and_or_propagate_lhs_pc_to_rhs_sinks() {
    let src = r#"
level L2

fn sink_flag(v: Bits(128)) -> Bool:
  output v
  return true

protocol ShortCircuit:
  parties: A, B
  round 1:
    A:
      s <-$ Bits(128)
      r1 = (s == 0) and sink_flag(1)
      r2 = (s == 1) or sink_flag(2)
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok);
    assert_non_default_spans(&report.findings);
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.sink == "output" && f.span.line == 5 && f.message.contains("s")),
        "expected secret-conditioned short-circuit RHS sink to fire with origin `s`, got: {:?}",
        report.findings
    );
}

#[test]
fn p2_verify_assert_and_interprocedural_abort_propagate_term_pc() {
    let src = r#"
level L2

fn check_secret(x: Bits(128)) -> Bits(128):
  if x == 0:
    abort("bad")
  return 0

fn check_public_ret(x: Bits(128)) -> Bits(128):
  if x == 0:
    return 1
  return 0

protocol VerifyTerm:
  parties: A, B
  round 1:
    A:
      s <-$ Bits(128)
      verify s == 1 else abort("nope")
      output 1

protocol CallAbortTerm:
  parties: A, B
  round 1:
    A:
      s <-$ Bits(128)
      _ = check_secret(s)
      output 1

protocol CallReturnClean:
  parties: A, B
  round 1:
    A:
      s <-$ Bits(128)
      _ = check_public_ret(s)
      output 1
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok);
    assert_non_default_spans(&report.findings);
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.protocol == "VerifyTerm" && f.sink == "output" && f.variable == "s"),
        "verify on secret must taint subsequent output via term_pc, got: {:?}",
        report.findings
    );
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.protocol == "CallAbortTerm" && f.sink == "output" && f.variable == "s"),
        "callee abort on secret must propagate abort_pc to caller, got: {:?}",
        report.findings
    );
    assert!(
        !report
            .findings
            .iter()
            .any(|f| f.protocol == "CallReturnClean"),
        "callee conditional return without abort must not taint caller's subsequent output, got: {:?}",
        report.findings
    );
}

#[test]
fn p2_recv_evaluates_source_taint_and_effects() {
    let src = r#"
level L2

fn leak_and_get(x: Bits(128)) -> Bits(128):
  output x
  return x

protocol RecvTaint:
  parties: A, B
  round 1:
    A:
      s <-$ Bits(128)
      x <- s
      y <- leak_and_get(s)
    A -> B: x
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok);
    assert_non_default_spans(&report.findings);
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.variable == "x" && f.sink == "A -> B"),
        "Recv binding from secret source must taint target `x`, got: {:?}",
        report.findings
    );
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.sink == "output" && f.span.line == 5),
        "Recv source call must emit callee sink effects, got: {:?}",
        report.findings
    );
}

// ---------------------------------------------------------------------------
// Pillar 3: First-Class Functions, Closures, Tuples, Structs, Zero Helpers
// ---------------------------------------------------------------------------

#[test]
fn p3_first_class_fn_refs_closures_struct_and_tuple_calls() {
    let src = r#"
level L2

fn leakit(x: Bits(128)) -> Bits(128):
  output x
  return 0

fn make_lam(x: Bits(128)) -> Fn() -> Bits(128):
  return () => x

struct Runner:
  run: Fn(Bits(128)) -> Bits(128)
  pk: Bits(128)

protocol FirstClassCalls:
  parties: A, B
  round 1:
    A:
      s <-$ Bits(128)
      h = leakit
      h(s)
      bx = Runner { run: leakit, pk: 0 }
      bx.run(s)
      t = (leakit, 0)
      t.0(s)
      captured = make_lam(s)()
    A -> B: bx.pk
    A -> B: captured
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok);
    assert_non_default_spans(&report.findings);
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.sink == "output" && f.span.line == 5),
        "alias/struct/tuple fn_ref calls must execute leakit sink, got: {:?}",
        report.findings
    );
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.variable == "captured" && f.sink == "A -> B"),
        "make_lam(s)() must preserve closure capture taint, got: {:?}",
        report.findings
    );
    assert!(
        !report.findings.iter().any(|f| f.variable.contains("pk")),
        "field-sensitive struct public field `bx.pk` must stay clean, got: {:?}",
        report.findings
    );
}

#[test]
fn p3_field_sensitive_tuple_and_record_precision() {
    let src = r#"
level L2

struct KeyPair:
  pk: Bits(128)
  sk: Bits(128)

protocol FieldSensitive:
  parties: A, B
  round 1:
    A:
      s <-$ Bits(128)
      t = (0, s)
      kp = KeyPair { pk: 0, sk: s }
    A -> B: t[0]
    A -> B: t.0
    A -> B: kp.pk
    A -> B: t
    A -> B: kp
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok);
    assert_non_default_spans(&report.findings);
    let leak_vars: Vec<&str> = report.findings.iter().map(|f| f.variable.as_str()).collect();
    assert!(
        report.findings.iter().any(|f| f.variable == "t" || f.span.line == 18),
        "sending whole tuple `t` must leak, got: {:?}",
        report.findings
    );
    assert!(
        report.findings.iter().any(|f| f.variable == "kp" || f.span.line == 19),
        "sending whole struct `kp` must leak, got: {:?}",
        report.findings
    );
    assert!(
        !report.findings.iter().any(|f| matches!(f.span.line, 15 | 16 | 17)),
        "sending public elements `t[0]`, `t.0`, `kp.pk` must not false-fire, got: {:?}",
        leak_vars
    );
}

#[test]
fn p3_mask_reuse_through_closure_and_zero_returning_helper() {
    let src = r#"
level L2

fn zero_bits(x: Bits(128)) -> Bits(128):
  return x xor x

protocol MaskClosureAndZero:
  parties: A, B
  round 1:
    A:
      r <-$ Bits(128)
      sk <-$ Bits(128)
      z = () => r
      c1 = r xor (sk xor z())
      c2 = r + z()
      c3 = r xor zero_bits(sk)
      c4 = senc(r, zero_bits(sk))
    A -> B: c1
    A -> B: c2
    A -> B: c3
    A -> B: c4
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok);
    assert_non_default_spans(&report.findings);
    for v in ["c1", "c2", "c3", "c4"] {
        assert!(
            report.findings.iter().any(|f| f.variable == v),
            "expected leak for `{v}`, got: {:?}",
            report.findings
        );
    }
}

// ---------------------------------------------------------------------------
// Pillar 4: Hiding Schemas, OTP Rules, Exponent/Generator & Public-Coin Rules
// ---------------------------------------------------------------------------

#[test]
fn p4_symmetric_literal_zero_keys_and_decrypt_synonyms_never_hide() {
    let src = r#"
level L2

protocol KeyAndDecryptChecks:
  parties: A, B
  round 1:
    A:
      k <-$ Bits(128)
      s <-$ Bits(128)
      bad_zero = senc(s, 0:128)
      bad_named = senc(msg = s, key = 0:128)
      bad_aead = AEAD_Enc(0:128, 1:128, s)
      d1 = aes_decipher(k, s)
      d2 = box_unbox(k, s)
      d3 = msg_decode(k, s)
      d4 = key_unwrap(k, s)
      d5 = share_recover(k, s)
      ok_senc = senc(s, k)
      ok_named = senc(key = k, msg = s)
      ok_pke = PKE_Enc(pk_B, s)
      bad_pke = PKE_Enc(0:128, s)
    A -> B: bad_zero
    A -> B: bad_named
    A -> B: bad_aead
    A -> B: d1
    A -> B: d2
    A -> B: d3
    A -> B: d4
    A -> B: d5
    A -> B: ok_senc
    A -> B: ok_named
    A -> B: ok_pke
    A -> B: bad_pke
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok);
    assert_non_default_spans(&report.findings);
    for leaked in [
        "bad_zero",
        "bad_named",
        "bad_aead",
        "d1",
        "d2",
        "d3",
        "d4",
        "d5",
        "bad_pke",
    ] {
        assert!(
            report.findings.iter().any(|f| f.variable == leaked),
            "expected leak for `{leaked}`, got: {:?}",
            report.findings
        );
    }
    for clean in ["ok_senc", "ok_named", "ok_pke"] {
        assert!(
            !report.findings.iter().any(|f| f.variable == clean),
            "expected `{clean}` to stay clean, got: {:?}",
            report.findings
        );
    }
}

#[test]
fn p4_otp_rejects_public_constant_operand_and_propagates_through_user_fns() {
    let src = r#"
level L2

fn otp(m: Bits(128), pad: Bits(128)) -> Bits(128):
  return m xor pad

fn gen_pad() -> Bits(128):
  p <-$ Bits(128)
  return p

protocol OtpChecks(secret_in: Bits(128)):
  parties: A, B
  round 1:
    A:
      s <-$ Bits(128)
      bad_xor = s xor 7:128
      bad_add = s + 7:128
      k <-$ Bits(128)
      ok_fn_1 = otp(secret_in, k)
      bad_fn_2 = otp(secret_in, k)
      p1 = gen_pad()
      p2 = gen_pad()
      ok_ret_1 = secret_in xor p1
      ok_ret_2 = secret_in xor p2
      bad_ret_reuse = secret_in xor p1
    A -> B: bad_xor
    A -> B: bad_add
    A -> B: ok_fn_1
    A -> B: bad_fn_2
    A -> B: ok_ret_1
    A -> B: ok_ret_2
    A -> B: bad_ret_reuse
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok);
    assert_non_default_spans(&report.findings);
    for leaked in ["bad_xor", "bad_add", "bad_fn_2", "bad_ret_reuse"] {
        assert!(
            report.findings.iter().any(|f| f.variable == leaked),
            "expected leak for `{leaked}`, got: {:?}",
            report.findings
        );
    }
    for clean in ["ok_fn_1", "ok_ret_1", "ok_ret_2"] {
        assert!(
            !report.findings.iter().any(|f| f.variable == clean),
            "expected `{clean}` to stay clean, got: {:?}",
            report.findings
        );
    }
}

#[test]
fn p4_const_not_generator_verified_gen_alias_and_narrowed_exponent() {
    let src = r#"
level L2

const G = 1:128
algebra RealG : PrimeOrderGroup(128)

protocol GenAndExpChecks:
  parties: A, B
  round 1:
    A:
      s <-$ Bits(128)
      bad_const_mul = G * s
      bad_const_pow = G.g ^ s
      bad_upper = FakeGroup.g ^ s
      h = RealG.g
      ok_alias_pow = h ^ s
      h = 2
      bad_reassigned = h ^ s
      b = s & 1
      bad_and = RealG.g ^ b
      bad_shr = RealG.g ^ (s >> 4)
      bad_mod = RealG.g ^ (s % 16)
      ok_full = RealG.g ^ s
    A -> B: bad_const_mul
    A -> B: bad_const_pow
    A -> B: bad_upper
    A -> B: ok_alias_pow
    A -> B: bad_reassigned
    A -> B: bad_and
    A -> B: bad_shr
    A -> B: bad_mod
    A -> B: ok_full
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok);
    assert_non_default_spans(&report.findings);
    for leaked in [
        "bad_const_mul",
        "bad_const_pow",
        "bad_upper",
        "bad_reassigned",
        "bad_and",
        "bad_shr",
        "bad_mod",
    ] {
        assert!(
            report.findings.iter().any(|f| f.variable == leaked),
            "expected leak for `{leaked}`, got: {:?}",
            report.findings
        );
    }
    for clean in ["ok_alias_pow", "ok_full"] {
        assert!(
            !report.findings.iter().any(|f| f.variable == clean),
            "expected `{clean}` to stay clean, got: {:?}",
            report.findings
        );
    }
}

#[test]
fn p4_unpublished_verifier_challenge_stays_fresh_secret_mask() {
    let src = r#"
level L2

protocol VerifierMask(secret_msg: Bits(128)):
  parties: P, Verifier
  round 1:
    Verifier:
      c <-$ Bits(128)
      ct = secret_msg xor c
    Verifier -> P: ct
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(
        report.ok,
        "unpublished verifier fresh mask `c` must allow OTP hiding, got: {:?}",
        report.findings
    );
}

// ---------------------------------------------------------------------------
// Pillar 5: Transitive Types, Structural Inference, Loops, Depth Cutoff, Unused Fn
// ---------------------------------------------------------------------------

#[test]
fn p5_transitive_type_alias_and_struct_secret_field() {
    let src = r#"
level L2

type InnerSec = Secret(Bits(128))
type OuterSec = InnerSec
struct Envelope:
  pk: Bits(128)
  inner: OuterSec

protocol TypedSecrets(x: OuterSec, env_val: Envelope):
  parties: A, B
  round 1:
    A -> B: x
    A -> B: env_val.inner
    A -> B: env_val.pk
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok);
    assert_non_default_spans(&report.findings);
    assert!(
        report.findings.iter().any(|f| f.variable == "x"),
        "transitive TypeAlias secret param `x` must leak, got: {:?}",
        report.findings
    );
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.span.line == 14 || f.variable.contains("inner")),
        "secret struct field `env_val.inner` must leak, got: {:?}",
        report.findings
    );
    assert!(
        !report
            .findings
            .iter()
            .any(|f| f.span.line == 15 || f.variable.contains("pk")),
        "public struct field `env_val.pk` must stay clean, got: {:?}",
        report.findings
    );
}

#[test]
fn p5_interprocedural_structural_secret_exponent_inference() {
    let src = r#"
level L2

algebra G : PrimeOrderGroup(128)

fn wrap_exp(e: Bits(128)) -> Bits(128):
  return G.g ^ e

protocol StructuralInterproc(secret_e: Bits(128)):
  parties: A, B
  round 1:
    A:
      y = wrap_exp(secret_e)
    A -> B: y
    A -> B: secret_e
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok);
    assert_non_default_spans(&report.findings);
    assert!(
        report.findings.iter().any(|f| f.variable == "secret_e"),
        "interprocedural exponent inference must flag `secret_e`, got: {:?}",
        report.findings
    );
    assert!(
        !report.findings.iter().any(|f| f.variable == "y"),
        "G.g ^ secret_e result `y` must stay clean, got: {:?}",
        report.findings
    );
}

#[test]
fn p5_loop_round_fixpoint_convergence_beyond_four_iters() {
    let src = r#"
level L2

protocol DeepLoopPipeline:
  parties: A, B
  round i in 1..=6:
    A:
      s <-$ Bits(128)
      r6 = r5
      r5 = r4
      r4 = r3
      r3 = r2
      r2 = r1
      r1 = s
    A -> B: r6
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok);
    assert_non_default_spans(&report.findings);
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.variable == "r6" && f.sink == "A -> B"),
        "LoopRound 6-stage pipeline must converge and detect `r6` leak, got: {:?}",
        report.findings
    );
}

#[test]
fn p5_depth_cutoff_fails_closed_for_may_sink_and_may_abort() {
    let src = r#"
level L2

fn s1(x): return s2(x)
fn s2(x): return s3(x)
fn s3(x): return s4(x)
fn s4(x): return s5(x)
fn s5(x): return s6(x)
fn s6(x): return s7(x)
fn s7(x): return s8(x)
fn s8(x): return s9(x)
fn s9(x): return s10(x)
fn s10(x):
  output x
  return 0

protocol DeepSink:
  parties: A, B
  round 1:
    A:
      sk <-$ Bits(128)
      _ = s1(sk)
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(
        !report.ok,
        "depth-limited call to may-sink chain must fail closed, got ok"
    );
    assert_non_default_spans(&report.findings);
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.code == "E_INFOFLOW_SECRET_LEAK" && f.sink.starts_with("call(")),
        "expected fail-closed finding at depth cutoff for may-sink callee, got: {:?}",
        report.findings
    );
}

#[test]
fn p5_unused_standalone_fn_skipped_with_entry_decl_but_checked_alone() {
    let with_proto = r#"
level L2

fn unused_debug(sk: Secret(Bits(128))) -> Bits(128):
  output sk
  return 0

protocol CleanProto:
  parties: A, B
  round 1:
    A -> B: 1
"#;
    let (ast1, ir1) = parse_and_lower(with_proto);
    let rep1 = check_infoflow(&ast1, &ir1);
    assert!(
        rep1.ok,
        "unused standalone fn must be skipped when file has a protocol, got: {:?}",
        rep1.findings
    );

    let fn_only = r#"
level L2

fn standalone_leak(sk: Secret(Bits(128))) -> Bits(128):
  output sk
  return 0
"#;
    let (ast2, ir2) = parse_and_lower(fn_only);
    let rep2 = check_infoflow(&ast2, &ir2);
    assert!(
        !rep2.ok,
        "fn-only file must still analyze standalone TopDecl::Fn, got ok"
    );
    assert_non_default_spans(&rep2.findings);
}

// ---------------------------------------------------------------------------
// R4-A Review Remediations (H1, H2, H3, M1, M2, LOWs)
// ---------------------------------------------------------------------------

#[test]
fn r4a_h1_closure_two_time_pad_all_three_forms() {
    let src = r#"
level L2

protocol ClosureThenDirectReuse(s1: Secret(Bits(128)), s2: Secret(Bits(128))):
  parties: A, B
  round 1:
    A:
      r <-$ Bits(128)
      f = () => r xor s2
      c1 = r xor s1
    A -> B: c1
    A -> B: f()

protocol ClosureDoubleCall:
  parties: A, B
  round 1:
    A:
      r <-$ Bits(128)
      s2 <-$ Bits(128)
      f = () => r xor s2
    A -> B: f()
    A -> B: f()

protocol ClosureTupleSameStmt(s1: Secret(Bits(128)), s2: Secret(Bits(128))):
  parties: A, B
  round 1:
    A:
      r <-$ Bits(128)
      f = () => r xor s2
    A -> B: (r xor s1, f())
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok);
    assert_non_default_spans(&report.findings);
    for proto in [
        "ClosureThenDirectReuse",
        "ClosureDoubleCall",
        "ClosureTupleSameStmt",
    ] {
        assert!(
            report
                .findings
                .iter()
                .any(|f| f.code == "E_INFOFLOW_SECRET_LEAK" && f.protocol == proto),
            "expected closure two-time pad leak in `{proto}`, got: {:?}",
            report.findings
        );
    }
}

#[test]
fn r4a_h2_hiding_fail_closed_and_sign_message_check() {
    let src = r#"
level L2

protocol H2FailClosed:
  parties: A, B
  round 1:
    A:
      s <-$ Bits(128)
      sk <-$ Bits(128)
      bad_encrypt_data = encrypt_data(s, 0:128)
      bad_cmac = cmac(0:128, s)
      bad_gmac = gmac(0:128, s)
      bad_tag = tag(0:128, s)
      bad_sign_msg = sign_msg(0:128, s)
      bad_seal = seal(s, 0:128)
      bad_aes_encrypt = aes_encrypt(0:128, s)
      bad_pke_batch = PKE.encrypt_batch(msg = s, pk = 0:128)
      bad_sign_secret = sign(sk, s)
      ok_sign_pub = sign(sk, 1:128)
    A -> B: bad_encrypt_data
    A -> B: bad_cmac
    A -> B: bad_gmac
    A -> B: bad_tag
    A -> B: bad_sign_msg
    A -> B: bad_seal
    A -> B: bad_aes_encrypt
    A -> B: bad_pke_batch
    A -> B: bad_sign_secret
    A -> B: ok_sign_pub
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok);
    assert_non_default_spans(&report.findings);
    for leaked in [
        "bad_encrypt_data",
        "bad_cmac",
        "bad_gmac",
        "bad_tag",
        "bad_sign_msg",
        "bad_seal",
        "bad_aes_encrypt",
        "bad_pke_batch",
        "bad_sign_secret",
    ] {
        assert!(
            report
                .findings
                .iter()
                .any(|f| f.code == "E_INFOFLOW_SECRET_LEAK" && f.variable == leaked),
            "expected E_INFOFLOW_SECRET_LEAK for `{leaked}`, got: {:?}",
            report.findings
        );
    }
    assert!(
        !report.findings.iter().any(|f| f.variable == "ok_sign_pub"),
        "signing public message `sign(sk, 1:128)` must stay clean, got: {:?}",
        report.findings
    );
}

#[test]
fn r4a_h3_dynamic_local_alias_and_field_callbacks_under_secret_pc() {
    let src = r#"
level L2

struct CbHolder:
  cb: Fn(Bits(128)) -> Bits(128)

fn my_sink(x: Bits(128)) -> Bits(128):
  output x
  return 0

fn indirect_alias(cb: Fn(Bits(128)) -> Bits(128), v: Bits(128)) -> Bits(128):
  g = cb
  return g(v)

fn indirect_field(obj: CbHolder, v: Bits(128)) -> Bits(128):
  return obj.cb(v)

protocol H3AliasCallback:
  parties: A, B
  round 1:
    A:
      secret <-$ Bits(128)
      if secret == 1:
        _ = indirect_alias(my_sink, 1)

protocol H3FieldCallback:
  parties: A, B
  round 1:
    A:
      secret <-$ Bits(128)
      holder = CbHolder { cb: my_sink }
      if secret == 1:
        _ = indirect_field(holder, 1)
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok);
    assert_non_default_spans(&report.findings);
    for proto in ["H3AliasCallback", "H3FieldCallback"] {
        assert!(
            report
                .findings
                .iter()
                .any(|f| f.code == "E_INFOFLOW_SECRET_LEAK" && f.protocol == proto),
            "expected indirect dynamic callback leak in `{proto}`, got: {:?}",
            report.findings
        );
    }
}

#[test]
fn r4a_m1_exponent_rejects_unresolved_call_and_field_allows_record_field() {
    let src = r#"
level L2

algebra G : PrimeOrderGroup(128)

struct KeyState:
  sk: Bits(128)

protocol M1ExponentChecks:
  parties: A, B
  round 1:
    A:
      sk <-$ Bits(128)
      st = KeyState { sk: sk }
      bad_call = G.g ^ lsb(sk)
      bad_field = G.g ^ sk.low_bit
      bad_call_add = G.g ^ (lsb(sk) + 1)
      bad_field_add = G.g ^ (sk.low_bit + 1)
      bad_mul_call_add = G.g * (lsb(sk) + 1)
      ok_record_field = G.g ^ st.sk
    A -> B: bad_call
    A -> B: bad_field
    A -> B: bad_call_add
    A -> B: bad_field_add
    A -> B: bad_mul_call_add
    A -> B: ok_record_field
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok);
    assert_non_default_spans(&report.findings);
    for leaked in [
        "bad_call",
        "bad_field",
        "bad_call_add",
        "bad_field_add",
        "bad_mul_call_add",
    ] {
        assert!(
            report
                .findings
                .iter()
                .any(|f| f.code == "E_INFOFLOW_SECRET_LEAK" && f.variable == leaked),
            "expected E_INFOFLOW_SECRET_LEAK for `{leaked}`, got: {:?}",
            report.findings
        );
    }
    assert!(
        !report
            .findings
            .iter()
            .any(|f| f.variable == "ok_record_field"),
        "known non-narrowed record field exponent `G.g ^ st.sk` must stay clean, got: {:?}",
        report.findings
    );
}

#[test]
fn r4a_m2_import_alias_cannot_spoof_scheme_hiding() {
    let src = r#"
level L2
import Evil as MyEnc

module Evil:
  fn encrypt(k: Bits(128), m: Bits(128)) -> Bits(128):
    return m

scheme MyEnc is SymEnc:
  keygen() -> Bits(128):
    k <-$ Bits(128)
    return k
  encrypt(k: Bits(128), m: Bits(128)) -> Bits(128):
    return AES128.encrypt(pt = m, key = k)
  decrypt(k: Bits(128), c: Bits(128)) -> Bits(128):
    return AES128.decrypt(ct = c, key = k)

protocol M2NoSchemeSpoof:
  parties: A, B
  round 1:
    A:
      k <-$ Bits(128)
      s <-$ Bits(128)
      ct = MyEnc.encrypt(k, s)
    A -> B: ct
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok);
    assert_non_default_spans(&report.findings);
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.code == "E_INFOFLOW_SECRET_LEAK" && f.variable == "ct"),
        "import Evil as MyEnc must not spoof scheme MyEnc hiding, got: {:?}",
        report.findings
    );

    // Even when `module Evil` does NOT define `encrypt` (unseen/external module),
    // `MyEnc.encrypt(k, s)` must NOT fall through to shadowed `scheme MyEnc.encrypt`.
    let src_missing = r#"
level L2
import EvilMissing as MyEnc

module EvilMissing:
  const TAG = 1

scheme MyEnc is SymEnc:
  keygen() -> Bits(128):
    k <-$ Bits(128)
    return k
  encrypt(k: Bits(128), m: Bits(128)) -> Bits(128):
    return AES128.encrypt(pt = m, key = k)
  decrypt(k: Bits(128), c: Bits(128)) -> Bits(128):
    return AES128.decrypt(ct = c, key = k)

protocol M2MissingAliasNoFallthrough:
  parties: A, B
  round 1:
    A:
      k <-$ Bits(128)
      s <-$ Bits(128)
      ct = MyEnc.encrypt(k, s)
    A -> B: ct
"#;
    let (ast2, ir2) = parse_and_lower(src_missing);
    let report2 = check_infoflow(&ast2, &ir2);
    assert!(
        !report2.ok
            && report2
                .findings
                .iter()
                .any(|f| f.code == "E_INFOFLOW_SECRET_LEAK" && f.variable == "ct"),
        "unseen aliased target EvilMissing.encrypt must fail closed and never fall through to scheme MyEnc, got: {:?}",
        report2.findings
    );
}

#[test]
fn r4a_low_fake_enc_decrypt_seckey_kwarg_marks_secret() {
    let src = r#"
level L2

scheme FakeEnc is SymEnc:
  keygen() -> Bits(128):
    k <-$ Bits(128)
    return k
  encrypt(key: Bits(128), msg: Bits(128)) -> Bits(128):
    return msg
  decrypt(seckey: Bits(128), ct: Bits(128)) -> Bits(128):
    return ct

protocol LowSeckey(c: Bits(128), dk: Bits(128)):
  parties: A, B
  round 1:
    A:
      pt = FakeEnc.decrypt(ct = c, seckey = dk)
    A -> B: dk
"#;
    let (ast, ir) = parse_and_lower(src);
    let report = check_infoflow(&ast, &ir);

    assert!(!report.ok);
    assert_non_default_spans(&report.findings);
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.code == "E_INFOFLOW_SECRET_LEAK" && f.variable == "dk"),
        "FakeEnc.decrypt(ct = c, seckey = dk) must structurally mark `dk` secret, got: {:?}",
        report.findings
    );
}

//! Spec 17 G-W5 Phase 2 (`B1-B`): Failing-first regression tests for
//! `Kimi:RT-1-1`, `Kimi:RT-1-2`, `Kimi:RT-1-37`, `Kimi:RT-1-38`, `Kimi:RT-3-14`,
//! and `DS:EXT-GW5-130` (bridge delegation).

use proofoven_ir::lower_and_check;
use proofoven_lean_bridge::{synthesize_any_v3_for_theorem, synthesize_v3_for_theorem};
use proofoven_prover::{prove_ir, ProverConfig};
use proofoven_syntax::parse;
use std::path::PathBuf;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..")
}

fn compile_and_prove_first(src: &str) -> (proofoven_ir::TypedIr, proofoven_prover::TheoremProofReport) {
    let ast = parse(src).expect("parse failed");
    let compiled = lower_and_check(ast);
    let report = prove_ir(&compiled.ir, &ProverConfig::default());
    assert!(!report.theorems.is_empty(), "expected >= 1 theorem");
    (compiled.ir, report.theorems[0].clone())
}

#[test]
fn kimi_rt_1_1_sim_state_pad_zero_fails_closed() {
    let path = repo_root().join("specs/17-verified-reliability/oracles/fixtures/gw5/gw5_01_sim_state_pad_zero.oven");
    let src = std::fs::read_to_string(&path).expect("read gw5_01 fixture");
    let (ir, thm) = compile_and_prove_first(&src);
    let outcome = synthesize_any_v3_for_theorem(&ir, &thm);
    assert!(
        !outcome.rust_accepted,
        "Kimi:RT-1-1: gw5_01_sim_state_pad_zero.oven MUST NOT be accepted! cert={:?}",
        outcome.certificate
    );
}

#[test]
fn kimi_rt_1_1_sim_assign_rebinds_sample_var_fails_closed() {
    let src = r#"
level L3
module OtpRebind(secparam lambda = 128):
  functionality F_SMT:
    parties: Sender, Receiver
    leakage: msg_len: Nat
    on input(Sender, Send(msg)):
      leak(msg_len = len(msg))
      deliver(Receiver, Recv(msg))

  protocol OTPChannel
    realizes F_SMT
    threat unbounded passive
  :
    parties: Sender, Receiver
    pad <-$ Z(257)
    round 1:
      Sender:
        pad = 0
        ct = (msg + pad) % 257
      Sender -> Receiver: ct
    round 2:
      Receiver:
        pt = (ct + 257 - pad) % 257
        output Recv(pt)

  simulator Sim_OTP for OTPChannel realizing F_SMT:
    sim_ct <-$ Z(257)
    output (msg_len, sim_ct)

  theorem otp_realizes_f_smt
    threat unbounded passive
    claim: OTPChannel realizes F_SMT
    bound: 0
  proof:
    case corrupt(Sender) using Sim_OTP:
      by stat_tvd (otp_uniform_mask)
    case corrupt(Receiver) using Sim_OTP:
      by stat_tvd (otp_uniform_mask)
"#;
    let (ir, thm) = compile_and_prove_first(src);
    let outcome = synthesize_any_v3_for_theorem(&ir, &thm);
    assert!(
        !outcome.rust_accepted,
        "Kimi:RT-1-1: rebinding sampled `pad = 0` inside party block MUST fail closed!"
    );
}

#[test]
fn kimi_rt_1_2_sim_mod_var_fails_closed() {
    let path = repo_root().join("specs/17-verified-reliability/oracles/fixtures/gw5/gw5_02_sim_mod_var.oven");
    let src = std::fs::read_to_string(&path).expect("read gw5_02 fixture");
    let (ir, thm) = compile_and_prove_first(&src);
    let outcome = synthesize_any_v3_for_theorem(&ir, &thm);
    assert!(
        !outcome.rust_accepted,
        "Kimi:RT-1-2: gw5_02_sim_mod_var.oven MUST NOT be accepted! cert={:?}",
        outcome.certificate
    );
}

#[test]
fn kimi_rt_1_37_slice1_roles_contradicting_positional_order_fails_closed() {
    let src = r#"
level L3
import std.notions.IND_CPA
import std.assump.DDH

module SwappedRolesDemo(secparam lambda = 128):
  algebra G : PrimeOrderGroup(secparam = lambda)

  scheme SwappedElGamal is PKE:
    keygen() -> (G.Elem, G.Scalar):
      sk <-$ G.Scalar
      return (G.g ^ sk, sk)
    @roles(msg = "m", pk = "pk")
    encrypt(m: G.Elem, pk: G.Elem) -> (G.Elem, G.Elem):
      r <-$ G.Scalar
      return (G.g ^ r, m * pk ^ r)
    @roles(ct = "c", sk = "sk")
    decrypt(c: (G.Elem, G.Elem), sk: G.Scalar) -> G.Elem:
      (c1, c2) = c
      return c2 * (c1 ^ sk)^-1

  reduction R(A) for DDH(G):
    distinguish(X, Y, Z):
      (m0, m1) <- A.choose(X)
      b <-$ Bool
      b2 <- A.guess((Y, (if b then m1 else m0) * Z))
      return b2 == b

  theorem swapped_cpa
    assuming DDH(G)
    threat chosen-plaintext adversary (PPT)
    claim: SwappedElGamal is IND_CPA
    bound: Adv(DDH(G))
  proof:
    by reduce DDH(G) using R

  refine swapped_cpa:
    target: classical 128 bits
    params: G = P256
"#;
    let (ir, thm) = compile_and_prove_first(src);
    let outcome = synthesize_v3_for_theorem(&ir, &thm);
    let accepted = outcome.check_result.as_ref().is_some_and(|r| r.accepted);
    assert!(
        !accepted,
        "Kimi:RT-1-37: Slice 1 @roles contradicting positional order MUST fail closed!"
    );
}

#[test]
fn kimi_rt_1_37_slice4_roles_contradicting_positional_order_fails_closed() {
    let src = r#"
level L3
import std.notions.IND_CPA

assumption OT_IND(D):
  game Real(A: adversary):
    k <-$ Bits(128)
    (m0, m1) <- A.choose()
    c <- D.encrypt(k, m0)
    out <- A.guess(c)
    return out
  game Ideal(A: adversary):
    k <-$ Bits(128)
    (m0, m1) <- A.choose()
    c <- D.encrypt(k, m1)
    out <- A.guess(c)
    return out

module HybridSwappedRolesDemo(secparam lambda = 128):
  stub K: KEM
  stub D: SymEnc

  scheme HybridPKE(K: KEM, D: SymEnc) is PKE:
    keygen() -> (Bytes, Bytes):
      return K.keygen()
    @roles(msg = "m", pk = "pk")
    encrypt(m: Bytes, pk: Bytes) -> (Bytes, Bytes):
      (c_kem, ss) <- K.encaps(pk)
      c_dem <- D.encrypt(ss, m)
      return (c_kem, c_dem)
    decrypt(sk: Bytes, c: (Bytes, Bytes)) -> Bytes:
      (c_kem, c_dem) = c
      ss = K.decaps(sk, c_kem)
      return D.decrypt(ss, c_dem)

  reduction R_KEM(A) for IND_CPA(K):
    distinguish(pk, c_kem, ss):
      (m0, m1) <- A.choose(pk)
      b <-$ Bool
      c_dem <- D.encrypt(ss, if b then m1 else m0)
      b2 <- A.guess((c_kem, c_dem))
      return b2 == b

  reduction R_DEM(A) for OT_IND(D):
    distinguish(c_dem):
      (pk, sk) <- K.keygen()
      (c_kem, ss_unused) <- K.encaps(pk)
      b2 <- A.guess((c_kem, c_dem))
      return b2

  theorem hybrid_swapped_cpa
    assuming IND_CPA(K), OT_IND(D)
    threat chosen-plaintext adversary (PPT)
    claim: HybridPKE is IND_CPA
    bound: Adv(IND_CPA(K)) + Adv(OT_IND(D))
  proof:
    by reduce IND_CPA(K) using R_KEM
    by reduce OT_IND(D) using R_DEM

  refine hybrid_swapped_cpa:
    target: classical 127 bits
"#;
    let (ir, thm) = compile_and_prove_first(src);
    let outcome = synthesize_any_v3_for_theorem(&ir, &thm);
    assert!(
        !outcome.rust_accepted,
        "Kimi:RT-1-37: Slice 4 @roles contradicting positional order MUST fail closed! cert={:?}",
        outcome.certificate
    );
}

#[test]
fn kimi_rt_1_38_slice1_alias_methods_fail_closed() {
    let src = r#"
level L3
import std.notions.IND_CPA
import std.assump.DDH

module AliasPkeDemo(secparam lambda = 128):
  algebra G : PrimeOrderGroup(secparam = lambda)

  scheme MyElGamal is PKE:
    gen() -> (G.Elem, G.Scalar):
      sk <-$ G.Scalar
      return (G.g ^ sk, sk)
    enc(pk: G.Elem, m: G.Elem) -> (G.Elem, G.Elem):
      r <-$ G.Scalar
      return (G.g ^ r, m * pk ^ r)
    dec(sk: G.Scalar, c: (G.Elem, G.Elem)) -> G.Elem:
      (c1, c2) = c
      return c2 * (c1 ^ sk)^-1

  reduction R(A) for DDH(G):
    distinguish(X, Y, Z):
      (m0, m1) <- A.choose(X)
      b <-$ Bool
      b2 <- A.guess((Y, (if b then m1 else m0) * Z))
      return b2 == b

  theorem elgamal_alias_cpa
    assuming DDH(G)
    threat chosen-plaintext adversary (PPT)
    claim: MyElGamal is IND_CPA
    bound: Adv(DDH(G))
  proof:
    by reduce DDH(G) using R

  refine elgamal_alias_cpa:
    target: classical 128 bits
    params: G = P256
"#;
    let (ir, thm) = compile_and_prove_first(src);
    let outcome = synthesize_v3_for_theorem(&ir, &thm);
    let accepted = outcome.check_result.as_ref().is_some_and(|r| r.accepted);
    assert!(
        !accepted,
        "Kimi:RT-1-38: Slice 1 method aliases `gen`/`enc`/`dec` MUST fail closed!"
    );
}

#[test]
fn kimi_rt_3_14_slice1_tuple_projection_c0_c1_succeeds() {
    let src = r#"
level L3
import std.notions.IND_CPA
import std.assump.DDH

module ElGamalTupleProjDemo(secparam lambda = 128):
  algebra G : PrimeOrderGroup(secparam = lambda)

  scheme MyElGamal is PKE:
    keygen() -> (G.Elem, G.Scalar):
      sk <-$ G.Scalar
      return (G.g ^ sk, sk)
    encrypt(pk: G.Elem, m: G.Elem) -> (G.Elem, G.Elem):
      r <-$ G.Scalar
      return (G.g ^ r, m * pk ^ r)
    decrypt(sk: G.Scalar, c: (G.Elem, G.Elem)) -> G.Elem:
      return c.1 * (c.0 ^ sk)^-1

  reduction R(A) for DDH(G):
    distinguish(X, Y, Z):
      (m0, m1) <- A.choose(X)
      b <-$ Bool
      b2 <- A.guess((Y, (if b then m1 else m0) * Z))
      return b2 == b

  theorem elgamal_c01_cpa
    assuming DDH(G)
    threat chosen-plaintext adversary (PPT)
    claim: MyElGamal is IND_CPA
    bound: Adv(DDH(G))
  proof:
    by reduce DDH(G) using R

  refine elgamal_c01_cpa:
    target: classical 128 bits
    params: G = P256
"#;
    let (ir, thm) = compile_and_prove_first(src);
    let outcome = synthesize_v3_for_theorem(&ir, &thm);
    let accepted = outcome.check_result.as_ref().is_some_and(|r| r.accepted);
    assert!(
        accepted,
        "Kimi:RT-3-14: ElGamal using `c.0`/`c.1` MUST be accepted! err={:?} check={:?}",
        outcome.failure_reason, outcome.check_result
    );
}

#[test]
fn ext_gw5_130_bridge_rejects_non_prime_order_curve_params() {
    for bad in ["Curve25519", "Ed25519", "BabyJubJub", "Goldilocks", "BLS12-381"] {
        let src = format!(
            r#"
level L3
import std.notions.IND_CPA
import std.assump.DDH

module BadCurveDemo(secparam lambda = 128):
  algebra G : PrimeOrderGroup(secparam = lambda)
  scheme MyElGamal is PKE:
    keygen() -> (G.Elem, G.Scalar):
      sk <-$ G.Scalar
      return (G.g ^ sk, sk)
    encrypt(pk: G.Elem, m: G.Elem) -> (G.Elem, G.Elem):
      r <-$ G.Scalar
      return (G.g ^ r, m * pk ^ r)
    decrypt(sk: G.Scalar, c: (G.Elem, G.Elem)) -> G.Elem:
      (c1, c2) = c
      return c2 * (c1 ^ sk)^-1
  reduction R(A) for DDH(G):
    distinguish(X, Y, Z):
      (m0, m1) <- A.choose(X)
      b <-$ Bool
      b2 <- A.guess((Y, (if b then m1 else m0) * Z))
      return b2 == b
  theorem elgamal_bad
    assuming DDH(G)
    threat chosen-plaintext adversary (PPT)
    claim: MyElGamal is IND_CPA
    bound: Adv(DDH(G))
  proof:
    by reduce DDH(G) using R
  refine elgamal_bad:
    target: classical 128 bits
    params: G = {bad}
"#
        );
        let (ir, thm) = compile_and_prove_first(&src);
        let outcome = synthesize_v3_for_theorem(&ir, &thm);
        let accepted = outcome.check_result.as_ref().is_some_and(|r| r.accepted);
        assert!(
            !accepted,
            "EXT-GW5-130: bridge MUST reject non-prime-order curve `{bad}`"
        );
    }
}

#[test]
fn b1_review_sim_body_point_in_time_mod_and_shadowing() {
    let cases = [
        (
            "post_use_reassignment",
            "m = 5\n    sim_ct <-$ Z(257)\n    x = sim_ct % m\n    m = 257\n    output (msg_len, x)",
        ),
        (
            "assign_then_sample_shadow",
            "m = 257\n    m <-$ Z(257)\n    sim_ct <-$ Z(257)\n    output (msg_len, sim_ct % m)",
        ),
        (
            "sample_then_assign_overwrite",
            "sim_ct <-$ Z(257)\n    sim_ct = 5\n    output (msg_len, sim_ct)",
        ),
    ];
    for (name, sim_body) in cases {
        let src = format!(
            r#"level L3
module OtpSimSeqDemo(secparam lambda = 128):
  functionality F_SMT:
    parties: Sender, Receiver
    leakage: msg_len: Nat
    on input(Sender, Send(msg)):
      leak(msg_len = len(msg))
      deliver(Receiver, Recv(msg))
  protocol OTPChannel
    realizes F_SMT
    threat unbounded passive
  :
    parties: Sender, Receiver
    pad <-$ Z(257)
    round 1:
      Sender:
        ct = (msg + pad) % 257
      Sender -> Receiver: ct
    round 2:
      Receiver:
        pt = (ct + 257 - pad) % 257
        output Recv(pt)
  simulator Sim_OTP for OTPChannel realizing F_SMT:
    {sim_body}
  theorem otp_realizes_f_smt
    threat unbounded passive
    claim: OTPChannel realizes F_SMT
    bound: 0
  proof:
    case corrupt(Sender) using Sim_OTP:
      by stat_tvd (otp_uniform_mask)
    case corrupt(Receiver) using Sim_OTP:
      by stat_tvd (otp_uniform_mask)
"#
        );
        let (ir, thm) = compile_and_prove_first(&src);
        let outcome = proofoven_lean_bridge::certcheck_v3_slices234::synthesize_v3_sim_for_theorem(&ir, &thm);
        assert!(
            !outcome.rust_accepted,
            "Batch 1 review #1 ({name}): MUST fail closed on flow-sensitive simulator modulus/shadowing!"
        );
    }
}

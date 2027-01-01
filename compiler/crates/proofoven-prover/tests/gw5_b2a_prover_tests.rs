use std::path::PathBuf;

use proofoven_ir::{lower_and_check, OvenVerdict};
use proofoven_prover::{prove_ir, HopStatus, ProverConfig};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn load_fixture(rel: &str) -> String {
    let path = repo_root().join(rel);
    std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()))
}

fn prove_default(src: &str) -> proofoven_prover::ProverReport {
    let ast = proofoven_syntax::parse(src)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}\nsource:\n{src}"));
    let compiled = lower_and_check(ast);
    prove_ir(&compiled.ir, &ProverConfig::default())
}

fn prove_strict(src: &str) -> proofoven_prover::ProverReport {
    let ast = proofoven_syntax::parse(src)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}\nsource:\n{src}"));
    let compiled = lower_and_check(ast);
    prove_ir(
        &compiled.ir,
        &ProverConfig {
            strict_l3: true,
            cli_strict: true,
            ..ProverConfig::default()
        },
    )
}

fn has_diag(rep: &proofoven_prover::ProverReport, code: &str) -> bool {
    rep.diagnostics.iter().any(|d| d.code == code)
        || rep
            .theorems
            .iter()
            .any(|t| t.diagnostics.iter().any(|d| d.code == code))
}

#[test]
fn opus_rt_1_9_and_ds_157_l2_inconclusive_hop_is_underbaked() {
    let src = load_fixture("specs/17-verified-reliability/oracles/fixtures/gw5/gw5_03_l2_inconclusive_hop.oven");
    let rep = prove_default(&src);
    assert_eq!(
        rep.verdict,
        OvenVerdict::Underbaked,
        "L2 deferred inconclusive hop must be Underbaked, got {:?} diags={:?}",
        rep.verdict,
        rep.diagnostics
    );
    assert!(
        has_diag(&rep, "E_PROVER_UNCHECKED_TACTIC"),
        "expected E_PROVER_UNCHECKED_TACTIC, got {:?}",
        rep.diagnostics
    );
}

#[test]
fn kimi_rt_1_25_constant_return_true_reduction_rejected() {
    for level in ["L1", "L2", "L3"] {
        let src = format!(
            r#"
level {level}
import std.notions.IND_CPA
import std.assump.DDH
module M(secparam lambda = 128):
  algebra G : PrimeOrderGroup(lambda)
  scheme BrokenPKE is PKE:
    keygen() -> (G.Elem, G.Scalar):
      sk <-$ G.Scalar
      return (G.g ^ sk, sk)
    encrypt(pk: G.Elem, m: G.Elem) -> (G.Elem, G.Elem):
      r <-$ G.Scalar
      return (G.g ^ r, m)
    decrypt(sk: G.Scalar, c: (G.Elem, G.Elem)) -> G.Elem:
      (c1, c2) = c
      return c2
  reduction R(A) for DDH(G):
    distinguish(X, Y, Z):
      return true
  theorem t
    assuming DDH(G)
    claim: BrokenPKE is IND_CPA
    bound: Adv(DDH(G))
  proof:
    by reduce DDH(G) using R
"#
        );
        let rep = if level == "L3" {
            prove_strict(&src)
        } else {
            prove_default(&src)
        };
        assert_eq!(
            rep.verdict,
            OvenVerdict::Underbaked,
            "{level}: constant `return true` reduction must be Underbaked, got {:?} diags={:?}",
            rep.verdict,
            rep.diagnostics
        );
        assert!(
            has_diag(&rep, "E_PROVER_OPAQUE_REDUCTION"),
            "{level}: expected E_PROVER_OPAQUE_REDUCTION, got {:?}",
            rep.diagnostics
        );
    }
}

#[test]
fn kimi_rt_1_41_decoy_reduce_bad_event_euf_cma_not_baked() {
    for level in ["L1", "L2", "L3"] {
        let src = format!(
            r#"
level {level}
import std.notions.EUF_CMA
import std.assump.DDH
module M(secparam lambda = 128):
  algebra G : PrimeOrderGroup(secparam = lambda)
  scheme XorMac is MAC:
    keygen() -> Bits(128):
      k <-$ Bits(128)
      return k
    tag(k: Bits(128), m: Bits(128)) -> Bits(128):
      return k xor m
    verify(k: Bits(128), m: Bits(128), t: Bits(128)) -> Bool:
      return t == (k xor m)
  game G0:
    a <-$ Z_q
    b <-$ Z_q
    return (g^a, g^b, g^(a * b))
  game G1:
    a <-$ Z_q
    b <-$ Z_q
    c <-$ Z_q
    return (g^a, g^b, g^c)
  reduction R(ch) for DDH(G):
    return ch
  theorem t
    assuming DDH(G)
    threat chosen-message adversary (PPT)
    claim: XorMac is EUF_CMA
    bound: Adv(DDH(G)) + q_V / 2^128
  proof:
    G0 ~> G1 by reduce DDH(G) using R | loss: Adv(DDH(G))
    by bad_event(guess) | loss: q_V / 2^128
  refine t:
    profile: q_V = 1
    target: classical 127 bits
"#
        );
        let rep = if level == "L3" {
            prove_strict(&src)
        } else {
            prove_default(&src)
        };
        assert_eq!(
            rep.verdict,
            OvenVerdict::Underbaked,
            "{level}: decoy reduce + bad_event must be Underbaked, got {:?} diags={:?}",
            rep.verdict,
            rep.diagnostics
        );
        assert!(
            has_diag(&rep, "E_PROVER_UNCHECKED_TACTIC"),
            "{level}: expected E_PROVER_UNCHECKED_TACTIC, got {:?}",
            rep.diagnostics
        );
    }
}

#[test]
fn opus_rt_4_3_unchecked_rewrite_is_underbaked_while_explicit_admit_stays_parbaked() {
    let ddh_perf = r#"
level L2
module DDHPerfect(secparam lambda = 128):
  algebra G : PrimeOrderGroup(secparam = lambda)
  game Real_DDH:
    a <-$ Z_q
    b <-$ Z_q
    return (g^a, g^b, g^(a * b))
  game Rand_DDH:
    a <-$ Z_q
    b <-$ Z_q
    c <-$ Z_q
    return (g^a, g^b, g^c)
  theorem ddh_is_perfect
    threat unbounded passive adversary
    claim: Real_DDH === Rand_DDH
    bound: 0
  proof:
    Real_DDH ~> Rand_DDH by egg | loss: 0
"#;
    let rep_ddh = prove_default(ddh_perf);
    assert_eq!(
        rep_ddh.verdict,
        OvenVerdict::Underbaked,
        "L2 unchecked/budget-exhausted egg must be Underbaked, got {:?} diags={:?}",
        rep_ddh.verdict,
        rep_ddh.diagnostics
    );
    assert!(has_diag(&rep_ddh, "E_PROVER_UNCHECKED_TACTIC"));

    // Control: explicit user `by admit` at L2 stays ParBaked.
    let explicit_admit = r#"
level L2
module ExplicitAdmit:
  game G0:
    return 0:128
  game G1:
    return 1:128
  theorem t_admit
    claim: G0 ~=_s G1
    bound: 0
  proof:
    G0 ~> G1 by admit | loss: 0
"#;
    let rep_admit = prove_default(explicit_admit);
    assert_eq!(
        rep_admit.verdict,
        OvenVerdict::ParBaked,
        "explicit L2 admit should remain ParBaked, got {:?} diags={:?}",
        rep_admit.verdict,
        rep_admit.diagnostics
    );
}

#[test]
fn ds_153_claim_arg_strip_rejected() {
    let src = load_fixture("specs/17-verified-reliability/oracles/fixtures/gw5/gw5_04_claim_arg_strip.oven");
    let rep = prove_default(&src);
    assert_eq!(
        rep.verdict,
        OvenVerdict::Burnt,
        "G(0) ~=_s G(1) proved via bare G ~> G must be Burnt, got {:?} diags={:?}",
        rep.verdict,
        rep.diagnostics
    );
    assert!(has_diag(&rep, "E_PROVER_ENDPOINT_MISMATCH"));
}

#[test]
fn ds_154_compound_claims_and_or_fail_closed() {
    for level in ["L2", "L3"] {
        let conj_src = format!(
            r#"
level {level}
module ClaimConj:
  game A:
    return 0
  game B:
    return 0
  game C:
    return 0
  game D:
    return 1
  theorem t_conj
    threat unbounded passive
    claim: (A ~=_s B) and (C ~=_s D)
    bound: 0
  proof:
    A ~> B by egg | loss: 0
"#
        );
        let rep = if level == "L3" {
            prove_strict(&conj_src)
        } else {
            prove_default(&conj_src)
        };
        assert_eq!(
            rep.verdict,
            OvenVerdict::Underbaked,
            "{level}: unproved conjunct must be Underbaked, got {:?} diags={:?}",
            rep.verdict,
            rep.diagnostics
        );
        assert!(has_diag(&rep, "E_PROVER_UNCHECKED_CLAIM"));

        let disj_src = conj_src.replace(") and (", ") or (");
        let rep_or = if level == "L3" {
            prove_strict(&disj_src)
        } else {
            prove_default(&disj_src)
        };
        assert_eq!(
            rep_or.verdict,
            OvenVerdict::Underbaked,
            "{level}: unsupported `or` claim must be Underbaked, got {:?} diags={:?}",
            rep_or.verdict,
            rep_or.diagnostics
        );
        assert!(has_diag(&rep_or, "E_PROVER_UNCHECKED_CLAIM"));
    }
}

#[test]
fn ds_194_scheme_is_notion_requires_scheme_notion_proof() {
    for level in ["L2", "L3"] {
        let src = format!(
            r#"
level {level}
import std.notions.IND_CPA
import std.assump.DDH
module M(secparam lambda = 128):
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
  game G0:
    return 0:128
  game G1:
    return 0:128
  theorem elgamal_cpa
    threat chosen-plaintext adversary (PPT)
    claim: MyElGamal is IND_CPA
    bound: 0
  proof:
    G0 ~> G1 by egg | loss: 0
"#
        );
        let rep = if level == "L3" {
            prove_strict(&src)
        } else {
            prove_default(&src)
        };
        assert_eq!(
            rep.verdict,
            OvenVerdict::Underbaked,
            "{level}: unrelated game hop must not prove `S is N`, got {:?} diags={:?}",
            rep.verdict,
            rep.diagnostics
        );
        assert!(has_diag(&rep, "E_PROVER_UNCHECKED_CLAIM"));
    }
}

#[test]
fn ds_229_literal_goal_start_user_games_checked_for_continuity() {
    let src = r#"
level L3
game G0:
  k <-$ Bits(128)
  return k
game G2:
  return 0:128
game Goal:
  k <-$ Bits(128)
  return k
game Start:
  return 0:128
theorem goal_start_bypass
  claim: G0 === G2
  bound: 0
proof:
  G0 ~> Goal by egg | loss: 0
  Start ~> G2 by egg | loss: 0
"#;
    let rep = prove_strict(src);
    assert_eq!(
        rep.verdict,
        OvenVerdict::Burnt,
        "disconnected G0 ~> Goal; Start ~> G2 must be Burnt, got {:?} diags={:?}",
        rep.verdict,
        rep.diagnostics
    );
    assert!(has_diag(&rep, "E_PROVER_HOP_DISCONTINUITY"));
}

#[test]
fn ds_155_module_and_local_game_and_lemma_scoping() {
    // Repro A: sibling module game shadowing must NOT let module A prove random == 0 via module B.
    let mod_shadow = r#"
level L2
module A:
  game RealA:
    x <-$ Bits(128)
    return x
  game IdealA:
    return 0:128
  theorem t_false
    claim: RealA ~=_s IdealA
    bound: 0
  proof:
    RealA ~> IdealA by egg | loss: 0
module B:
  game RealA:
    return 7:128
  game IdealA:
    return 7:128
"#;
    let rep_a = prove_default(mod_shadow);
    assert_ne!(
        rep_a.verdict,
        OvenVerdict::Baked,
        "sibling module B's games must not shadow module A's games: {:?}",
        rep_a.diagnostics
    );
    assert_ne!(rep_a.verdict, OvenVerdict::Proofed);

    // Repro B: proof-local game shadowing a declared claim endpoint must be rejected.
    let local_shadow = r#"
level L2
module M:
  game G:
    x <-$ Bits(128)
    return x
  game H:
    return 0:128
  theorem t_local_shadow
    claim: G ~=_s H
    bound: 0
  proof:
    game G:
      return 0:128
    G ~> H by egg | loss: 0
"#;
    let rep_b = prove_default(local_shadow);
    assert_eq!(
        rep_b.verdict,
        OvenVerdict::Burnt,
        "proof-local shadowing of claim endpoint must be Burnt, got {:?} diags={:?}",
        rep_b.verdict,
        rep_b.diagnostics
    );
    assert!(has_diag(&rep_b, "E_PROVER_ENDPOINT_MISMATCH"));

    // Repro C: same-named lemma in sibling module B must NOT cause false endpoint mismatch in A.
    let lemma_shadow = r#"
level L2
module A:
  game A1:
    return 0:128
  game A2:
    return 0:128
  lemma L
    claim: A1 === A2
    bound: 0
  proof:
    A1 ~> A2 by egg | loss: 0
  theorem t_a
    claim: A1 === A2
    bound: 0
  proof:
    A1 ~> A2 by egg (L) | loss: 0
module B:
  game B1:
    return 1:128
  game B2:
    return 1:128
  lemma L
    claim: B1 === B2
    bound: 0
  proof:
    B1 ~> B2 by egg | loss: 0
"#;
    let rep_c = prove_default(lemma_shadow);
    assert!(
        !has_diag(&rep_c, "E_PROVER_LEMMA_ENDPOINT_MISMATCH"),
        "module A's citation of L must resolve to A::L, got {:?}",
        rep_c.diagnostics
    );
}

#[test]
fn ds_197_reduction_method_form_verifies_like_body_form() {
    let method_src = r#"
level L2
import std.assump.DDH
module M(secparam lambda = 128):
  algebra G : PrimeOrderGroup(secparam = lambda)
  game RealG:
    a <-$ Z_q
    b <-$ Z_q
    return (g^a, g^b, g^(a * b))
  game IdealG:
    a <-$ Z_q
    b <-$ Z_q
    c <-$ Z_q
    return (g^a, g^b, g^c)
  reduction R(A) for DDH(G):
    identify(X, Y, Z):
      return (X, Y, Z)
  theorem t
    assuming DDH(G)
    claim: RealG ~=_c IdealG
    bound: Adv(DDH(G))
  proof:
    RealG ~> IdealG by reduce DDH(G) using R | loss: Adv(DDH(G))
"#;
    let rep = prove_default(method_src);
    let hop = &rep.theorems[0].hops[0];
    assert_eq!(
        hop.status,
        HopStatus::Verified,
        "method-form reduction should verify identically to body form, got {:?} detail={} diags={:?}",
        hop.status,
        hop.detail,
        rep.diagnostics
    );
    assert_eq!(rep.verdict, OvenVerdict::Baked, "{:?}", rep.diagnostics);
}

#[test]
fn ds_139_simulator_and_protocol_model_linkage_validated() {
    let sim_wrong_target = r#"
level L2
algebra G : PrimeOrderGroup(secparam = 128)
functionality F:
  parties: A, B
  leakage: none: Nat
  on input(A, Msg(x)):
    deliver(B, x)
functionality OtherF:
  parties: A, B
  leakage: none: Nat
  on input(A, Msg(x)):
    deliver(B, x)
protocol P realizes F:
  parties: A, B
  round 1:
    A:
      a <-$ Z_q
      pk = G.g ^ a
    A -> B: pk
protocol OtherProto realizes OtherF:
  parties: A, B
  round 1:
    A:
      b <-$ Z_q
      pk2 = G.g ^ b
    A -> B: pk2
simulator Sim_A for OtherProto realizing OtherF:
  x <-$ G
  output x
simulator Sim_B for OtherProto realizing OtherF:
  x <-$ G
  output x
theorem t
  threat semi-honest static (1-of-2, PPT)
  claim: P realizes F
  bound: 0
proof:
  case corrupt(A) using Sim_A:
    by stat_tvd (x)
  case corrupt(B) using Sim_B:
    by stat_tvd (x)
"#;
    let rep_sim = prove_default(sim_wrong_target);
    assert!(
        matches!(rep_sim.verdict, OvenVerdict::Burnt | OvenVerdict::Underbaked),
        "simulator for OtherProto/OtherF must not prove P realizes F, got {:?} diags={:?}",
        rep_sim.verdict,
        rep_sim.diagnostics
    );

    let proto_wrong_realizes = sim_wrong_target
        .replace("protocol P realizes F:", "protocol P realizes OtherF:")
        .replace("for OtherProto realizing OtherF", "for P realizing F");
    let rep_proto = prove_default(&proto_wrong_realizes);
    assert!(
        matches!(rep_proto.verdict, OvenVerdict::Burnt | OvenVerdict::Underbaked),
        "protocol P declaring `realizes OtherF` must not prove P realizes F, got {:?} diags={:?}",
        rep_proto.verdict,
        rep_proto.diagnostics
    );
}

fn sim_escape_case(sim_b_body: &str) -> String {
    format!(
        r#"
level L2
algebra G : PrimeOrderGroup(secparam = 128)
functionality F:
  parties: A, B
  leakage: none: Nat
  on input(A, Msg(x)):
    deliver(B, x)
protocol P:
  parties: A, B
  round 1:
    A:
      a <-$ Z_q
      A = G.g ^ a
    A -> B: A
fn helper(x: Bits(128)) -> Bits(128):
  return x
simulator Sim_A for P realizing F:
  x <-$ G
  output x
simulator Sim_B for P realizing F:
{sim_b_body}
theorem t
  threat semi-honest static (1-of-2, PPT)
  claim: P realizes F
  bound: 0
proof:
  case corrupt(A) using Sim_A:
    by stat_tvd (x)
  case corrupt(B) using Sim_B:
    by stat_tvd (x)
"#
    )
}

#[test]
fn ds_96_103_118_120_secret_escape_exhaustive_scanner() {
    // DS:EXT-GW5-96: block-bodied lambda assignment
    let rep_96 = prove_default(&sim_escape_case(
        "  f = (x) => {\n    y = a\n    return y\n  }\n  out = f(0)\n  output out",
    ));
    assert_eq!(rep_96.verdict, OvenVerdict::Burnt, "{:?}", rep_96.diagnostics);
    assert!(has_diag(&rep_96, "E_PROVER_SECRET_ESCAPE"), "{:?}", rep_96.diagnostics);

    // DS:EXT-GW5-103: `using` clause expression
    let rep_103 = prove_default(&sim_escape_case(
        "  out = helper(using H = a)(0:128)\n  output out",
    ));
    assert_eq!(rep_103.verdict, OvenVerdict::Burnt, "{:?}", rep_103.diagnostics);
    assert!(has_diag(&rep_103, "E_PROVER_SECRET_ESCAPE"), "{:?}", rep_103.diagnostics);

    // DS:EXT-GW5-118: `print` / `log` statements
    let rep_118_print = prove_default(&sim_escape_case("  print(a)\n  output 0:128"));
    assert_eq!(rep_118_print.verdict, OvenVerdict::Burnt, "{:?}", rep_118_print.diagnostics);
    assert!(has_diag(&rep_118_print, "E_PROVER_SECRET_ESCAPE"));

    let rep_118_log = prove_default(&sim_escape_case("  log(a)\n  output 0:128"));
    assert_eq!(rep_118_log.verdict, OvenVerdict::Burnt, "{:?}", rep_118_log.diagnostics);
    assert!(has_diag(&rep_118_log, "E_PROVER_SECRET_ESCAPE"));

    // DS:EXT-GW5-120: `Expr::Card` inner expression
    let rep_120 = prove_default(&sim_escape_case(
        "  out = |(if a == 1:1 then [0:1] else [0:1, 0:1])|\n  output out",
    ));
    assert_eq!(rep_120.verdict, OvenVerdict::Burnt, "{:?}", rep_120.diagnostics);
    assert!(has_diag(&rep_120, "E_PROVER_SECRET_ESCAPE"), "{:?}", rep_120.diagnostics);

    // Adequacy check for `honest.sk` inside `print(...)` and `using`.
    let adeq_src = sim_escape_case("  print(honest.sk)\n  output 0:128");
    let ast = proofoven_syntax::parse(&adeq_src).expect("parse");
    let compiled = lower_and_check(ast);
    assert!(
        compiled
            .diagnostics
            .iter()
            .any(|d| d.code == "E_ADEQ_SIM_ISOLATION_VIOLATION"),
        "adequacy must flag honest.sk inside print(): {:?}",
        compiled.diagnostics
    );
}

#[test]
fn opus_rt_3_4_egraph_saturation_without_ce_is_underbaked() {
    let src = r#"
level L2
game Real_OTP:
  m <-$ Bits(128)
  k <-$ Bits(128)
  return m xor k xor k xor k
game Ideal_OTP:
  c <-$ Bits(128)
  return c
theorem t_otp_kkk
  claim: Real_OTP === Ideal_OTP
  bound: 0
proof:
  Real_OTP ~> Ideal_OTP by egg | loss: 0
"#;
    let rep = prove_default(src);
    assert_eq!(
        rep.verdict,
        OvenVerdict::Underbaked,
        "saturated e-graph without counterexample must be Underbaked (not Burnt), got {:?} diags={:?}",
        rep.verdict,
        rep.diagnostics
    );
    assert!(has_diag(&rep, "E_PROVER_UNCHECKED_TACTIC"));
    assert!(!has_diag(&rep, "E_PROVER_REWRITE_FAIL"));
}

#[test]
fn ds_108_bound_const_resolution_in_prover() {
    let src = r#"
level L2
const B = 1/2
game G0:
  return 0
game G1:
  return 0
theorem t_bound_const_link
  claim: G0 ~=_s G1
  bound: B
proof:
  G0 ~> G1 by stat_tvd | loss: 1/4
"#;
    let rep = prove_default(src);
    assert_ne!(
        rep.verdict,
        OvenVerdict::Burnt,
        "const B = 1/2 should resolve in prover bound check (1/4 <= B), got {:?} diags={:?}",
        rep.verdict,
        rep.diagnostics
    );
    assert!(
        rep.theorems[0].bound_algebra_valid,
        "const B = 1/2 should satisfy 1/4 <= B, diags={:?}",
        rep.diagnostics
    );
    assert!(!has_diag(&rep, "E_REDUCTION_FALSIFIED"));
    assert!(!has_diag(&rep, "E_LEAN_BOUND_MISMATCH"));
}

#[test]
fn rev1_leaked_card_vars_scoped_to_target_func_and_unconditional_direct_only() {
    let base = |func_body: &str| {
        format!(
            r#"
level L2
functionality F_Decoy:
  parties: A, B
  on input(B, Input(sk)):
    leak(sz = |sk|)
functionality F_Target:
  parties: A, B
  on input(B, Input(sk)):
{func_body}
protocol P realizes F_Target:
  round 1:
    A -> B: msg
simulator Sim_Bad for P realizing F_Target:
  return |sk|
theorem t_card
  claim: P realizes F_Target
  bound: 0
proof:
  case corrupt(A) using Sim_Bad:
    return |sk|
"#
        )
    };

    // (a) Decoy functionality leaking `|sk|` must NOT authorize `Sim_Bad` realizing `F_Target`.
    let rep_decoy = prove_default(&base("    deliver(B, 0)"));
    assert!(
        has_diag(&rep_decoy, "E_PROVER_SECRET_ESCAPE"),
        "decoy functionality leak(|sk|) must NOT unlock |sk| for F_Target: {:?}",
        rep_decoy.diagnostics
    );

    // (b) Indirect expression `leak(flag = (|sk| > 0))` must NOT authorize raw `|sk|`.
    let rep_indirect = prove_default(&base("    leak(flag = (|sk| > 0))"));
    assert!(
        has_diag(&rep_indirect, "E_PROVER_SECRET_ESCAPE"),
        "indirect leak(|sk| > 0) must NOT unlock raw |sk|: {:?}",
        rep_indirect.diagnostics
    );

    // (c) Conditional `if false: leak(|sk|)` must NOT authorize raw `|sk|`.
    let rep_cond = prove_default(&base("    if false:\n      leak(sz = |sk|)"));
    assert!(
        has_diag(&rep_cond, "E_PROVER_SECRET_ESCAPE"),
        "conditional if false: leak(|sk|) must NOT unlock raw |sk|: {:?}",
        rep_cond.diagnostics
    );

    // (d) Guarded `when false` handler must NOT authorize raw `|sk|`.
    let rep_guard_false = prove_default(
        r#"
level L2
functionality F_Target:
  parties: A, B
  on input(B, Input(sk)) when false:
    leak(sz = |sk|)
protocol P realizes F_Target:
  round 1:
    A -> B: msg
simulator Sim_Bad for P realizing F_Target:
  return |sk|
theorem t_card_gf
  claim: P realizes F_Target
  bound: 0
proof:
  case corrupt(A) using Sim_Bad:
    return |sk|
"#,
    );
    assert!(
        has_diag(&rep_guard_false, "E_PROVER_SECRET_ESCAPE"),
        "when false leak(|sk|) must NOT unlock raw |sk|: {:?}",
        rep_guard_false.diagnostics
    );

    // (e) Positive control: direct unconditional `leak(round_sizes = (|Y|, |X_r|))` in F_Target allows |Y|.
    let rep_pos = prove_default(
        r#"
level L2
functionality F_Target:
  parties: A, B
  on input(B, InitSet(Y)):
    leak(round_sizes = (|Y|, 0))
protocol P realizes F_Target:
  round 1:
    A -> B: msg
simulator Sim_Ok for P realizing F_Target:
  return |Y|
theorem t_card_ok
  claim: P realizes F_Target
  bound: 0
proof:
  case corrupt(A) using Sim_Ok:
    return |Y|
"#,
    );
    assert!(
        !has_diag(&rep_pos, "E_PROVER_SECRET_ESCAPE"),
        "direct unconditional leak(round_sizes = (|Y|, 0)) in F_Target must allow |Y|: {:?}",
        rep_pos.diagnostics
    );
}

//! G-W1 External Fix Track B regression tests (`G12`, `G13`, `G14`):
//! - G12 (DeepSeek RT-GW1-3): Fail-closed positive group typing on `CanonBinOp::Pow`
//!   + forward domain propagation across `CanonStmt::Assign`.
//! - G13 (Carbon RT-5-1): Symmetric `===` proof extraction with `reversed: bool`
//!   and forward-closed metavariable replay checks.
//! - G14 (Opus RT-7-1): Sampled key/secret entropy introspection inside declared
//!   `TopDecl::Assumption` Real/Ideal games.

use std::collections::BTreeMap;

use proofoven_ir::{lower_and_check, OvenVerdict};
use proofoven_prover::game_lower::{
    canonicalize_game_stmts, check_adjacent_games_equiv, lower_canon_stmts_to_crypto_expr,
    DeepCryptoBinOp, DeepCryptoExpr, GameEquivResult,
};
use proofoven_prover::{assumption_game_min_key_bits, prove_ir, ProverConfig, ProverReport};
use proofoven_rewrite::replay_trace;
use proofoven_syntax::{parse, TopDecl};

fn prove_strict(src: &str) -> ProverReport {
    let ast = parse(src).unwrap_or_else(|e| panic!("parse failed: {e:?}\nsrc:\n{src}"));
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

fn extract_games<'a>(
    file: &'a proofoven_syntax::SourceFile,
) -> BTreeMap<String, &'a [proofoven_syntax::Spanned<proofoven_syntax::Stmt>]> {
    let mut out = BTreeMap::new();
    for item in &file.items {
        if let TopDecl::Game { name, body, .. } = &item.node {
            out.insert(name.clone(), body.as_slice());
        }
    }
    out
}

fn contains_gexp(e: &DeepCryptoExpr) -> bool {
    match e {
        DeepCryptoExpr::BinOp(DeepCryptoBinOp::Gexp, _, _) => true,
        DeepCryptoExpr::UnOp(_, inner) => contains_gexp(inner),
        DeepCryptoExpr::BinOp(_, l, r) => contains_gexp(l) || contains_gexp(r),
        DeepCryptoExpr::LetBind(_, r, b) => contains_gexp(r) || contains_gexp(b),
        DeepCryptoExpr::Sample(_, _, b) => contains_gexp(b),
        DeepCryptoExpr::App(_, args) => args.iter().any(contains_gexp),
        DeepCryptoExpr::Var(_) | DeepCryptoExpr::Const(_) => false,
    }
}

// ============================================================================
// G12 (DeepSeek RT-GW1-3): Fail-Closed Positive Group Typing + Forward Propagation
// ============================================================================

#[test]
fn g12_modint_and_untyped_pow_never_lower_to_gexp_and_reject_exploit() {
    let exploit_src = r#"
level L3

game ModPowLHS:
  x = 2 % 17
  b = Z(17)(5)
  c = Z(17)(4)
  return (x ^ b) ^ c

game ModPowRHS:
  x = 2 % 17
  b = Z(17)(5)
  c = Z(17)(4)
  return x ^ (b * c)

game ShadowGenLHS:
  h = 2 % 17
  b = Z(17)(5)
  c = Z(17)(4)
  return (h ^ b) ^ c

game ShadowGenRHS:
  h = 2 % 17
  b = Z(17)(5)
  c = Z(17)(4)
  return h ^ (b * c)

game UntypedBaseLHS:
  a <-$ Z_q
  b <-$ Z_q
  return (u ^ a) ^ b

game UntypedBaseRHS:
  a <-$ Z_q
  b <-$ Z_q
  return u ^ (a * b)
"#;
    let ast = parse(exploit_src).expect("exploit games must parse");
    let games = extract_games(&ast);

    // 1. `x = 2 % 17; (x^b)^c` must NEVER lower to `Gexp` and MUST NOT prove equal to `x^(b*c)`.
    let lhs_expr = lower_canon_stmts_to_crypto_expr(&canonicalize_game_stmts(games["ModPowLHS"]));
    assert!(
        !contains_gexp(&lhs_expr),
        "non-group base `x = 2 % 17` must NOT lower to Gexp, got: {}",
        lhs_expr.to_sexp()
    );
    assert!(
        matches!(
            check_adjacent_games_equiv(games["ModPowLHS"], games["ModPowRHS"]),
            GameEquivResult::NotEquivalent { .. }
        ),
        "ModInt `(x^b)^c === x^(b*c)` exploit MUST be rejected!"
    );

    // 2. Shadowing default generator name `h` with `h = 2 % 17` must STILL be non-group!
    let shadow_expr =
        lower_canon_stmts_to_crypto_expr(&canonicalize_game_stmts(games["ShadowGenLHS"]));
    assert!(
        !contains_gexp(&shadow_expr),
        "shadowed non-group local `h = 2 % 17` must NOT lower to Gexp, got: {}",
        shadow_expr.to_sexp()
    );
    assert!(
        matches!(
            check_adjacent_games_equiv(games["ShadowGenLHS"], games["ShadowGenRHS"]),
            GameEquivResult::NotEquivalent { .. }
        ),
        "shadowed non-group `h = 2 % 17; (h^b)^c === h^(b*c)` MUST be rejected!"
    );

    // 3. Arbitrary untyped free variable `u` fails closed (does NOT lower to Gexp).
    let untyped_expr =
        lower_canon_stmts_to_crypto_expr(&canonicalize_game_stmts(games["UntypedBaseLHS"]));
    assert!(
        !contains_gexp(&untyped_expr),
        "arbitrary untyped base `u` must NOT lower to Gexp, got: {}",
        untyped_expr.to_sexp()
    );
    assert!(
        matches!(
            check_adjacent_games_equiv(games["UntypedBaseLHS"], games["UntypedBaseRHS"]),
            GameEquivResult::NotEquivalent { .. }
        ),
        "untyped `(u^a)^b === u^(a*b)` MUST be rejected!"
    );
}

#[test]
fn g12_positive_group_forward_propagation_and_typed_params_still_prove() {
    // 1. Forward propagation through `h = g ^ a; return h ^ b` and `pk = G.g ^ sk; return pk ^ r`
    //    and `c2 = m * g ^ a; return c2 ^ b`
    let pos_src = r#"
level L3

algebra G : PrimeOrderGroup(secparam = 128)

game DH_Local_LHS:
  a <-$ Z_q
  b <-$ Z_q
  h = g ^ a
  return h ^ b

game DH_Local_RHS:
  a <-$ Z_q
  b <-$ Z_q
  return g ^ (a * b)

game ElGamal_PK_LHS:
  sk <-$ Z_q
  r <-$ Z_q
  pk = G.g ^ sk
  return pk ^ r

game ElGamal_PK_RHS:
  sk <-$ Z_q
  r <-$ Z_q
  return G.g ^ (sk * r)

game MulGroupLocal:
  a <-$ Z_q
  b <-$ Z_q
  c2 = m * (g ^ a)
  return c2 ^ b

game TypedGroupParamLHS(pk: G.Elem):
  a <-$ Z_q
  b <-$ Z_q
  return (pk ^ a) ^ b

game TypedGroupParamRHS(pk: G.Elem):
  a <-$ Z_q
  b <-$ Z_q
  return pk ^ (a * b)

theorem dh_local_ok
  claim: DH_Local_LHS === DH_Local_RHS
  bound: 0
proof:
  DH_Local_LHS ~> DH_Local_RHS by egg | loss: 0

theorem elgamal_pk_ok
  claim: ElGamal_PK_LHS === ElGamal_PK_RHS
  bound: 0
proof:
  ElGamal_PK_LHS ~> ElGamal_PK_RHS by egg | loss: 0

theorem typed_param_ok
  claim: TypedGroupParamLHS === TypedGroupParamRHS
  bound: 0
proof:
  TypedGroupParamLHS ~> TypedGroupParamRHS by egg | loss: 0
"#;
    let ast = parse(pos_src).expect("positive group games must parse");
    let games = extract_games(&ast);

    assert!(
        matches!(
            check_adjacent_games_equiv(games["DH_Local_LHS"], games["DH_Local_RHS"]),
            GameEquivResult::RewriteProved { .. }
        ),
        "positive control `h = g^a; return h^b === g^(a*b)` MUST prove!"
    );
    assert!(
        matches!(
            check_adjacent_games_equiv(games["ElGamal_PK_LHS"], games["ElGamal_PK_RHS"]),
            GameEquivResult::RewriteProved { .. }
        ),
        "positive control `pk = G.g^sk; return pk^r === G.g^(sk*r)` MUST prove!"
    );
    let mul_expr =
        lower_canon_stmts_to_crypto_expr(&canonicalize_game_stmts(games["MulGroupLocal"]));
    assert!(
        contains_gexp(&mul_expr),
        "`c2 = m * g^a; c2^b` must propagate group typing to `c2`, got: {}",
        mul_expr.to_sexp()
    );

    let rep = prove_strict(pos_src);
    assert_eq!(
        rep.verdict,
        OvenVerdict::Baked,
        "positive group theorems (local propagation + G.Elem param) must bake: {:?}",
        rep.diagnostics
    );
}

// ============================================================================
// G13 (Carbon RT-5-1): Symmetric `===` Proof Extraction
// ============================================================================

#[test]
fn g13_symmetric_game_equiv_proves_both_directions_with_valid_traces() {
    let src = r#"
level L3

game G1:
  a <-$ Z_q
  return a - a

game G2:
  return 0

theorem fwd_equiv
  claim: G1 === G2
  bound: 0
proof:
  G1 ~> G2 by egg | loss: 0

theorem rev_equiv
  claim: G2 === G1
  bound: 0
proof:
  G2 ~> G1 by egg | loss: 0
"#;
    let ast = parse(src).expect("symmetric equiv test must parse");
    let games = extract_games(&ast);

    // 1. Forward direction: G1 === G2
    match check_adjacent_games_equiv(games["G1"], games["G2"]) {
        GameEquivResult::RewriteProved { trace, .. } => {
            assert!(!trace.reversed, "G1 === G2 should not need reversal");
            assert!(trace.replayed_valid);
            replay_trace(&trace).expect("G1 === G2 trace must replay cleanly");
        }
        other => panic!("expected RewriteProved for G1 === G2, got {other:?}"),
    }

    // 2. Reverse direction: G2 === G1
    match check_adjacent_games_equiv(games["G2"], games["G1"]) {
        GameEquivResult::RewriteProved { trace, .. } => {
            assert!(
                trace.reversed,
                "G2 === G1 (metavar-dropping rule in reverse) should set reversed=true"
            );
            assert!(trace.replayed_valid);
            replay_trace(&trace).expect("G2 === G1 reversed trace must replay cleanly");
        }
        other => panic!("expected RewriteProved for G2 === G1, got {other:?}"),
    }

    // 3. End-to-end L3 strict prover verifies BOTH `G1 === G2` and `G2 === G1`!
    let rep = prove_strict(src);
    assert_eq!(
        rep.verdict,
        OvenVerdict::Baked,
        "both G1 === G2 and G2 === G1 must bake cleanly: {:?}",
        rep.diagnostics
    );
    assert_eq!(rep.theorems.len(), 2);
    for thm in &rep.theorems {
        assert_eq!(
            thm.verdict,
            OvenVerdict::Baked,
            "theorem {} failed",
            thm.theorem_name
        );
        let tr = thm.hops[0]
            .proof_trace
            .as_ref()
            .expect("hop must carry proof_trace");
        replay_trace(tr).expect("hop proof_trace must replay cleanly");
    }
}

// ============================================================================
// G14 (Opus RT-7-1): Assumption Game Key/Secret Entropy Introspection
// ============================================================================

#[test]
fn g14_assumption_game_weak_key_bits_caps_ot_ind_and_strong_key_passes() {
    // Note: `ToyDEM` declares NO 1-bit key type (untyped `enc(k, m)`), so the 1-bit cap MUST
    // come strictly from introspecting `k <-$ Bits(1)` inside `assumption OT_IND`'s games!
    let weak_src = r#"
level L2

scheme ToyDEM:
  enc(k: Bits(128), m: Bits(128)) -> Bits(128):
    return m

assumption OT_IND(D):
  game Real(A):
    k <-$ Bits(1)
    b <-$ Bool
    (m0, m1) <- A.choose()
    c = D.enc(k, if b then m1 else m0)
    return A.guess(c) == b
  game Ideal(A):
    k <-$ Bits(1)
    b <-$ Bool
    (m0, m1) <- A.choose()
    r <-$ Bits(128)
    return A.guess(r) == b

game Start(A):
  k <-$ Bits(128)
  b <-$ Bool
  (m0, m1) <- A.choose()
  c = ToyDEM.enc(k, if b then m1 else m0)
  return A.guess(c) == b

game End(A):
  k <-$ Bits(128)
  b <-$ Bool
  (m0, m1) <- A.choose()
  r <-$ Bits(128)
  return A.guess(r) == b

reduction R(A) for OT_IND(ToyDEM):
  choose():
    return A.choose()
  guess(c):
    return A.guess(c)

theorem weak_ot_ind
  assuming OT_IND(ToyDEM)
  claim: Start ~= End
  bound: Adv(OT_IND(ToyDEM))
proof:
  Start ~> End by reduce OT_IND(ToyDEM) using R | loss: Adv(OT_IND(ToyDEM))

refine weak_ot_ind:
  target: classical 128 bits
"#;

    let weak_ast = parse(weak_src).expect("weak OT_IND must parse");
    let weak_compiled = lower_and_check(weak_ast);
    assert_eq!(
        assumption_game_min_key_bits(&weak_compiled.ir, "OT_IND(ToyDEM)"),
        Some(1.0),
        "OT_IND with `k <-$ Bits(1)` must introspect min_key_bits = 1.0"
    );

    let weak_rep = prove_ir(&weak_compiled.ir, &ProverConfig::default());
    let weak_thm = &weak_rep.theorems[0];
    let weak_est = weak_thm
        .complexity
        .as_ref()
        .expect("weak_ot_ind must produce complexity estimate");
    let weak_comp = &weak_est.components[0];
    assert!(
        weak_comp.direct_classical_bits <= 1.0 + 1e-6,
        "OT_IND with `k <-$ Bits(1)` must cap classical bits <= 1.0, got: {weak_comp:?}"
    );
    assert!(
        weak_comp.direct_quantum_bits.unwrap_or(999.0) <= 0.5 + 1e-6,
        "OT_IND with `k <-$ Bits(1)` must cap quantum bits <= 0.5, got: {weak_comp:?}"
    );
    assert!(
        weak_comp.estimator.contains("assumption game keyspace cap"),
        "expected 'assumption game keyspace cap' note in estimator label, got: {}",
        weak_comp.estimator
    );
    assert!(
        !weak_comp.meets_target,
        "1-bit OT_IND must FAIL 128-bit classical target"
    );
    assert_eq!(
        weak_rep.verdict,
        OvenVerdict::BurntWeak,
        "1-bit OT_IND failing 128-bit target must be BurntWeak, got: {:?}",
        weak_rep.verdict
    );

    // Positive control: `OT_IND` with `k <-$ Bits(128)` (plus challenge coin `b <-$ Bool`)
    // MUST still estimate 128.0 b classical and meet the 128-bit target!
    let strong_src = weak_src
        .replace("Bits(1)", "Bits(128)")
        .replace("weak_ot_ind", "strong_ot_ind");
    let strong_ast = parse(&strong_src).expect("strong OT_IND must parse");
    let strong_compiled = lower_and_check(strong_ast);
    assert_eq!(
        assumption_game_min_key_bits(&strong_compiled.ir, "OT_IND(ToyDEM)"),
        Some(128.0),
        "OT_IND with `k <-$ Bits(128)` and `b <-$ Bool` must skip challenge coin and return 128.0"
    );

    let strong_rep = prove_ir(&strong_compiled.ir, &ProverConfig::default());
    let strong_est = strong_rep.theorems[0]
        .complexity
        .as_ref()
        .expect("strong_ot_ind must produce complexity estimate");
    let strong_comp = &strong_est.components[0];
    assert!(
        (strong_comp.direct_classical_bits - 128.0).abs() <= 1e-6,
        "OT_IND with `k <-$ Bits(128)` must estimate 128.0 b classical, got: {strong_comp:?}"
    );
    assert!(
        strong_comp.meets_target,
        "128-bit OT_IND must meet classical 128-bit target: {strong_comp:?}"
    );

    // Ideal 1-bit hard-core predicate output (`bit <-$ Bits(1); return (F(pre), bit)`) in
    // `game Ideal` MUST NOT falsely cap `OWF(F)` to 1 bit, whereas a 1-bit secret actually
    // fed into a primitive in `game Ideal` MUST still be capped to 1.0 bit!
    let gl_src = r#"
level L2

assumption OWF(F):
  game Real:
    pre <-$ OwfDom
    return (F(pre), hc(pre))
  game Ideal:
    pre <-$ OwfDom
    bit <-$ Bits(1)
    return (F(pre), bit)

assumption ReversedWeak(F):
  game Real:
    y <-$ Bits(128)
    return y
  game Ideal:
    k <-$ Bits(1)
    return F(k)
"#;
    let gl_ast = parse(gl_src).expect("GL OWF test must parse");
    let gl_compiled = lower_and_check(gl_ast);
    assert_eq!(
        assumption_game_min_key_bits(&gl_compiled.ir, "OWF(F)"),
        None,
        "bare idealized 1-bit hard-core predicate in game Ideal must NOT cap OWF(F) to 1 bit"
    );
    assert_eq!(
        assumption_game_min_key_bits(&gl_compiled.ir, "ReversedWeak(F)"),
        Some(1.0),
        "1-bit secret fed into primitive in game Ideal MUST still cap to 1.0 bit"
    );
}

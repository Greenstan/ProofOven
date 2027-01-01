//! G-W1 External Fix Track B regression tests (`G12`, `G13`, `G14`):
//! - G12 (DeepSeek RT-GW1-3): Fail-closed positive group typing on `CanonBinOp::Pow`
//!   + forward domain propagation across `CanonStmt::Assign`.
//! - G13 (Carbon RT-5-1): Symmetric `===` proof extraction with `reversed: bool`
//!   and forward-closed metavariable replay checks.
//! - G14 (Opus RT-7-1): Sampled key/secret entropy introspection inside declared
//!   `TopDecl::Assumption` Real/Ideal games.

use std::collections::BTreeMap;

use proofoven_ir::{lower_and_check, OvenVerdict};
use proofoven_prover::bound_algebra::try_extract_hybrid_multiplier;
use proofoven_prover::game_lower::{
    canonicalize_game_stmts, check_adjacent_games_equiv, collect_impure_fns,
    lower_canon_stmts_to_crypto_expr, DeepCryptoBinOp, DeepCryptoExpr, GameEquivResult,
};
use proofoven_prover::{
    assumption_game_min_key_bits, prove_ir, HopStatus, ProverConfig, ProverReport,
};
use proofoven_rewrite::replay_trace;
use proofoven_syntax::{parse, parse_expr, TopDecl};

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

// ============================================================================
// RT3-1-4 (Carbon R3): Cross-Module Impure Function Collision
// ============================================================================

#[test]
fn rt3_1_4_cross_module_pure_decoy_never_masks_impure_fn() {
    // 1. Exact Carbon R3 reproducer: `DecoyModule.flip()` (pure) declared AFTER
    //    `RealGames.flip()` (impure `b <-$ Z(2)`) must NEVER disable AUD-PRV-21 lifting.
    let exploit_after = r#"
level L3

module RealGames(secparam lambda = 128):
  fn flip() -> Int:
    b <-$ Z(2)
    return b

  game G_TwoFreshFlipsSub:
    return flip() - flip()

  game G_ConstantZero:
    return 0

  theorem two_fresh_flips_sub_eq_zero
    threat chosen-plaintext adversary (PPT)
    claim: G_TwoFreshFlipsSub === G_ConstantZero
    bound: 0
  proof:
    G_TwoFreshFlipsSub
      ~> G_ConstantZero by egg | loss: 0

module DecoyModule:
  fn flip() -> Int:
    return 0
"#;
    let ast = parse(exploit_after).expect("RT3-1-4 reproducer must parse");
    let top_refs: Vec<_> = ast.items.iter().collect();
    let impure = collect_impure_fns(&top_refs);
    assert!(
        impure.contains("flip"),
        "union of homonymous `fn flip` bodies must preserve impurity, got: {impure:?}"
    );
    assert!(
        impure.contains("RealGames.flip"),
        "qualified `RealGames.flip` must also be tracked as impure, got: {impure:?}"
    );

    let rep_after = prove_strict(exploit_after);
    assert_eq!(
        rep_after.verdict,
        OvenVerdict::Underbaked,
        "RT3-1-4 (Opus:RT-3-4): pure DecoyModule.flip() must NOT allow `flip() - flip() === 0` to bake (unproved saturation is Underbaked): {:?}",
        rep_after.diagnostics
    );
    assert!(
        rep_after
            .diagnostics
            .iter()
            .any(|d| d.code == "E_PROVER_UNCHECKED_TACTIC"),
        "expected E_PROVER_UNCHECKED_TACTIC, got: {:?}",
        rep_after.diagnostics
    );

    // 2. Transitive + module-qualified impure call (`wrap()` calls `RealGames.flip()`)
    //    with pure decoy `DecoyModule.flip` AND pure decoy `DecoyModule.wrap`.
    let exploit_transitive = r#"
level L3

module RealGames:
  fn flip() -> Int:
    b <-$ Z(2)
    return b

module WrapperMod:
  fn wrap() -> Int:
    return RealGames.flip()

  game G1:
    return wrap() - wrap()

  game G2:
    return 0

  theorem wrap_sub_zero
    claim: G1 === G2
    bound: 0
  proof:
    G1 ~> G2 by egg | loss: 0

module DecoyModule:
  fn flip() -> Int:
    return 0
  fn wrap() -> Int:
    return 0
"#;
    let rep_trans = prove_strict(exploit_transitive);
    assert_eq!(
        rep_trans.verdict,
        OvenVerdict::Underbaked,
        "transitive cross-module impure wrapper must NOT prove `wrap() - wrap() === 0` (Opus:RT-3-4: unproved saturation is Underbaked): {:?}",
        rep_trans.diagnostics
    );

    // 3. Positive control: genuinely pure function in both modules still cancels `pure_val() - pure_val() === 0`.
    let positive_pure = r#"
level L3

module RealGames:
  fn pure_val() -> Int:
    return 7

  game G1:
    return pure_val() - pure_val()

  game G2:
    return 0

  theorem pure_sub_zero
    claim: G1 === G2
    bound: 0
  proof:
    G1 ~> G2 by egg | loss: 0

module OtherModule:
  fn pure_val() -> Int:
    return 9
"#;
    let rep_pos = prove_strict(positive_pure);
    assert_eq!(
        rep_pos.verdict,
        OvenVerdict::Baked,
        "positive control pure_val() - pure_val() === 0 must bake: {:?}",
        rep_pos.diagnostics
    );
}

// ============================================================================
// RT-GW1-6 (DeepSeek R2): Eliminate Name-Based Group Heuristics in G12
// ============================================================================

#[test]
fn rt_gw1_6_scalar_struct_field_and_int_param_never_lower_to_gexp() {
    // 1. Exact DeepSeek R2 struct-field reproducer: `struct Box { g: Z(17) }`,
    //    `b = Box { g: Z(17)(2) }; (b.g ^ Z(17)(5)) ^ Z(17)(4)` vs `b.g ^ (Z(17)(5) * Z(17)(4))`.
    let struct_field_exploit = r#"
level L3
struct Box:
  g: Z(17)

module FieldGZ17(secparam lambda = 128):
  game G1:
    b = Box { g: Z(17)(2) }
    return (b.g ^ Z(17)(5)) ^ Z(17)(4)

  game G2:
    b = Box { g: Z(17)(2) }
    return b.g ^ (Z(17)(5) * Z(17)(4))

  theorem field_g_bug
    threat unbounded passive adversary
    claim: G1 === G2
    bound: 0
  proof:
    G1 ~> G2 by egg | loss: 0
"#;
    let ast_sf = parse(struct_field_exploit).expect("struct field exploit must parse");
    // Also check direct lowering does NOT emit Gexp for `b.g ^ ...`.
    let g1_stmts = ast_sf
        .items
        .iter()
        .find_map(|d| match &d.node {
            TopDecl::Module { body, .. } => body.iter().find_map(|m| match &m.node {
                TopDecl::Game { name, body, .. } if name == "G1" => Some(body.as_slice()),
                _ => None,
            }),
            _ => None,
        })
        .expect("G1 must exist");
    let g1_expr = lower_canon_stmts_to_crypto_expr(&canonicalize_game_stmts(g1_stmts));
    assert!(
        !contains_gexp(&g1_expr),
        "`b = Box {{ g: Z(17)(2) }}; (b.g ^ 5) ^ 4` must NEVER lower to Gexp, got: {}",
        g1_expr.to_sexp()
    );

    let rep_sf = prove_strict(struct_field_exploit);
    assert_eq!(
        rep_sf.verdict,
        OvenVerdict::Underbaked,
        "RT-GW1-6 (Opus:RT-3-4): scalar struct field `b.g: Z(17)` must NOT prove `(b.g^5)^4 === b.g^(5*4)`: {:?}",
        rep_sf.diagnostics
    );

    // 2. Uppercase local/param struct variable `B` AND undeclared uppercase `X.g` must also fail closed!
    let uppercase_struct_exploit = r#"
level L3
struct Box:
  g: Z(17)

game G1_Local:
  B = Box { g: Z(17)(2) }
  return (B.g ^ Z(17)(5)) ^ Z(17)(4)

game G2_Local:
  B = Box { g: Z(17)(2) }
  return B.g ^ (Z(17)(5) * Z(17)(4))

game G1_Param(B: Box):
  return (B.g ^ Z(17)(5)) ^ Z(17)(4)

game G2_Param(B: Box):
  return B.g ^ (Z(17)(5) * Z(17)(4))

game G1_UndeclaredAlg:
  return (X.g ^ Z(17)(5)) ^ Z(17)(4)

game G2_UndeclaredAlg:
  return X.g ^ (Z(17)(5) * Z(17)(4))

theorem t_local
  claim: G1_Local === G2_Local
  bound: 0
proof:
  G1_Local ~> G2_Local by egg | loss: 0

theorem t_param
  claim: G1_Param === G2_Param
  bound: 0
proof:
  G1_Param ~> G2_Param by egg | loss: 0

theorem t_undeclared_alg
  claim: G1_UndeclaredAlg === G2_UndeclaredAlg
  bound: 0
proof:
  G1_UndeclaredAlg ~> G2_UndeclaredAlg by egg | loss: 0
"#;
    let rep_up = prove_strict(uppercase_struct_exploit);
    assert_ne!(rep_up.verdict, OvenVerdict::Baked);
    for thm in &rep_up.theorems {
        assert!(
            matches!(thm.verdict, OvenVerdict::Burnt | OvenVerdict::Underbaked),
            "RT-GW1-6 theorem '{}' must fail closed (Burnt/Underbaked), got {:?}",
            thm.theorem_name,
            thm.verdict
        );
        assert!(
            !thm.hops.iter().any(|h| h.status == HopStatus::Verified),
            "RT-GW1-6 theorem '{}' must have zero Verified hops: {:?}",
            thm.theorem_name,
            thm.hops
        );
    }

    // 3. Exact DeepSeek R2 parameter variant: `game G1(g: Int)` AND untyped `game G1(g)`
    //    AND `const g = Z(17)(2)` must NEVER match hardcoded generator name `"g"`.
    let param_g_exploit = r#"
level L3

game G1_Int(g: Int):
  return (g ^ Z(17)(5)) ^ Z(17)(4)

game G2_Int(g: Int):
  return g ^ (Z(17)(5) * Z(17)(4))

game G1_Untyped(g):
  return (g ^ Z(17)(5)) ^ Z(17)(4)

game G2_Untyped(g):
  return g ^ (Z(17)(5) * Z(17)(4))

const h = Z(17)(2)

game G1_Const:
  return (h ^ Z(17)(5)) ^ Z(17)(4)

game G2_Const:
  return h ^ (Z(17)(5) * Z(17)(4))

theorem param_g_int_bug
  claim: G1_Int === G2_Int
  bound: 0
proof:
  G1_Int ~> G2_Int by egg | loss: 0

theorem param_g_untyped_bug
  claim: G1_Untyped === G2_Untyped
  bound: 0
proof:
  G1_Untyped ~> G2_Untyped by egg | loss: 0

theorem const_h_bug
  claim: G1_Const === G2_Const
  bound: 0
proof:
  G1_Const ~> G2_Const by egg | loss: 0
"#;
    let rep_pg = prove_strict(param_g_exploit);
    assert_ne!(rep_pg.verdict, OvenVerdict::Baked);
    for thm in &rep_pg.theorems {
        assert!(
            matches!(thm.verdict, OvenVerdict::Burnt | OvenVerdict::Underbaked),
            "RT-GW1-6 theorem '{}' must fail closed (Burnt/Underbaked), got {:?}",
            thm.theorem_name,
            thm.verdict
        );
        assert!(
            !thm.hops.iter().any(|h| h.status == HopStatus::Verified),
            "RT-GW1-6 theorem '{}' must have zero Verified hops: {:?}",
            thm.theorem_name,
            thm.hops
        );
    }

    // 4. Positive control: declared `algebra G : PrimeOrderGroup` with `G.g` and `g: G.Elem` STILL prove!
    let positive_group = r#"
level L3
algebra G : PrimeOrderGroup(secparam = 128)

game G1_Alg:
  a <-$ Z_q
  b <-$ Z_q
  return (G.g ^ a) ^ b

game G2_Alg:
  a <-$ Z_q
  b <-$ Z_q
  return G.g ^ (a * b)

game G1_Elem(g: G.Elem):
  a <-$ Z_q
  b <-$ Z_q
  return (g ^ a) ^ b

game G2_Elem(g: G.Elem):
  a <-$ Z_q
  b <-$ Z_q
  return g ^ (a * b)

theorem alg_ok
  claim: G1_Alg === G2_Alg
  bound: 0
proof:
  G1_Alg ~> G2_Alg by egg | loss: 0

theorem elem_ok
  claim: G1_Elem === G2_Elem
  bound: 0
proof:
  G1_Elem ~> G2_Elem by egg | loss: 0
"#;
    let rep_pos = prove_strict(positive_group);
    assert_eq!(
        rep_pos.verdict,
        OvenVerdict::Baked,
        "positive control `G.g` and `g: G.Elem` must bake: {:?}",
        rep_pos.diagnostics
    );
}

// ============================================================================
// RT-GW1-7 (DeepSeek R2): User-Defined `fn` Shadowing Builtin Operator Names
// ============================================================================

#[test]
fn rt_gw1_7_user_defined_fn_shadowing_builtin_ops_never_lowers_to_crypto_op() {
    // 1. Exact DeepSeek R2 reproducer: `fn gmul(a: Int, b: Int) -> Int: return a - b`.
    let fn_gmul_exploit = r#"
level L3
module FnGmulSpoof(secparam lambda = 128):
  fn gmul(a: Int, b: Int) -> Int:
    return a - b

  game G1(x: Int, y: Int):
    return gmul(x, y)

  game G2(x: Int, y: Int):
    return gmul(y, x)

  theorem fn_gmul_bug
    threat unbounded passive adversary
    claim: G1 === G2
    bound: 0
  proof:
    G1 ~> G2 by egg | loss: 0
"#;
    let rep_gmul = prove_strict(fn_gmul_exploit);
    assert_ne!(
        rep_gmul.verdict,
        OvenVerdict::Baked,
        "RT-GW1-7: user `fn gmul` (subtraction) MUST NOT prove `gmul(x, y) === gmul(y, x)`!"
    );

    // 2. Parallel `fn gexp` shadowing reproducer: `fn gexp(a, b) = a + b`.
    let fn_gexp_exploit = r#"
level L3
module FnGexpSpoof:
  fn gexp(a: Int, b: Int) -> Int:
    return a + b

  game G1(x: Int):
    return (gexp(x, 5)) ^ 4

  game G2(x: Int):
    return gexp(x, 5 * 4)

  theorem fn_gexp_bug
    claim: G1 === G2
    bound: 0
  proof:
    G1 ~> G2 by egg | loss: 0
"#;
    let rep_gexp = prove_strict(fn_gexp_exploit);
    assert_ne!(
        rep_gexp.verdict,
        OvenVerdict::Baked,
        "RT-GW1-7: user `fn gexp` (addition) MUST NOT prove `(gexp(x, 5))^4 === gexp(x, 20)`!"
    );

    // 3. `fn add` shadowing a native `CryptoLang` grammar head (`add` is commutative in e-graph,
    //    but user `fn add(a, b) = a - b` is non-commutative) AND `fn pairing` shadowing!
    let fn_add_and_pairing_exploit = r#"
level L3
fn add(a: Int, b: Int) -> Int:
  return a - b

fn pairing(a: Int, b: Int) -> Int:
  return a - b

game G1_Add(x: Int, y: Int):
  return add(x, y)

game G2_Add(x: Int, y: Int):
  return add(y, x)

game G1_Pair(x: Int, y: Int):
  return pairing(x, y)

game G2_Pair(x: Int, y: Int):
  return pairing(y, x)

theorem fn_add_bug
  claim: G1_Add === G2_Add
  bound: 0
proof:
  G1_Add ~> G2_Add by egg | loss: 0

theorem fn_pairing_bug
  claim: G1_Pair === G2_Pair
  bound: 0
proof:
  G1_Pair ~> G2_Pair by egg | loss: 0
"#;
    let rep_add_pair = prove_strict(fn_add_and_pairing_exploit);
    assert_ne!(
        rep_add_pair.verdict,
        OvenVerdict::Baked,
        "RT-GW1-7: user `fn add` / `fn pairing` MUST NOT lower to CryptoLang heads!"
    );
    for thm in &rep_add_pair.theorems {
        assert_ne!(
            thm.verdict,
            OvenVerdict::Baked,
            "RT-GW1-7 theorem '{}' must not bake: {:?}",
            thm.theorem_name,
            thm.diagnostics
        );
    }

    // 4. Positive control: unshadowed builtin `gmul(x, y)` / `xor(x, y)` STILL lower to crypto ops.
    let positive_builtin = r#"
level L3

game G1:
  return gmul(x, y)

game G2:
  return gmul(y, x)

theorem builtin_gmul_comm_ok
  claim: G1 === G2
  bound: 0
proof:
  G1 ~> G2 by egg | loss: 0
"#;
    let rep_pos = prove_strict(positive_builtin);
    assert_eq!(
        rep_pos.verdict,
        OvenVerdict::Baked,
        "positive control unshadowed builtin `gmul` commutativity must bake: {:?}",
        rep_pos.diagnostics
    );
}

// ============================================================================
// RT3-7-1 (Carbon R3): Negative Symbolic Hybrid Ranges & `saw_case` Endpoint Check
// ============================================================================

#[test]
fn rt3_7_1_negative_symbolic_hybrid_range_and_saw_case_endpoint_check() {
    // 1. Unit tests on `try_extract_hybrid_multiplier` for reversed/zero/negative symbolic ranges.
    for bad_range in [
        "(U + U - 1)..U",
        "U..U",
        "(U + 1)..=U",
        "(U + 2)..=U",
        "U..0",
        "0..(U - V)",
        "1..U",
        "-U",
        "0",
    ] {
        let expr = parse_expr(bad_range).unwrap_or_else(|e| panic!("parse {bad_range}: {e:?}"));
        assert!(
            try_extract_hybrid_multiplier(&expr.node).is_err(),
            "RT3-7-1: non-positive/negative symbolic hybrid range `{bad_range}` MUST be rejected"
        );
    }

    // Positive controls for valid symbolic & concrete hybrid ranges.
    for good_range in ["1..=U", "0..U", "0..=N", "-5..N", "1..=4", "delta"] {
        let expr = parse_expr(good_range).unwrap_or_else(|e| panic!("parse {good_range}: {e:?}"));
        assert!(
            try_extract_hybrid_multiplier(&expr.node).is_ok(),
            "valid hybrid range `{good_range}` must be accepted"
        );
    }

    // 2. Exact Carbon R3 P-256 tightness spoof reproducer:
    //    `by hybrid u in 1..=U` chained with `by hybrid u in (U + U - 1)..U` MUST fail with
    //    `E_PROVER_INVALID_HYBRID_RANGE`, verdict `Burnt`, and NEVER cancel `U * Adv(DDH(G))`!
    let p256_spoof = r#"
level L2
import std.assump.DDH

module P256TightnessSpoof(secparam lambda = 128):
  algebra G : PrimeOrderGroup(secparam = lambda)

  game Real_SingleUser_EG:
    a <-$ Z_q
    b <-$ Z_q
    pk = g^a
    c1 = g^b
    c2 = m * g^(a * b)
    return (pk, c1, c2)

  game Ideal_SingleUser_EG:
    a <-$ Z_q
    b <-$ Z_q
    c <-$ Z_q
    pk = g^a
    c1 = g^b
    c2 = m * g^c
    return (pk, c1, c2)

  reduction Red_SingleUser_DDH(ch) for DDH(G):
    (pk, c1, z) = ch
    c2 = m * z
    return (pk, c1, c2)

  lemma single_user_elgamal_ddh
    assuming DDH(G)
    threat   chosen-plaintext adversary (PPT)
    claim:   Real_SingleUser_EG ~=_c Ideal_SingleUser_EG
    bound:   Adv(DDH(G))
  proof:
    Real_SingleUser_EG
      ~> Ideal_SingleUser_EG by reduce DDH(G) using Red_SingleUser_DDH | loss: Adv(DDH(G))

  game Real_MultiUser_EG:
    a <-$ Z_q
    b <-$ Z_q
    pk = g^a
    c1 = g^b
    c2 = m * g^(a * b)
    return (pk, c1, c2)

  game Mid_MultiUser_EG:
    a <-$ Z_q
    b <-$ Z_q
    c <-$ Z_q
    pk = g^a
    c1 = g^b
    c2 = m * g^c
    return (pk, c1, c2)

  game Ideal_MultiUser_EG:
    a <-$ Z_q
    b <-$ Z_q
    c <-$ Z_q
    pk = g^a
    c1 = g^b
    c2 = m * g^c
    return (pk, c1, c2)

  theorem multiuser_p256_spoofed_tight
    assuming DDH(G)
    threat   chosen-plaintext adversary (PPT)
    claim:   Real_MultiUser_EG ~=_c Ideal_MultiUser_EG
    bound:   Adv(DDH(G))
  proof:
    Real_MultiUser_EG
      ~> Mid_MultiUser_EG by hybrid u in 1..=U using single_user_elgamal_ddh
      ~> Ideal_MultiUser_EG by hybrid u in (U + U - 1)..U using single_user_elgamal_ddh

  refine multiuser_p256_spoofed_tight:
    profile: U = 1073741824, metric = br-fixed
    target:  classical 128 bits
    params:  G = P256
"#;
    let ast_spoof = parse(p256_spoof).expect("P-256 spoof test must parse");
    let compiled_spoof = lower_and_check(ast_spoof);
    let rep_spoof = prove_ir(&compiled_spoof.ir, &ProverConfig::default());
    assert_eq!(
        rep_spoof.verdict,
        OvenVerdict::Burnt,
        "RT3-7-1: negative symbolic hybrid range `(U + U - 1)..U` must burn: {:?}",
        rep_spoof.diagnostics
    );
    assert!(
        rep_spoof
            .diagnostics
            .iter()
            .any(|d| d.code == "E_PROVER_INVALID_HYBRID_RANGE"),
        "expected E_PROVER_INVALID_HYBRID_RANGE, got: {:?}",
        rep_spoof.diagnostics
    );
    let multi_thm = rep_spoof
        .theorems
        .iter()
        .find(|t| t.theorem_name == "multiuser_p256_spoofed_tight")
        .expect("multiuser_p256_spoofed_tight theorem must exist");
    assert!(
        multi_thm.summed_hop_bound.contains("U"),
        "failed negative hybrid hop must NEVER cancel U out of summed_hop_bound, got: {}",
        multi_thm.summed_hop_bound
    );

    // 3. `saw_case` endpoint bypass: empty `case honest:` after incomplete `main_hops`
    //    (`G0 ~> G1` when claim is `G0 === G_Target`) MUST fail with `E_PROVER_ENDPOINT_MISMATCH`.
    let saw_case_bypass = r#"
level L3

game G0:
  return 0

game G1:
  return 0

game G_Target:
  return 1

theorem empty_case_endpoint_bypass
  claim: G0 === G_Target
  bound: 0
proof:
  G0 ~> G1 by egg | loss: 0
  case honest:
    x = 1
"#;
    let rep_bypass = prove_strict(saw_case_bypass);
    assert_eq!(
        rep_bypass.verdict,
        OvenVerdict::Burnt,
        "RT3-7-1: empty `case honest:` must NOT bypass `main_hops` endpoint check: {:?}",
        rep_bypass.diagnostics
    );
    assert!(
        rep_bypass
            .diagnostics
            .iter()
            .any(|d| d.code == "E_PROVER_ENDPOINT_MISMATCH"),
        "expected E_PROVER_ENDPOINT_MISMATCH on empty `case honest:`, got: {:?}",
        rep_bypass.diagnostics
    );

    // 4. Positive control: valid multi-case proof (both empty `main_hops` + complete cases,
    //    AND prefix `main_hops` + continuing case) must still bake cleanly!
    let valid_cases = r#"
level L3

game G0:
  a <-$ Z_q
  return a - a

game G1:
  return 0

game G_Target:
  return 0

simulator Sim_A for G0 realizing G_Target:
  output 0

theorem valid_multicase_empty_main
  claim: G0 === G_Target
  bound: 0
proof:
  case honest:
    G0 ~> G_Target by egg | loss: 0
  case corrupt(A) using Sim_A:
    G0 ~> G_Target by egg | loss: 0

theorem valid_multicase_prefix_main
  claim: G0 === G_Target
  bound: 0
proof:
  G0 ~> G1 by egg | loss: 0
  case honest:
    G1 ~> G_Target by egg | loss: 0
"#;
    let rep_valid_cases = prove_strict(valid_cases);
    assert_eq!(
        rep_valid_cases.verdict,
        OvenVerdict::Baked,
        "positive control valid multi-case proofs must bake: {:?}",
        rep_valid_cases.diagnostics
    );
}

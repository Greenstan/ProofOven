//! Failing-first regression suite for Spec 17 Gate G-W5 Batch 2 (`B2-B`, `FAM-06`:
//! `game_lower.rs` soundness, injective encoding, purity, exhaustiveness, and pure helper inlining).
//!
//! Covers all 15 assigned findings:
//! - `Kimi:RT-1-29`: Tuple arity conflation `(x, y, z)` vs `(x, (y, z))`
//! - `Kimi:RT-1-32`: `canon_expr_dist_arg` non-injective `_`-join and `neg_` serialization
//! - `Kimi:RT-1-33`: `emit_pattern_assign` parallel tuple destructuring `(x, y) = (y, x)`
//! - `Kimi:RT-1-34`: Built-in op vs user `fn` namespace collision (`index`, `__list`, `__set`, `field.*`, ...)
//! - `Kimi:RT-1-45`: `collect_stmt_list_reads` `If` (and `While`/`For`) liveness merge
//! - `Kimi:RT-1-46`: `for` loop-index scoping carve-outs & `$fallthrough$` loop-body lowering
//! - `Kimi:RT-3-12`: `Expr::Bits` raw string normalization (`1:8` == `0x01:8`, no free `Var("0x01")`)
//! - `DS:EXT-GW5-97`: `Stmt::Assert` / `Stmt::Verify` marked impure transitively
//! - `DS:EXT-GW5-104`: Dotted method calls on adversary/oracle/unknown receivers marked impure transitively
//! - `DS:EXT-GW5-129`: `CanonExpr::Lambda` body purity & dynamic `$apply` impurity
//! - `DS:EXT-GW5-131`: Eliminate Debug-stringification catch-alls in `lower_syntax_expr` & `Stmt::Match`
//! - `DS:EXT-GW5-195`: Preserve `Expr::Call.using` overrides during lowering
//! - `DS:EXT-GW5-196`: Exhaustive reduction oracle-call substitution & alpha-renaming + fail-closed residual check
//! - `DS:EXT-GW5-210`: Distribution free variables & alpha-renumbering inside `$zq$sym$` / `$bits$sym$` / `$dist$`
//! - `Opus:RT-5-3`: Inline verified-pure non-recursive helper functions for corpus `D04` ElGamal

use proofoven_prover::game_lower::{
    canonicalize_canon_stmts, check_adjacent_games_equiv_with_file_context,
    check_reduction_hop_with_file_context, collect_file_lower_context, collect_impure_fns,
    collect_resolved_games, inline_assumption_into_reduction, lower_canon_stmts_to_crypto_expr,
    lower_syntax_expr, lower_syntax_stmts, CanonExpr, CanonStmt, DeepCryptoConst, DeepCryptoExpr,
    GameEquivResult, ReductionCheckResult, ResolvedGame,
};
use proofoven_syntax::{parse, Expr, Param, Spanned, TopDecl};

fn collect_all_decls<'a>(items: &'a [Spanned<TopDecl>], out: &mut Vec<&'a Spanned<TopDecl>>) {
    for d in items {
        out.push(d);
        match &d.node {
            TopDecl::Module { body, .. }
            | TopDecl::Scheme { body, .. }
            | TopDecl::Impl { body, .. }
            | TopDecl::Algebra { body, .. } => {
                collect_all_decls(body, out);
            }
            _ => {}
        }
    }
}

fn check_games(src: &str, g1: &str, g2: &str) -> GameEquivResult {
    let sf = parse(src).expect("parse oven source");
    let mut decls = Vec::new();
    collect_all_decls(&sf.items, &mut decls);
    let impure = collect_impure_fns(&decls);
    let file_ctx = collect_file_lower_context(&decls);
    let games = collect_resolved_games(&decls);
    let rg1: &ResolvedGame = games.get(g1).unwrap_or_else(|| panic!("missing game {g1}"));
    let rg2: &ResolvedGame = games.get(g2).unwrap_or_else(|| panic!("missing game {g2}"));
    let mut p1 = rg1.params.clone();
    p1.extend(impure.iter().cloned());
    let mut p2 = rg2.params.clone();
    p2.extend(impure.iter().cloned());
    check_adjacent_games_equiv_with_file_context(
        &rg1.body,
        &p1,
        &rg1.param_types,
        &rg1.group_params,
        &rg1.non_group_params,
        &rg2.body,
        &p2,
        &rg2.param_types,
        &rg2.group_params,
        &rg2.non_group_params,
        &file_ctx,
    )
}

fn assert_not_equiv(res: GameEquivResult, msg: &str) {
    assert!(
        matches!(res, GameEquivResult::NotEquivalent { .. }),
        "{msg}: expected NotEquivalent, got {res:?}"
    );
}

fn assert_equiv(res: GameEquivResult, msg: &str) {
    assert!(
        matches!(
            res,
            GameEquivResult::CanonIdentical { .. } | GameEquivResult::RewriteProved { .. }
        ),
        "{msg}: expected equivalent (CanonIdentical or RewriteProved), got {res:?}"
    );
}

// ============================================================================
// 1. Kimi:RT-1-29 — Tuple arity conflation `(x, y, z)` vs `(x, (y, z))`
// ============================================================================

#[test]
fn kimi_rt_1_29_flat_3tuple_distinct_from_nested_pair() {
    let src = r#"
game G_Flat:
  x <-$ Bits(128)
  y <-$ Bits(128)
  z <-$ Bits(128)
  return (x, y, z)

game G_Nested:
  x <-$ Bits(128)
  y <-$ Bits(128)
  z <-$ Bits(128)
  return (x, (y, z))

game G_FlatSame:
  a <-$ Bits(128)
  b <-$ Bits(128)
  c <-$ Bits(128)
  return (a, b, c)
"#;
    assert_not_equiv(
        check_games(src, "G_Flat", "G_Nested"),
        "RT-1-29: flat 3-tuple (x, y, z) must NOT equate with nested (x, (y, z))",
    );
    assert_equiv(
        check_games(src, "G_Flat", "G_FlatSame"),
        "RT-1-29 positive control: identical flat 3-tuples must still equate",
    );
    // Round-trip via sexp must keep 3-tuple and nested 2-tuple distinct.
    let e_flat = lower_canon_stmts_to_crypto_expr(&canonicalize_canon_stmts(&[CanonStmt::Return(
        Some(CanonExpr::Tuple(vec![
            CanonExpr::Var("x".into()),
            CanonExpr::Var("y".into()),
            CanonExpr::Var("z".into()),
        ])),
    )]));
    let e_nest = lower_canon_stmts_to_crypto_expr(&canonicalize_canon_stmts(&[CanonStmt::Return(
        Some(CanonExpr::Tuple(vec![
            CanonExpr::Var("x".into()),
            CanonExpr::Tuple(vec![CanonExpr::Var("y".into()), CanonExpr::Var("z".into())]),
        ])),
    )]));
    assert_ne!(e_flat, e_nest, "RT-1-29: DeepCryptoExpr must differ");
    assert_ne!(
        DeepCryptoExpr::from_sexp(&e_flat.to_sexp()).unwrap(),
        DeepCryptoExpr::from_sexp(&e_nest.to_sexp()).unwrap(),
        "RT-1-29: sexp round-trip must preserve 3-tuple vs nested pair distinction"
    );
}

// ============================================================================
// 2. Kimi:RT-1-32 — `canon_expr_dist_arg` non-injective `_`-join / `neg_`
// ============================================================================

#[test]
fn kimi_rt_1_32_dist_arg_encoding_is_injective() {
    let src = r#"
game G_BernCall:
  x <-$ bernoulli(p(1, 2))
  return x

game G_BernUnderscore:
  x <-$ bernoulli(p_1(2))
  return x

game G_UnifNeg:
  x <-$ uniform((-y)..10)
  return x

game G_UnifNegIdent:
  x <-$ uniform(neg_y..10)
  return x
"#;
    assert_not_equiv(
        check_games(src, "G_BernCall", "G_BernUnderscore"),
        "RT-1-32: bernoulli(p(1, 2)) must NOT collide with bernoulli(p_1(2))",
    );
    assert_not_equiv(
        check_games(src, "G_UnifNeg", "G_UnifNegIdent"),
        "RT-1-32: uniform((-y)..10) must NOT collide with uniform(neg_y..10)",
    );
}

// ============================================================================
// 3. Kimi:RT-1-33 — `emit_pattern_assign` parallel tuple destructuring
// ============================================================================

#[test]
fn kimi_rt_1_33_parallel_tuple_destructuring_swap() {
    let src = r#"
game G_Swap:
  x <-$ Bits(128)
  y <-$ Bits(128)
  (x, y) = (y, x)
  return (x, y)

game G_SeqOverwrite:
  x <-$ Bits(128)
  y <-$ Bits(128)
  x = y
  y = x
  return (x, y)

game G_DirectSwap:
  x <-$ Bits(128)
  y <-$ Bits(128)
  return (y, x)
"#;
    assert_not_equiv(
        check_games(src, "G_Swap", "G_SeqOverwrite"),
        "RT-1-33: parallel (x, y) = (y, x) must NOT equate with sequential x = y; y = x",
    );
    assert_equiv(
        check_games(src, "G_Swap", "G_DirectSwap"),
        "RT-1-33 positive control: parallel (x, y) = (y, x); return (x, y) must equal return (y, x)",
    );
}

// ============================================================================
// 4. Kimi:RT-1-34 — Built-in op vs user `fn` namespace collision
// ============================================================================

#[test]
fn kimi_rt_1_34_builtin_callees_do_not_collide_with_user_fns() {
    let src = r#"
fn index(a, i):
  return 999

fn __list(a, b):
  return 888

fn __set(a, b):
  return 777

fn range(a, b):
  return 666

fn range_inc(a, b):
  return 555

fn __float(x):
  return 444

fn __apply(f, x):
  return 333

fn __unit():
  return 222

fn sample_inline(d):
  return 111

game G_IdxOp(arr):
  return arr[0]

game G_IdxFn(arr):
  return index(arr, 0)

game G_ListOp(x):
  return [x, 5]

game G_ListFn(x):
  return __list(x, 5)

game G_SetOp(x):
  return {x, 5}

game G_SetFn(x):
  return __set(x, 5)

game G_RangeOp(a, b):
  return a..b

game G_RangeFn(a, b):
  return range(a, b)

game G_RangeIncOp(a, b):
  return a..=b

game G_RangeIncFn(a, b):
  return range_inc(a, b)
"#;
    assert_not_equiv(
        check_games(src, "G_IdxOp", "G_IdxFn"),
        "RT-1-34: arr[0] must NOT equate with user fn index(arr, 0)",
    );
    assert_not_equiv(
        check_games(src, "G_ListOp", "G_ListFn"),
        "RT-1-34: [x, 5] must NOT equate with user fn __list(x, 5)",
    );
    assert_not_equiv(
        check_games(src, "G_SetOp", "G_SetFn"),
        "RT-1-34: {x, 5} must NOT equate with user fn __set(x, 5)",
    );
    assert_not_equiv(
        check_games(src, "G_RangeOp", "G_RangeFn"),
        "RT-1-34: a..b must NOT equate with user fn range(a, b)",
    );
    assert_not_equiv(
        check_games(src, "G_RangeIncOp", "G_RangeIncFn"),
        "RT-1-34: a..=b must NOT equate with user fn range_inc(a, b)",
    );
    // Verify reserved `$`-prefixed callees are emitted for Expr::Field / Expr::Index / Expr::List / Expr::Set.
    let sf = parse("game G(o, a): return (o.f, a[0], [1], {1})").unwrap();
    let mut decls = Vec::new();
    collect_all_decls(&sf.items, &mut decls);
    let games = collect_resolved_games(&decls);
    let lowered = lower_syntax_stmts(&games["G"].body);
    let s = format!("{lowered:?}");
    assert!(s.contains("$field$f"), "expected $field$f callee, got: {s}");
    assert!(s.contains("\"$index\""), "expected $index callee, got: {s}");
    assert!(s.contains("\"$list\""), "expected $list callee, got: {s}");
    assert!(s.contains("\"$set\""), "expected $set callee, got: {s}");
}

// ============================================================================
// 5. Kimi:RT-1-45 — `collect_stmt_list_reads` `If` liveness merge
// ============================================================================

#[test]
fn kimi_rt_1_45_if_liveness_merge_preserves_outer_branch_assign() {
    let src = r#"
game G_Branch0:
  b <-$ Bits(1)
  c <-$ Bits(1)
  if b == 1:1:
    x = 0
  else:
    x = 1
  if c == 1:1:
    x = 2
    return x
  else:
    return x

game G_Branch1:
  b <-$ Bits(1)
  c <-$ Bits(1)
  if b == 1:1:
    x = 1
  else:
    x = 0
  if c == 1:1:
    x = 2
    return x
  else:
    return x
"#;
    assert_not_equiv(
        check_games(src, "G_Branch0", "G_Branch1"),
        "RT-1-45: outer if branch assignments read on else branch of second if must NOT be erased",
    );

    // Also ensure While loop liveness retains post-loop reads even when body assigns var.
    let while_stmts = vec![
        CanonStmt::Assign {
            var: "x".into(),
            rhs: CanonExpr::Int(1),
        },
        CanonStmt::While {
            cond: CanonExpr::Var("c".into()),
            expected_iters: None,
            body: vec![CanonStmt::Assign {
                var: "x".into(),
                rhs: CanonExpr::Int(2),
            }],
        },
        CanonStmt::Return(Some(CanonExpr::Var("x".into()))),
    ];
    let canon = canonicalize_canon_stmts(&while_stmts);
    let assigns_count = canon
        .iter()
        .filter(|s| matches!(s, CanonStmt::Assign { rhs: CanonExpr::Int(1), .. }))
        .count();
    assert_eq!(
        assigns_count, 1,
        "RT-1-45: pre-while assignment `x = 1` must stay live (while may run 0 times), got: {canon:?}"
    );
}

// ============================================================================
// 6. Kimi:RT-1-46 — `for` loop-index scoping & `$fallthrough$` sentinel
// ============================================================================

#[test]
fn kimi_rt_1_46_for_loop_index_scoping_and_no_fallthrough_dead_elim() {
    let src = r#"
game G_RebindIdx:
  i <-$ Z(3)
  for i in 0..1:
    i = 0
  return i

game G_NoLoop:
  i <-$ Z(3)
  return i

game G_LoopSample:
  for i in 0..1:
    i <-$ Z(3)
  return 0

game G_Empty0:
  return 0

game G_LoopBodyAssign:
  for i in 0..1:
    x = 0
  return x

game G_LoopBodyAssign1:
  for i in 0..1:
    x = 1
  return x
"#;
    assert_not_equiv(
        check_games(src, "G_RebindIdx", "G_NoLoop"),
        "RT-1-46 (2A): for-loop rebinding `i = 0` must NOT collapse to pre-loop sample `i`",
    );
    assert_not_equiv(
        check_games(src, "G_LoopSample", "G_Empty0"),
        "RT-1-46 (2B): for-loop body sampling must NOT be eliminated via $fallthrough$ + rw_dead_sample_elim_zq",
    );
    assert_not_equiv(
        check_games(src, "G_LoopBodyAssign", "G_LoopBodyAssign1"),
        "RT-1-46: distinct live assignments inside for-loop body must NOT collapse to $fallthrough$",
    );
    // Ensure direct lowering of a loop body preserves assignments/samples and never uses `$fallthrough$`.
    let for_assign0 = lower_canon_stmts_to_crypto_expr(&[CanonStmt::For {
        var: "i".into(),
        iter: CanonExpr::Int(1),
        body: vec![CanonStmt::Assign {
            var: "x".into(),
            rhs: CanonExpr::Int(0),
        }],
    }]);
    let for_assign1 = lower_canon_stmts_to_crypto_expr(&[CanonStmt::For {
        var: "i".into(),
        iter: CanonExpr::Int(1),
        body: vec![CanonStmt::Assign {
            var: "x".into(),
            rhs: CanonExpr::Int(1),
        }],
    }]);
    assert_ne!(
        for_assign0, for_assign1,
        "RT-1-46: direct lowering of loop body assignments must NOT drop them against $fallthrough$"
    );
    assert!(!for_assign0.to_sexp().contains("$fallthrough$"));
    // Ensure direct lowering of a loop body never uses `$fallthrough$`.
    let for_lowered = lower_canon_stmts_to_crypto_expr(&[CanonStmt::For {
        var: "i".into(),
        iter: CanonExpr::Int(1),
        body: vec![CanonStmt::Sample {
            var: "x".into(),
            dist: CanonExpr::Call {
                callee: "Z".into(),
                args: vec![CanonExpr::Int(3)],
            },
        }],
    }]);
    let sexp = for_lowered.to_sexp();
    assert!(
        !sexp.contains("$fallthrough$"),
        "RT-1-46: lowered for-loop body must NEVER contain $fallthrough$, got: {sexp}"
    );
}

// ============================================================================
// 7. Kimi:RT-3-12 — `Expr::Bits` raw string normalization
// ============================================================================

#[test]
fn kimi_rt_3_12_bits_literal_normalization_and_no_free_var() {
    let src = r#"
game G_Dec:
  return 1:8

game G_HexPad:
  return 0x01:8

game G_HexUpper:
  return 0x0A:8

game G_HexLower:
  return 0x0a:8

game G_Bin:
  return 0b00001010:8

game G_Oct:
  return 0o12:8

game G_HexWide:
  return 0x0001:16
"#;
    assert_equiv(
        check_games(src, "G_Dec", "G_HexPad"),
        "RT-3-12: 1:8 must equate with 0x01:8",
    );
    assert_equiv(
        check_games(src, "G_HexUpper", "G_HexLower"),
        "RT-3-12: 0x0A:8 must equate with 0x0a:8",
    );
    assert_equiv(
        check_games(src, "G_HexLower", "G_Bin"),
        "RT-3-12: 0x0a:8 must equate with 0b00001010:8",
    );
    assert_equiv(
        check_games(src, "G_HexLower", "G_Oct"),
        "RT-3-12: 0x0a:8 must equate with 0o12:8",
    );
    assert_not_equiv(
        check_games(src, "G_HexPad", "G_HexWide"),
        "RT-3-12: 0x01:8 must NOT equate with 0x0001:16 (different widths)",
    );
    let expr = lower_canon_stmts_to_crypto_expr(&canonicalize_canon_stmts(&[CanonStmt::Return(
        Some(lower_syntax_expr(&Expr::Bits {
            raw: "0x01".to_string(),
            width: Some(8),
        })),
    )]));
    assert!(
        matches!(expr, DeepCryptoExpr::Const(DeepCryptoConst::Sym(ref s)) if s == "$bvlit$8$1"),
        "RT-3-12: expected Const(Sym(\"$bvlit$8$1\")), got {expr:?}"
    );
    let rt = DeepCryptoExpr::from_sexp(&expr.to_sexp()).unwrap();
    assert!(
        !matches!(rt, DeepCryptoExpr::Var(_)),
        "RT-3-12: sexp round-trip must NOT produce free Var, got {rt:?}"
    );
}

// ============================================================================
// 8. DS:EXT-GW5-97, EXT-GW5-104, EXT-GW5-129 — Sound Purity Analysis
// ============================================================================

#[test]
fn ds_ext_gw5_97_assert_and_verify_helpers_are_impure() {
    let src = r#"
fn check_assert(x: Bits(1)) -> Bits(1):
  assert(x != 0:1, "zero")
  return x

fn wrap_assert(x: Bits(1)) -> Bits(1):
  return check_assert(x)

fn check_verify(x: Bits(1)) -> Bits(1):
  verify x != 0:1 else abort("zero")
  return x

game G_Assert:
  x <-$ Bits(1)
  y = wrap_assert(x)
  return 0:1

game G_Verify:
  x <-$ Bits(1)
  y = check_verify(x)
  return 0:1

game G_Clean:
  x <-$ Bits(1)
  return 0:1
"#;
    let sf = parse(src).unwrap();
    let mut decls = Vec::new();
    collect_all_decls(&sf.items, &mut decls);
    let impure = collect_impure_fns(&decls);
    assert!(impure.contains("check_assert"), "EXT-GW5-97: check_assert must be impure");
    assert!(impure.contains("wrap_assert"), "EXT-GW5-97: wrap_assert must be transitively impure");
    assert!(impure.contains("check_verify"), "EXT-GW5-97: check_verify must be impure");
    assert_not_equiv(
        check_games(src, "G_Assert", "G_Clean"),
        "EXT-GW5-97: dead assert helper must NOT be eliminated",
    );
    assert_not_equiv(
        check_games(src, "G_Verify", "G_Clean"),
        "EXT-GW5-97: dead verify helper must NOT be eliminated",
    );
}

#[test]
fn ds_ext_gw5_104_dotted_method_call_helpers_are_impure() {
    let src = r#"
fn call_adv(A, m):
  return A.guess(m)

fn wrap_adv(A, m):
  return call_adv(A, m)

game G_Dead(A):
  x = wrap_adv(A, 0)
  return 0

game G_Empty(A):
  return 0

game G_Ord1(A):
  x = call_adv(A, 0)
  y = call_adv(A, 1)
  return 0

game G_Ord2(A):
  y = call_adv(A, 1)
  x = call_adv(A, 0)
  return 0
"#;
    let sf = parse(src).unwrap();
    let mut decls = Vec::new();
    collect_all_decls(&sf.items, &mut decls);
    let impure = collect_impure_fns(&decls);
    assert!(impure.contains("call_adv"), "EXT-GW5-104: call_adv must be impure");
    assert!(impure.contains("wrap_adv"), "EXT-GW5-104: wrap_adv must be transitively impure");
    assert_not_equiv(
        check_games(src, "G_Dead", "G_Empty"),
        "EXT-GW5-104: dead helper wrapping A.guess must NOT be eliminated",
    );
    assert_not_equiv(
        check_games(src, "G_Ord1", "G_Ord2"),
        "EXT-GW5-104: reordered helper calls wrapping A.guess must NOT equate",
    );
}

#[test]
fn ds_ext_gw5_129_lambda_body_and_dynamic_apply_are_not_unconditionally_pure() {
    let src = r#"
game G_Lam(A):
  y = ((x) => A.guess(x))(0)
  return 0

game G_Empty(A):
  return 0

game G_DynApply(f):
  y = f(0)
  return 0

game G_DynEmpty(f):
  return 0
"#;
    assert_not_equiv(
        check_games(src, "G_Lam", "G_Empty"),
        "EXT-GW5-129: immediately-invoked lambda calling A.guess must NOT be dead-eliminated",
    );
    assert_not_equiv(
        check_games(src, "G_DynApply", "G_DynEmpty"),
        "EXT-GW5-129: calling parameter callable f(0) must NOT be dead-eliminated",
    );
    // Direct unit check on CanonExpr::Call("$apply", [Var("cb"), 0])
    let dyn_stmts = vec![
        CanonStmt::Assign {
            var: "y".into(),
            rhs: CanonExpr::Call {
                callee: "$apply".into(),
                args: vec![CanonExpr::Var("cb".into()), CanonExpr::Int(0)],
            },
        },
        CanonStmt::Return(Some(CanonExpr::Int(0))),
    ];
    let canon = canonicalize_canon_stmts(&dyn_stmts);
    assert!(
        canon.iter().any(|s| matches!(s, CanonStmt::Assign { .. })),
        "EXT-GW5-129: dynamic $apply on unknown callable must NOT be dead-eliminated, got {canon:?}"
    );
}

// ============================================================================
// 9. DS:EXT-GW5-131 — Eliminate Debug-stringification catch-alls
// ============================================================================

#[test]
fn ds_ext_gw5_131_no_debug_stringification_in_match_or_expr() {
    let src = r#"
game G0:
  x <-$ Bits(1)
  a = 0
  match x:
    0:
      assert(a == 1)
    _:
      return 0:1
  return 0:1

game G1:
  x <-$ Bits(1)
  a = 1
  match x:
    0:
      assert(a == 1)
    _:
      return 0:1
  return 0:1
"#;
    assert_not_equiv(
        check_games(src, "G0", "G1"),
        "EXT-GW5-131: match arm containing assert(a == 1) must NOT lose `a` or effect via Debug format",
    );
    // Check `Expr::Map`, `Expr::Slice`, `Expr::Card`, `Expr::Prob` do not contain Debug strings.
    let sf = parse("game G(m, s): return ({m: s}, s[0:1], |s|, Pr[m])").unwrap();
    let mut decls = Vec::new();
    collect_all_decls(&sf.items, &mut decls);
    let games = collect_resolved_games(&decls);
    let lowered = lower_syntax_stmts(&games["G"].body);
    let dbg_str = format!("{lowered:?}");
    assert!(
        !dbg_str.contains("Spanned {"),
        "EXT-GW5-131: lowered Expr variants must NOT contain Debug-stringified Spanned AST, got: {dbg_str}"
    );
    // Direct check for CanonStmt::Verify inside Stmt::Match: no Debug stringification.
    let msf = parse("game M(x, a): match x:\n  0:\n    assert(a == 1)\n").unwrap();
    let mut mdecls = Vec::new();
    collect_all_decls(&msf.items, &mut mdecls);
    let mgames = collect_resolved_games(&mdecls);
    let mlowered = lower_syntax_stmts(&mgames["M"].body);
    let mstr = format!("{mlowered:?}");
    assert!(
        !mstr.contains("Verify {"),
        "EXT-GW5-131: match arm Verify must NOT be Debug-stringified, got: {mstr}"
    );
}

// ============================================================================
// 10. DS:EXT-GW5-195 — Preserve `Expr::Call.using` overrides
// ============================================================================

#[test]
fn ds_ext_gw5_195_call_using_overrides_are_preserved() {
    let src = r#"
fn fake(x: Bits(256)) -> Bits(256):
  return 0:256

game G0:
  xs = [1:256]
  ys = map(using SHA256 = fake)(xs, (x) => SHA256(x))
  return ys[0]

game G1:
  xs = [1:256]
  ys = map(xs, (x) => SHA256(x))
  return ys[0]
"#;
    assert_not_equiv(
        check_games(src, "G0", "G1"),
        "EXT-GW5-195: map(using SHA256 = fake) must NOT equate with plain map",
    );
}

// ============================================================================
// 11. DS:EXT-GW5-196 — Exhaustive reduction oracle-call substitution
// ============================================================================

#[test]
fn ds_ext_gw5_196_reduction_oracle_subst_is_exhaustive_and_fails_closed() {
    let src = r#"
import std.assump.PRF

fn f(i: Bits(128)) -> Bits(128):
  return i

game G0:
  match 0:128:
    _: return f(1)

game G1:
  match 0:128:
    _: return f(1)

reduction R(f) for PRF:
  f(0)
  match 0:128:
    _: return f(1)

reduction R_Escape(f) for PRF:
  g = f
  return g(1)
"#;
    let sf = parse(src).unwrap();
    let mut decls = Vec::new();
    collect_all_decls(&sf.items, &mut decls);
    let impure = collect_impure_fns(&decls);
    let file_ctx = collect_file_lower_context(&decls);
    let games = collect_resolved_games(&decls);
    let mut reds = std::collections::BTreeMap::new();
    for d in &decls {
        if let TopDecl::Reduction {
            name, params, body, ..
        } = &d.node
        {
            reds.insert(name.clone(), (params.clone(), body.clone()));
        }
    }
    let (r_params, r_body) = &reds["R"];
    let res = check_reduction_hop_with_file_context(
        "PRF",
        None,
        r_params,
        r_body,
        &games["G0"].body,
        &games["G0"].params,
        &games["G0"].param_types,
        &games["G0"].group_params,
        &games["G0"].non_group_params,
        &games["G1"].body,
        &games["G1"].params,
        &games["G1"].param_types,
        &games["G1"].group_params,
        &games["G1"].non_group_params,
        &impure,
        &file_ctx,
    );
    assert!(
        !matches!(res, ReductionCheckResult::Verified { .. }),
        "EXT-GW5-196: reduction R with f(1) inside match MUST NOT falsely verify, got {res:?}"
    );

    // Also verify first-class escaping oracle param `g = f; return g(1)` fails closed!
    let (re_params, re_body) = &reds["R_Escape"];
    let res_esc = check_reduction_hop_with_file_context(
        "PRF",
        None,
        re_params,
        re_body,
        &games["G0"].body,
        &games["G0"].params,
        &games["G0"].param_types,
        &games["G0"].group_params,
        &games["G0"].non_group_params,
        &games["G1"].body,
        &games["G1"].params,
        &games["G1"].param_types,
        &games["G1"].group_params,
        &games["G1"].non_group_params,
        &impure,
        &file_ctx,
    );
    assert!(
        !matches!(res_esc, ReductionCheckResult::Verified { .. }),
        "EXT-GW5-196: escaping oracle param `g = f` must fail closed, got {res_esc:?}"
    );

    // Verify `inline_assumption_into_reduction` substitutes inside Match, For, While, Assert, Index, Map, Lambda.
    let assump_src = r#"
game Real:
  k <-$ Bits(128)
  y = F(k, x)
  return y
"#;
    let red_src = r#"
game Red:
  assert(f(1) == 0)
  for i in 0..2:
    z = f(i)
  match 0:
    _: return {f(2): f(3)}
"#;
    let asf = parse(assump_src).unwrap();
    let rsf = parse(red_src).unwrap();
    let TopDecl::Game { body: abody, .. } = &asf.items[0].node else {
        panic!("expected game")
    };
    let TopDecl::Game { body: rbody, .. } = &rsf.items[0].node else {
        panic!("expected game")
    };
    let params = vec![Param {
        name: "f".to_string(),
        ty: None,
        default: None,
        is_const: false,
        is_secparam: false,
        attrs: Vec::new(),
    }];
    let inlined = inline_assumption_into_reduction(abody, &params, rbody);
    let dbg_inlined = format!("{inlined:?}");
    assert!(
        !dbg_inlined.contains("Ident(\"f\")"),
        "EXT-GW5-196: ALL calls to `f` inside Assert/For/Match/Map must be substituted, got: {dbg_inlined}"
    );
}

// ============================================================================
// 12. DS:EXT-GW5-210 — Distribution free vars & alpha-renumbering
// ============================================================================

#[test]
fn ds_ext_gw5_210_sample_dist_free_vars_and_alpha_renumbering() {
    let src = r#"
game G1:
  a <-$ Z(17)
  b <-$ Z(a)
  return b

game G2(_v0: Z(17)):
  b <-$ Z(_v0)
  a <-$ Z(17)
  return b

game G1_Copy:
  p <-$ Z(17)
  q <-$ Z(p)
  return q
"#;
    assert_not_equiv(
        check_games(src, "G1", "G2"),
        "EXT-GW5-210: dependent sample b <-$ Z(a) must NOT collide with param-dependent b <-$ Z(_v0)",
    );
    assert_equiv(
        check_games(src, "G1", "G1_Copy"),
        "EXT-GW5-210 positive control: alpha-equivalent dependent samples must still equate",
    );
    // Also verify DeepCryptoExpr::has_free_var / subst_var respect `$zq$sym$...` inside Sample.dist.
    let s = DeepCryptoExpr::Sample(
        "b".into(),
        "$zq$sym$a".into(),
        Box::new(DeepCryptoExpr::Var("b".into())),
    );
    assert!(s.has_free_var("a"), "EXT-GW5-210: Sample.dist free var `a` must be tracked");
    let renamed = s.subst_var("a", &DeepCryptoExpr::Var("z".into()));
    assert!(
        matches!(renamed, DeepCryptoExpr::Sample(_, ref d, _) if d == "$zq$sym$z"),
        "EXT-GW5-210: subst_var must rename var inside Sample.dist, got {renamed:?}"
    );
    // Verify let-bound dependent sample is distinct from free-var sample when canon-checked.
    let _let_dep = DeepCryptoExpr::LetBind(
        "a".into(),
        Box::new(DeepCryptoExpr::Const(DeepCryptoConst::Nat(5))),
        Box::new(DeepCryptoExpr::Sample(
            "b".into(),
            "$zq$sym$a".into(),
            Box::new(DeepCryptoExpr::Var("b".into())),
        )),
    );
    // Test via check_games on Z(a) vs Z(_v0) returning (a, b):
    let src2 = r#"
game G_Let1:
  a <-$ Z(17)
  b <-$ Z(a)
  return (a, b)

game G_Let2(_v0: Z(17)):
  b <-$ Z(_v0)
  a <-$ Z(17)
  return (a, b)
"#;
    assert_not_equiv(
        check_games(src2, "G_Let1", "G_Let2"),
        "EXT-GW5-210: (a, b) with b <-$ Z(a) must NOT equate with b <-$ Z(_v0)",
    );
}

// ============================================================================
// 13. Opus:RT-5-3 — Inline verified-pure helper functions (D04 ElGamal)
// ============================================================================

#[test]
fn opus_rt_5_3_d04_pure_helper_inlining_proves_elgamal() {
    let src = r#"
algebra G : PrimeOrderGroup(secparam = lambda)

fn mask_group(msg: G, pad: G) -> G:
  return msg * pad

game Real_Help:
  a <-$ Z_q
  b <-$ Z_q
  pk = g^a
  c1 = g^b
  c2 = mask_group(m, pk^b)
  return (pk, c1, c2)

game H_Help:
  a <-$ Z_q
  b <-$ Z_q
  pk = g^a
  c1 = g^b
  c2 = m * g^(a * b)
  return (pk, c1, c2)

game Ideal_Help:
  a <-$ Z_q
  b <-$ Z_q
  c <-$ Z_q
  pk = g^a
  c1 = g^b
  c2 = m * g^c
  return (pk, c1, c2)

reduction Red_Help(ch) for DDH(G):
  (pk, c1, z) = ch
  c2 = m * z
  return (pk, c1, c2)
"#;
    let res = check_games(src, "Real_Help", "H_Help");
    assert_equiv(
        res,
        "Opus:RT-5-3: inlining pure helper mask_group(m, pk^b) must prove Real_Help == H_Help",
    );

    // Also verify D04's 3-tuple DDH reduction hop (H_Help ~> Ideal_Help using Red_Help) still verifies!
    let sf = parse(src).unwrap();
    let mut decls = Vec::new();
    collect_all_decls(&sf.items, &mut decls);
    let impure = collect_impure_fns(&decls);
    let file_ctx = collect_file_lower_context(&decls);
    let games = collect_resolved_games(&decls);
    let (r_params, r_body) = decls
        .iter()
        .find_map(|d| match &d.node {
            TopDecl::Reduction {
                name, params, body, ..
            } if name == "Red_Help" => Some((params.clone(), body.clone())),
            _ => None,
        })
        .unwrap();
    let red_res = check_reduction_hop_with_file_context(
        "DDH(G)",
        None,
        &r_params,
        &r_body,
        &games["H_Help"].body,
        &games["H_Help"].params,
        &games["H_Help"].param_types,
        &games["H_Help"].group_params,
        &games["H_Help"].non_group_params,
        &games["Ideal_Help"].body,
        &games["Ideal_Help"].params,
        &games["Ideal_Help"].param_types,
        &games["Ideal_Help"].group_params,
        &games["Ideal_Help"].non_group_params,
        &impure,
        &file_ctx,
    );
    assert!(
        matches!(red_res, ReductionCheckResult::Verified { .. }),
        "Opus:RT-5-3 / w1_27 control: 3-tuple DDH reduction hop must stay Verified, got {red_res:?}"
    );

    // Also verify impure helper (with assert) is NOT inlined away.
    let src_impure = r#"
fn checked_mask(msg, pad):
  assert(pad != 0)
  return msg * pad

game G_Impure:
  a = checked_mask(m, x)
  return 0

game G_Pure:
  a = m * x
  return 0
"#;
    assert_not_equiv(
        check_games(src_impure, "G_Impure", "G_Pure"),
        "Opus:RT-5-3 safety: impure helper containing assert must NOT be inlined as pure",
    );
}

#[test]
fn d04_module_wrapped_flattened_decls_still_inlines_pure_helper_and_rejects_homonyms() {
    let src_mod = r#"
level L3
module D04_HelperElGamal(secparam lambda = 128):
  algebra G : PrimeOrderGroup(secparam = lambda)

  fn mask_group(msg: G, pad: G) -> G:
    return msg * pad

  game Real_Help:
    a <-$ Z_q
    b <-$ Z_q
    pk = g^a
    c1 = g^b
    c2 = mask_group(m, pk^b)
    return (pk, c1, c2)

  game H_Help:
    a <-$ Z_q
    b <-$ Z_q
    pk = g^a
    c1 = g^b
    c2 = m * g^(a * b)
    return (pk, c1, c2)
"#;
    // Match `prover.rs::collect_all_decls`: push both `TopDecl::Module` and its inner decls!
    let sf = parse(src_mod).unwrap();
    let mut flattened = Vec::new();
    collect_all_decls(&sf.items, &mut flattened);
    let impure = collect_impure_fns(&flattened);
    let file_ctx = collect_file_lower_context(&flattened);
    assert!(
        file_ctx.pure_fn_defs.contains_key("mask_group"),
        "single module-scoped fn mask_group must not be double-counted as ambiguous"
    );
    let games = collect_resolved_games(&flattened);
    let mut p1 = games["Real_Help"].params.clone();
    p1.extend(impure.iter().cloned());
    let mut p2 = games["H_Help"].params.clone();
    p2.extend(impure.iter().cloned());
    let res = check_adjacent_games_equiv_with_file_context(
        &games["Real_Help"].body,
        &p1,
        &games["Real_Help"].param_types,
        &games["Real_Help"].group_params,
        &games["Real_Help"].non_group_params,
        &games["H_Help"].body,
        &p2,
        &games["H_Help"].param_types,
        &games["H_Help"].group_params,
        &games["H_Help"].non_group_params,
        &file_ctx,
    );
    assert_equiv(
        res,
        "D04 wrapped in module with flattened decls must prove Real_Help == H_Help",
    );

    // Two genuinely distinct homonymous `fn mask_group` at different spans must stay excluded.
    let src_dup = r#"
module M1:
  fn mask_group(msg, pad):
    return msg * pad
module M2:
  fn mask_group(msg, pad):
    return msg + pad
"#;
    let sf_dup = parse(src_dup).unwrap();
    let mut flat_dup = Vec::new();
    collect_all_decls(&sf_dup.items, &mut flat_dup);
    let ctx_dup = collect_file_lower_context(&flat_dup);
    assert!(
        !ctx_dup.pure_fn_defs.contains_key("mask_group"),
        "two distinct homonymous mask_group declarations must NOT be inlined"
    );
}

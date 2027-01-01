#![cfg(test)]

use proofoven_syntax::{Expr, Pattern, Stmt};
use std::collections::BTreeSet;

use super::alpha::canonicalize_canon_stmts;
use super::assump_alpha::alpha_rename_assump_stmts;
use super::binder_canon::GameEquivResult;
use super::dist_enc::{dist_enc_str, transform_dist_vars};
use super::equiv::check_adjacent_games_equiv;
use super::equiv_check::collect_game_bodies;
use super::gen_random::gen_random_canon_game;
use super::to_crypto_stmts::lower_canon_stmts_to_crypto_expr;

#[test]
fn fuzz_1200_nested_asts_up_to_depth_25_idempotent_zero_panics() {
    for i in 0..1_200u64 {
        let depth = ((i as usize) % 25) + 1;
        let raw = gen_random_canon_game(i.wrapping_mul(31) ^ 0xCAFE_BABE, depth);
        let c1 = canonicalize_canon_stmts(&raw);
        let c2 = canonicalize_canon_stmts(&c1);
        assert_eq!(
            c1, c2,
            "canonicalizer failed idempotence on seed={i}, depth={depth}"
        );
        // Also ensure lowering to DeepCryptoExpr and Lean syntax never panics.
        let ce = lower_canon_stmts_to_crypto_expr(&c1);
        let _lean = ce.to_lean();
        let _sexp = ce.to_sexp();
    }
}

#[test]
fn canonicalizer_equates_alpha_renamed_dead_assign_commuted_and_branch_norm_games() {
    let src = r#"
game G_Left:
  dead_x = 1 + 2
  a <-$ BitVec
  b <-$ ZMod
  if not false:
    c = a xor m
    return (c, b)
  else:
    return (0, 0)

game G_Right:
  y <-$ ZMod
  x <-$ BitVec
  out = m xor x
  return (out, y)
"#;
    let sf = proofoven_syntax::parse(src).expect("parse games");
    let decls: Vec<&_> = sf.items.iter().collect();
    let games = collect_game_bodies(&decls);
    let res = check_adjacent_games_equiv(games["G_Left"], games["G_Right"]);
    assert!(
        matches!(res, GameEquivResult::CanonIdentical { .. }),
        "expected CanonIdentical after alpha+dead+commute+branch canon, got {res:?}"
    );
}

#[test]
fn direct_otp_game_lowering_proves_equivalent_without_manual_sexpr() {
    let src = r#"
game Real_OTP:
  m <-$ Bits(128)
  k <-$ Bits(128)
  c = k xor m
  return c

game Ideal_OTP:
  r <-$ Bits(128)
  return r
"#;
    let sf = proofoven_syntax::parse(src).expect("parse OTP games");
    let decls: Vec<&_> = sf.items.iter().collect();
    let games = collect_game_bodies(&decls);
    let res = check_adjacent_games_equiv(games["Real_OTP"], games["Ideal_OTP"]);
    assert!(
        matches!(res, GameEquivResult::RewriteProved { .. }),
        "expected RewriteProved on lowered OTP games, got {res:?}"
    );
}

#[test]
fn rev2_alpha_rename_preserves_branch_assigned_vars_and_avoids_lambda_capture() {
    // (a) Branch-assigned `x` read after `if` must receive one consistent fresh name across branches.
    let src_branch = r#"
game G_Branch:
  b <-$ Bits(1)
  if b == 1:
    x = 1
  else:
    x = 2
  return x
"#;
    let sf = proofoven_syntax::parse(src_branch).expect("parse G_Branch");
    let decls: Vec<&_> = sf.items.iter().collect();
    let games = collect_game_bodies(&decls);
    let mut forbidden = BTreeSet::new();
    forbidden.insert("x".to_string());
    let renamed = alpha_rename_assump_stmts(games["G_Branch"], &mut forbidden);
    let (then_x, else_x, ret_x) = match (&renamed[1].node, &renamed[2].node) {
        (
            Stmt::If {
                then_branch,
                else_branch: Some(eb),
                ..
            },
            Stmt::Return(Some(ret_e)),
        ) => {
            let tx = match &then_branch[0].node {
                Stmt::Assign {
                    pattern: Pattern::Ident(s),
                    ..
                } => s.clone(),
                other => panic!("expected then assign, got {other:?}"),
            };
            let ex = match &eb[0].node {
                Stmt::Assign {
                    pattern: Pattern::Ident(s),
                    ..
                } => s.clone(),
                other => panic!("expected else assign, got {other:?}"),
            };
            let rx = match &ret_e.node {
                Expr::Ident(s) => s.clone(),
                other => panic!("expected return ident, got {other:?}"),
            };
            (tx, ex, rx)
        }
        other => panic!("unexpected renamed shape: {other:?}"),
    };
    assert_ne!(then_x, "x", "branch-assigned x must be renamed away from forbidden x");
    assert_eq!(then_x, else_x, "then and else branches must assign the same renamed var");
    assert_eq!(then_x, ret_x, "return must read the same renamed var written by both branches");

    // (b) Distribution lambda `|y| x + y` renamed `x -> y` must alpha-rename lambda binder `y`.
    let lam = format!(
        "$dist$L1_{}Badd_V{}V{}",
        dist_enc_str("y"),
        dist_enc_str("x"),
        dist_enc_str("y")
    );
    let (_free, out) = transform_dist_vars(&lam, Some(("x", "y")));
    assert_ne!(
        out,
        format!(
            "$dist$L1_{}Badd_V{}V{}",
            dist_enc_str("y"),
            dist_enc_str("y"),
            dist_enc_str("y")
        ),
        "renaming x -> y inside |y| x + y must NOT capture outer y: {out}"
    );
    assert!(
        out.starts_with("$dist$L1_r7_y__lam0_Badd_Vr1_y_Vr7_y__lam0_"),
        "expected capture-avoiding lambda alpha-rename, got {out}"
    );
}

#[test]
fn purity_treats_eff_tagged_effect_param_and_receiver_as_impure() {
    use super::canon_ir::CanonExpr;
    use super::purity::is_pure_expr_with_params;
    use std::collections::BTreeSet;

    let mut eff = BTreeSet::new();
    eff.insert("O".to_string());
    eff.insert("A".to_string());
    let call_eff = CanonExpr::Call {
        callee: "O$eff_3".to_string(),
        args: vec![],
    };
    assert!(!is_pure_expr_with_params(&call_eff, &eff));

    let method_eff = CanonExpr::Call {
        callee: "A.guess$eff_1".to_string(),
        args: vec![],
    };
    assert!(!is_pure_expr_with_params(&method_eff, &eff));

    let apply_eff = CanonExpr::Call {
        callee: "$apply$eff_0".to_string(),
        args: vec![CanonExpr::Var("fn_var".to_string()), CanonExpr::Int(1)],
    };
    assert!(!is_pure_expr_with_params(&apply_eff, &eff));

    let sample_eff = CanonExpr::Call {
        callee: "sample$eff_0".to_string(),
        args: vec![CanonExpr::Int(8)],
    };
    assert!(!is_pure_expr_with_params(&sample_eff, &eff));

    let assert_eff = CanonExpr::Call {
        callee: "assert$eff_2".to_string(),
        args: vec![CanonExpr::Bool(true)],
    };
    assert!(!is_pure_expr_with_params(&assert_eff, &eff));

    let plain_pure = CanonExpr::Call {
        callee: "add".to_string(),
        args: vec![CanonExpr::Int(1), CanonExpr::Int(2)],
    };
    assert!(is_pure_expr_with_params(&plain_pure, &eff));
}

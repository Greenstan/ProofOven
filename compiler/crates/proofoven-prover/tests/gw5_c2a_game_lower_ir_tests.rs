//! Wave C2A regression tests for typed `CanonExpr` internal nodes and observable lowering budgets:
//! - `CanonExpr::MatchArmAssign { target, value }` stays synchronized with alpha-renaming
//!   (no stale target or variable capture) and is idempotent across canonicalization passes.
//! - Mutation detection (`stmts_mutates_var` via `lower_canon_stmts_to_crypto_expr`) recognizes
//!   mutations inside `CanonExpr::StmtMatch` and `CanonExpr::MatchArmAssign`, emitting
//!   `effect_bind` instead of unsounding inlining.
//! - Branch nesting deeper than 16 levels emits `CanonExpr::BranchDepthCutoff` and sets
//!   `CanonGame::budget_exhausted == true` with `budget_reason`, failing closed in
//!   `check_adjacent_games_equiv` instead of silently reporting equivalence.

use std::collections::BTreeSet;

use proofoven_prover::game_lower::{
    canonicalize_canon_stmts, canonicalize_game_decl, check_adjacent_games_equiv,
    collect_game_bodies, lower_canon_expr_to_crypto_expr, lower_canon_stmts_to_crypto_expr,
    lower_syntax_stmts, CanonBinOp, CanonExpr, CanonGame, CanonStmt, DeepCryptoConst,
    DeepCryptoExpr, GameEquivResult,
};
use proofoven_syntax::parse;

fn contains_branch_depth_cutoff(expr: &CanonExpr) -> Option<(usize, usize)> {
    match expr {
        CanonExpr::BranchDepthCutoff { depth, captured } => Some((*depth, captured.len())),
        CanonExpr::MatchArmAssign { value, .. } => contains_branch_depth_cutoff(value),
        CanonExpr::StmtMatch { scrutinee, arms } => contains_branch_depth_cutoff(scrutinee)
            .or_else(|| arms.iter().find_map(contains_branch_depth_cutoff)),
        CanonExpr::Call { args, .. } | CanonExpr::Tuple(args) => {
            args.iter().find_map(contains_branch_depth_cutoff)
        }
        CanonExpr::Unary { expr, .. } => contains_branch_depth_cutoff(expr),
        CanonExpr::Binary { lhs, rhs, .. } => {
            contains_branch_depth_cutoff(lhs).or_else(|| contains_branch_depth_cutoff(rhs))
        }
        CanonExpr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => contains_branch_depth_cutoff(cond)
            .or_else(|| contains_branch_depth_cutoff(then_expr))
            .or_else(|| contains_branch_depth_cutoff(else_expr)),
        CanonExpr::Lambda { body, .. } => contains_branch_depth_cutoff(body),
        CanonExpr::Int(_) | CanonExpr::Bool(_) | CanonExpr::Str(_) | CanonExpr::Var(_) => None,
    }
}

fn find_branch_depth_cutoff_in_stmts(stmts: &[CanonStmt]) -> Option<(usize, usize)> {
    for s in stmts {
        let hit = match s {
            CanonStmt::Assign { rhs, .. } => contains_branch_depth_cutoff(rhs),
            CanonStmt::Sample { dist, .. } => contains_branch_depth_cutoff(dist),
            CanonStmt::Recv { source, .. } => contains_branch_depth_cutoff(source),
            CanonStmt::Return(e) => e.as_ref().and_then(contains_branch_depth_cutoff),
            CanonStmt::Verify { cond, .. } => contains_branch_depth_cutoff(cond),
            CanonStmt::Send { msg, .. } => contains_branch_depth_cutoff(msg),
            CanonStmt::EffectExpr(e) => contains_branch_depth_cutoff(e),
            CanonStmt::If {
                cond,
                then_branch,
                else_branch,
            } => contains_branch_depth_cutoff(cond)
                .or_else(|| find_branch_depth_cutoff_in_stmts(then_branch))
                .or_else(|| find_branch_depth_cutoff_in_stmts(else_branch)),
            CanonStmt::For { iter, body, .. } => contains_branch_depth_cutoff(iter)
                .or_else(|| find_branch_depth_cutoff_in_stmts(body)),
            CanonStmt::While {
                cond,
                expected_iters,
                body,
            } => contains_branch_depth_cutoff(cond)
                .or_else(|| expected_iters.as_ref().and_then(contains_branch_depth_cutoff))
                .or_else(|| find_branch_depth_cutoff_in_stmts(body)),
            CanonStmt::LoopBarrier { dep, .. } => contains_branch_depth_cutoff(dep),
        };
        if hit.is_some() {
            return hit;
        }
    }
    None
}

fn find_match_arm_assigns(expr: &CanonExpr, out: &mut Vec<(String, CanonExpr)>) {
    match expr {
        CanonExpr::MatchArmAssign { target, value } => {
            out.push((target.clone(), (**value).clone()));
            find_match_arm_assigns(value, out);
        }
        CanonExpr::StmtMatch { scrutinee, arms } => {
            find_match_arm_assigns(scrutinee, out);
            for arm in arms {
                find_match_arm_assigns(arm, out);
            }
        }
        CanonExpr::BranchDepthCutoff { captured, .. } => {
            for c in captured {
                find_match_arm_assigns(c, out);
            }
        }
        CanonExpr::Call { args, .. } | CanonExpr::Tuple(args) => {
            for a in args {
                find_match_arm_assigns(a, out);
            }
        }
        CanonExpr::Unary { expr, .. } => find_match_arm_assigns(expr, out),
        CanonExpr::Binary { lhs, rhs, .. } => {
            find_match_arm_assigns(lhs, out);
            find_match_arm_assigns(rhs, out);
        }
        CanonExpr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            find_match_arm_assigns(cond, out);
            find_match_arm_assigns(then_expr, out);
            find_match_arm_assigns(else_expr, out);
        }
        CanonExpr::Lambda { body, .. } => find_match_arm_assigns(body, out),
        CanonExpr::Int(_) | CanonExpr::Bool(_) | CanonExpr::Str(_) | CanonExpr::Var(_) => {}
    }
}

fn build_nested_if_oven_game(name: &str, depth: usize, leaf_val: i64) -> String {
    let mut s = format!("game {name}(c, x):\n");
    for d in 0..depth {
        let indent = "  ".repeat(d + 1);
        s.push_str(&format!("{indent}if c == {d}:\n"));
    }
    let leaf_indent = "  ".repeat(depth + 1);
    s.push_str(&format!("{leaf_indent}x = {leaf_val}\n"));
    s.push_str("  return x\n");
    s
}

#[test]
fn alpha_rename_keeps_match_arm_assign_target_synchronized_and_idempotent() {
    let stmts = vec![
        CanonStmt::Assign {
            var: "x".to_string(),
            rhs: CanonExpr::Int(1),
        },
        CanonStmt::Assign {
            var: "y".to_string(),
            rhs: CanonExpr::Int(2),
        },
        CanonStmt::EffectExpr(CanonExpr::StmtMatch {
            scrutinee: Box::new(CanonExpr::Var("tag".to_string())),
            arms: vec![CanonExpr::MatchArmAssign {
                target: "x".to_string(),
                value: Box::new(CanonExpr::Binary {
                    op: CanonBinOp::Add,
                    lhs: Box::new(CanonExpr::Var("x".to_string())),
                    rhs: Box::new(CanonExpr::Var("y".to_string())),
                }),
            }],
        }),
        CanonStmt::Return(Some(CanonExpr::Var("x".to_string()))),
    ];

    let c1 = canonicalize_canon_stmts(&stmts);
    let c2 = canonicalize_canon_stmts(&c1);
    assert_eq!(c1, c2, "canonicalization of StmtMatch/MatchArmAssign must be idempotent");

    let (rx, ry, ret_var, arm_target, arm_value) = match (
        &c1[0],
        &c1[1],
        &c1[2],
        &c1[3],
    ) {
        (
            CanonStmt::Assign {
                var: rx,
                rhs: CanonExpr::Int(1),
            },
            CanonStmt::Assign {
                var: ry,
                rhs: CanonExpr::Int(2),
            },
            CanonStmt::EffectExpr(CanonExpr::StmtMatch { scrutinee, arms }),
            CanonStmt::Return(Some(CanonExpr::Var(ret_var))),
        ) => {
            assert_eq!(scrutinee.as_ref(), &CanonExpr::Var("tag".to_string()));
            assert_eq!(arms.len(), 1);
            match &arms[0] {
                CanonExpr::MatchArmAssign { target, value } => (
                    rx.clone(),
                    ry.clone(),
                    ret_var.clone(),
                    target.clone(),
                    value.as_ref().clone(),
                ),
                other => panic!("expected MatchArmAssign arm, got {other:?}"),
            }
        }
        other => panic!("unexpected canonicalized statement layout: {other:?}"),
    };

    assert_ne!(rx, "x", "local binder x must be alpha-renamed");
    assert_ne!(ry, "y", "local binder y must be alpha-renamed");
    assert_ne!(rx, ry, "distinct locals must get distinct fresh names");
    assert_eq!(arm_target, rx, "MatchArmAssign.target must match renamed x");
    assert_eq!(ret_var, rx, "return must read renamed x");

    match arm_value {
        CanonExpr::Binary {
            op: CanonBinOp::Add,
            lhs,
            rhs,
        } => {
            let mut vars = BTreeSet::new();
            for side in [lhs.as_ref(), rhs.as_ref()] {
                match side {
                    CanonExpr::Var(v) => {
                        vars.insert(v.clone());
                    }
                    other => panic!("expected Var operand in MatchArmAssign value, got {other:?}"),
                }
            }
            let expected: BTreeSet<String> = [rx, ry].into_iter().collect();
            assert_eq!(vars, expected, "MatchArmAssign value must reference renamed locals");
        }
        other => panic!("expected Binary Add inside MatchArmAssign value, got {other:?}"),
    }
}

#[test]
fn alpha_rename_avoids_capturing_free_match_arm_assign_target() {
    let stmts = vec![
        CanonStmt::Assign {
            var: "a".to_string(),
            rhs: CanonExpr::Int(1),
        },
        CanonStmt::EffectExpr(CanonExpr::StmtMatch {
            scrutinee: Box::new(CanonExpr::Var("tag".to_string())),
            arms: vec![CanonExpr::MatchArmAssign {
                target: "_v0".to_string(),
                value: Box::new(CanonExpr::Var("a".to_string())),
            }],
        }),
        CanonStmt::Return(Some(CanonExpr::Var("a".to_string()))),
    ];

    let c1 = canonicalize_canon_stmts(&stmts);
    let (ra, arm_target, arm_val, ret_var) = match (&c1[0], &c1[1], &c1[2]) {
        (
            CanonStmt::Assign {
                var: ra,
                rhs: CanonExpr::Int(1),
            },
            CanonStmt::EffectExpr(CanonExpr::StmtMatch { arms, .. }),
            CanonStmt::Return(Some(CanonExpr::Var(ret_var))),
        ) => match &arms[0] {
            CanonExpr::MatchArmAssign { target, value } => (
                ra.clone(),
                target.clone(),
                value.as_ref().clone(),
                ret_var.clone(),
            ),
            other => panic!("expected MatchArmAssign, got {other:?}"),
        },
        other => panic!("unexpected canonicalized statements: {other:?}"),
    };

    assert_eq!(arm_target, "_v0", "free target _v0 must remain untouched");
    assert_ne!(
        ra, "_v0",
        "local binder a must not collide with or capture free MatchArmAssign target _v0"
    );
    assert_eq!(arm_val, CanonExpr::Var(ra.clone()));
    assert_eq!(ret_var, ra);
}

#[test]
fn parsed_match_lowers_to_typed_variants_and_keeps_target_synced() {
    let src = r#"
game MatchSync(tag):
  x = 1
  match tag:
    0:
      x = x + 2
    _:
      x = 3
  return x
"#;
    let sf = parse(src).expect("parse match game");
    let decls: Vec<&_> = sf.items.iter().collect();
    let games = collect_game_bodies(&decls);
    let lowered = lower_syntax_stmts(games["MatchSync"]);

    let has_stmt_match = lowered.iter().any(|s| {
        matches!(
            s,
            CanonStmt::EffectExpr(CanonExpr::StmtMatch { scrutinee, arms })
                if matches!(scrutinee.as_ref(), CanonExpr::Var(v) if v == "tag")
                    && arms.len() == 2
        )
    });
    assert!(
        has_stmt_match,
        "parsed Stmt::Match must lower to CanonExpr::StmtMatch, got {lowered:?}"
    );

    let mut raw_assigns = Vec::new();
    for s in &lowered {
        if let CanonStmt::EffectExpr(e) = s {
            find_match_arm_assigns(e, &mut raw_assigns);
        }
    }
    assert_eq!(raw_assigns.len(), 2, "expected 2 MatchArmAssign nodes");
    assert!(raw_assigns.iter().all(|(t, _)| t == "x"));

    let game = canonicalize_game_decl("MatchSync", games["MatchSync"]);
    assert!(!game.budget_exhausted);
    assert_eq!(game.budget_reason, None);

    let (rx, ret_var) = match (game.stmts.first(), game.stmts.last()) {
        (
            Some(CanonStmt::Assign { var: rx, .. }),
            Some(CanonStmt::Return(Some(CanonExpr::Var(ret_var)))),
        ) => (rx.clone(), ret_var.clone()),
        other => panic!("unexpected canonicalized MatchSync layout: {other:?}"),
    };
    assert_ne!(rx, "x");
    assert_eq!(ret_var, rx);

    let mut canon_assigns = Vec::new();
    for s in &game.stmts {
        if let CanonStmt::EffectExpr(e) = s {
            find_match_arm_assigns(e, &mut canon_assigns);
        }
    }
    assert_eq!(canon_assigns.len(), 2);
    assert!(
        canon_assigns.iter().all(|(t, _)| t == &rx),
        "all MatchArmAssign targets must match renamed {rx}, got {canon_assigns:?}"
    );

    let dbg = format!("{:?}", game.stmts);
    assert!(!dbg.contains("__arm_assign_"), "legacy sentinel leaked: {dbg}");
    assert!(!dbg.contains("__stmt_match"), "legacy sentinel leaked: {dbg}");
}

#[test]
fn mutation_detection_blocks_inlining_across_stmt_match_and_match_arm_assign() {
    // (a) Direct StmtMatch in continuation conservatively prevents inlining `x = 1`.
    let with_stmt_match = vec![
        CanonStmt::Assign {
            var: "x".to_string(),
            rhs: CanonExpr::Int(1),
        },
        CanonStmt::EffectExpr(CanonExpr::StmtMatch {
            scrutinee: Box::new(CanonExpr::Var("tag".to_string())),
            arms: Vec::new(),
        }),
        CanonStmt::Return(Some(CanonExpr::Var("x".to_string()))),
    ];
    let lowered_match = lower_canon_stmts_to_crypto_expr(&with_stmt_match);
    assert!(
        matches!(
            &lowered_match,
            DeepCryptoExpr::App(head, args)
                if head == "effect_bind"
                    && matches!(args.first(), Some(DeepCryptoExpr::Var(v)) if v == "x")
        ),
        "StmtMatch must prevent inlining x via effect_bind, got {lowered_match:?}"
    );

    // (b) Standalone MatchArmAssign targeting `x` prevents inlining `x = 1`.
    let with_arm_assign_x = vec![
        CanonStmt::Assign {
            var: "x".to_string(),
            rhs: CanonExpr::Int(1),
        },
        CanonStmt::EffectExpr(CanonExpr::MatchArmAssign {
            target: "x".to_string(),
            value: Box::new(CanonExpr::Int(2)),
        }),
        CanonStmt::Return(Some(CanonExpr::Var("x".to_string()))),
    ];
    let lowered_arm_x = lower_canon_stmts_to_crypto_expr(&with_arm_assign_x);
    assert!(
        matches!(
            &lowered_arm_x,
            DeepCryptoExpr::App(head, args)
                if head == "effect_bind"
                    && matches!(args.first(), Some(DeepCryptoExpr::Var(v)) if v == "x")
        ),
        "MatchArmAssign targeting x must emit effect_bind for x, got {lowered_arm_x:?}"
    );

    // (c) MatchArmAssign targeting `x` nested inside an `If` branch still blocks inlining `x = 1`.
    let with_nested_arm_assign = vec![
        CanonStmt::Assign {
            var: "x".to_string(),
            rhs: CanonExpr::Int(1),
        },
        CanonStmt::If {
            cond: CanonExpr::Var("flag".to_string()),
            then_branch: vec![CanonStmt::EffectExpr(CanonExpr::MatchArmAssign {
                target: "x".to_string(),
                value: Box::new(CanonExpr::Int(9)),
            })],
            else_branch: Vec::new(),
        },
        CanonStmt::Return(Some(CanonExpr::Var("x".to_string()))),
    ];
    let lowered_nested = lower_canon_stmts_to_crypto_expr(&with_nested_arm_assign);
    assert!(
        matches!(
            &lowered_nested,
            DeepCryptoExpr::App(head, args)
                if head == "effect_bind"
                    && matches!(args.first(), Some(DeepCryptoExpr::Var(v)) if v == "x")
        ),
        "nested MatchArmAssign targeting x must emit effect_bind for x, got {lowered_nested:?}"
    );

    // (d) MatchArmAssign targeting unrelated `y` does NOT falsely mark `x` as mutated.
    let with_arm_assign_y = vec![
        CanonStmt::Assign {
            var: "x".to_string(),
            rhs: CanonExpr::Int(1),
        },
        CanonStmt::EffectExpr(CanonExpr::MatchArmAssign {
            target: "y".to_string(),
            value: Box::new(CanonExpr::Int(2)),
        }),
        CanonStmt::Return(Some(CanonExpr::Var("x".to_string()))),
    ];
    let lowered_arm_y = lower_canon_stmts_to_crypto_expr(&with_arm_assign_y);
    assert!(
        matches!(
            &lowered_arm_y,
            DeepCryptoExpr::App(head, args)
                if head == "seq"
                    && matches!(args.get(1), Some(DeepCryptoExpr::Const(DeepCryptoConst::One)))
        ),
        "MatchArmAssign targeting y must allow x = 1 to inline to 1, got {lowered_arm_y:?}"
    );

    // (e) End-to-end equivalence check: match arm mutating x must NOT equate `return x` with `return 1`.
    let src = r#"
game G_Mut(tag):
  x = 1
  match tag:
    0:
      x = 2
    _:
      x = 1
  return x

game G_Const(tag):
  x = 1
  match tag:
    0:
      x = 2
    _:
      x = 1
  return 1
"#;
    let sf = parse(src).expect("parse mutation games");
    let decls: Vec<&_> = sf.items.iter().collect();
    let games = collect_game_bodies(&decls);
    let res = check_adjacent_games_equiv(games["G_Mut"], games["G_Const"]);
    assert!(
        matches!(res, GameEquivResult::NotEquivalent { .. }),
        "match-arm mutation of x must prevent equating return x with return 1, got {res:?}"
    );
}

#[test]
fn deep_nested_if_branches_emit_branch_depth_cutoff_and_set_budget_exhausted() {
    let deep_src = build_nested_if_oven_game("Deep18", 18, 42);
    let sf = parse(&deep_src).expect("parse 18-level nested if game");
    let decls: Vec<&_> = sf.items.iter().collect();
    let games = collect_game_bodies(&decls);

    let game: CanonGame = canonicalize_game_decl("Deep18", games["Deep18"]);
    assert!(
        game.budget_exhausted,
        "18 nested if branches must set CanonGame::budget_exhausted = true"
    );
    assert_eq!(
        game.budget_reason.as_deref(),
        Some("branch nesting depth cutoff (16)"),
        "unexpected budget_reason: {:?}",
        game.budget_reason
    );

    let cutoff = find_branch_depth_cutoff_in_stmts(&game.stmts);
    assert_eq!(
        cutoff,
        Some((16, 4)),
        "expected BranchDepthCutoff {{ depth: 16, captured: len 4 }} in {:?}",
        game.stmts
    );

    // Canonicalizing the already-truncated AST must remain idempotent.
    let recanon = canonicalize_canon_stmts(&game.stmts);
    assert_eq!(recanon, game.stmts, "BranchDepthCutoff AST must be idempotent");

    // Two games hitting the cutoff (even identical ones) MUST fail closed as NotEquivalent.
    let eq_res = check_adjacent_games_equiv(games["Deep18"], games["Deep18"]);
    match eq_res {
        GameEquivResult::NotEquivalent {
            unchecked_reason, ..
        } => {
            assert_eq!(
                unchecked_reason.as_deref(),
                Some("branch nesting depth cutoff (16)"),
                "unchecked_reason must report branch nesting depth cutoff"
            );
        }
        other => panic!(
            "games hitting BranchDepthCutoff must fail closed as NotEquivalent, got {other:?}"
        ),
    }

    // Shallow game must keep budget_exhausted == false and budget_reason == None.
    let shallow_src = build_nested_if_oven_game("Shallow3", 3, 42);
    let ssf = parse(&shallow_src).expect("parse shallow nested if game");
    let sdecls: Vec<&_> = ssf.items.iter().collect();
    let sgames = collect_game_bodies(&sdecls);
    let shallow_game = canonicalize_game_decl("Shallow3", sgames["Shallow3"]);
    assert!(!shallow_game.budget_exhausted);
    assert_eq!(shallow_game.budget_reason, None);
    assert_eq!(find_branch_depth_cutoff_in_stmts(&shallow_game.stmts), None);
}

#[test]
fn typed_variants_lower_to_non_colliding_deep_crypto_sexp() {
    let arm = CanonExpr::MatchArmAssign {
        target: "k".to_string(),
        value: Box::new(CanonExpr::Int(7)),
    };
    let sm = CanonExpr::StmtMatch {
        scrutinee: Box::new(CanonExpr::Var("s".to_string())),
        arms: vec![arm.clone()],
    };
    let cut = CanonExpr::BranchDepthCutoff {
        depth: 16,
        captured: vec![CanonExpr::Var("c".to_string())],
    };

    let d_arm = lower_canon_expr_to_crypto_expr(&arm);
    let d_sm = lower_canon_expr_to_crypto_expr(&sm);
    let d_cut = lower_canon_expr_to_crypto_expr(&cut);

    assert!(matches!(d_arm, DeepCryptoExpr::App(ref h, ref args) if h == "$arm_assign$" && args.len() == 2));
    assert!(matches!(d_sm, DeepCryptoExpr::App(ref h, ref args) if h == "$stmt_match$" && args.len() == 2));
    assert!(matches!(d_cut, DeepCryptoExpr::App(ref h, ref args) if h == "$branch_depth_cutoff_16$" && args.len() == 1));

    assert!(d_arm.to_sexp().contains("$arm_assign$"));
    assert!(d_sm.to_sexp().contains("$stmt_match$"));
    assert!(d_cut.to_sexp().contains("$branch_depth_cutoff_16$"));
}

#[test]
fn loops_emit_typed_loop_barrier_and_stay_idempotent() {
    // 1. `for` loop mutating both loop index `i` and outer accumulator `acc`.
    let for_src = r#"
game ForBarrier(n):
  i = 0
  acc = 0
  for i in 0..n:
    acc = acc + i
  return (i, acc)
"#;
    let sf = parse(for_src).expect("parse for barrier game");
    let decls: Vec<&_> = sf.items.iter().collect();
    let games = collect_game_bodies(&decls);
    let game = canonicalize_game_decl("ForBarrier", games["ForBarrier"]);
    assert!(!game.budget_exhausted);

    let barriers: Vec<(String, String, bool)> = game
        .stmts
        .iter()
        .filter_map(|s| match s {
            CanonStmt::LoopBarrier {
                var,
                prev_var,
                indexed,
                ..
            } => Some((var.clone(), prev_var.clone(), *indexed)),
            _ => None,
        })
        .collect();
    assert_eq!(
        barriers.len(),
        2,
        "expected indexed and outer LoopBarrier nodes after for loop, got {:?}",
        game.stmts
    );
    assert!(
        barriers.iter().any(|(_, _, indexed)| *indexed),
        "expected indexed LoopBarrier for mutated loop var, got {barriers:?}"
    );
    assert!(
        barriers.iter().any(|(_, _, indexed)| !*indexed),
        "expected non-indexed LoopBarrier for mutated outer var, got {barriers:?}"
    );
    assert!(
        barriers.iter().all(|(var, prev, _)| var != prev),
        "alpha-renaming must bind each LoopBarrier to a fresh var distinct from prev_var: {barriers:?}"
    );

    let recanon = canonicalize_canon_stmts(&game.stmts);
    assert_eq!(recanon, game.stmts, "ForBarrier canonicalization must be idempotent");

    let dbg = format!("{:?}", game.stmts);
    let sexp = game.crypto_expr.to_sexp();
    for legacy in ["__loop_mut", "$loop_idx_mut"] {
        assert!(!dbg.contains(legacy), "legacy barrier leaked into CanonStmt: {dbg}");
        assert!(!sexp.contains(legacy), "legacy barrier leaked into CryptoExpr sexp: {sexp}");
    }
    assert!(
        sexp.contains("$loop_barrier$") && sexp.contains("$loop_idx_barrier$"),
        "expected typed loop barrier heads in lowered sexp, got {sexp}"
    );

    // 2. `while` loop mutating outer variable emits non-indexed LoopBarrier and stays idempotent.
    let while_stmts = vec![
        CanonStmt::Assign {
            var: "x".to_string(),
            rhs: CanonExpr::Int(0),
        },
        CanonStmt::While {
            cond: CanonExpr::Var("flag".to_string()),
            expected_iters: None,
            body: vec![CanonStmt::Assign {
                var: "x".to_string(),
                rhs: CanonExpr::Int(1),
            }],
        },
        CanonStmt::Return(Some(CanonExpr::Var("x".to_string()))),
    ];
    let w1 = canonicalize_canon_stmts(&while_stmts);
    let w2 = canonicalize_canon_stmts(&w1);
    assert_eq!(w1, w2, "while LoopBarrier canonicalization must be idempotent");
    let w_barriers = w1
        .iter()
        .filter(|s| matches!(s, CanonStmt::LoopBarrier { indexed: false, .. }))
        .count();
    assert_eq!(w_barriers, 1, "expected 1 non-indexed LoopBarrier after while, got {w1:?}");
    let w_sexp = lower_canon_stmts_to_crypto_expr(&w1).to_sexp();
    assert!(w_sexp.contains("$loop_barrier$"), "expected $loop_barrier$ in {w_sexp}");

    // 3. Hand-constructed LoopBarrier must NOT be duplicated by canonicalize_canon_stmts.
    let pre_barrier = vec![
        CanonStmt::For {
            var: "k".to_string(),
            iter: CanonExpr::Var("n".to_string()),
            body: vec![CanonStmt::Assign {
                var: "y".to_string(),
                rhs: CanonExpr::Var("k".to_string()),
            }],
        },
        CanonStmt::LoopBarrier {
            var: "y".to_string(),
            prev_var: "y".to_string(),
            indexed: false,
            dep: CanonExpr::Var("n".to_string()),
        },
        CanonStmt::Return(Some(CanonExpr::Var("y".to_string()))),
    ];
    let pb = canonicalize_canon_stmts(&pre_barrier);
    let pb_count = pb
        .iter()
        .filter(|s| matches!(s, CanonStmt::LoopBarrier { .. }))
        .count();
    assert_eq!(pb_count, 1, "existing LoopBarrier must prevent duplicate emission, got {pb:?}");
}

#[test]
fn impure_loop_cond_and_iter_with_match_arm_assign_converge_without_barrier_blowup() {
    let while_impure = vec![
        CanonStmt::Assign {
            var: "x".to_string(),
            rhs: CanonExpr::Int(0),
        },
        CanonStmt::While {
            cond: CanonExpr::Call {
                callee: "oracle.query".to_string(),
                args: Vec::new(),
            },
            expected_iters: None,
            body: vec![CanonStmt::EffectExpr(CanonExpr::StmtMatch {
                scrutinee: Box::new(CanonExpr::Var("flag".to_string())),
                arms: vec![CanonExpr::MatchArmAssign {
                    target: "x".to_string(),
                    value: Box::new(CanonExpr::Int(1)),
                }],
            })],
        },
        CanonStmt::Return(Some(CanonExpr::Var("x".to_string()))),
    ];
    let w1 = canonicalize_canon_stmts(&while_impure);
    let w2 = canonicalize_canon_stmts(&w1);
    assert_eq!(w1, w2, "impure while + MatchArmAssign must be idempotent");
    let w_barriers = w1
        .iter()
        .filter(|s| matches!(s, CanonStmt::LoopBarrier { .. }))
        .count();
    assert_eq!(w_barriers, 1, "must not duplicate LoopBarrier on impure while, got {w1:?}");
    let w_while_idx = w1
        .iter()
        .position(|s| matches!(s, CanonStmt::While { .. }))
        .expect("while present");
    assert!(
        matches!(w1.get(w_while_idx + 1), Some(CanonStmt::LoopBarrier { .. })),
        "LoopBarrier must stay contiguous right after While, got {w1:?}"
    );

    let for_impure = vec![
        CanonStmt::Assign {
            var: "x".to_string(),
            rhs: CanonExpr::Int(0),
        },
        CanonStmt::For {
            var: "i".to_string(),
            iter: CanonExpr::Call {
                callee: "oracle.bound".to_string(),
                args: Vec::new(),
            },
            body: vec![CanonStmt::EffectExpr(CanonExpr::StmtMatch {
                scrutinee: Box::new(CanonExpr::Var("flag".to_string())),
                arms: vec![CanonExpr::MatchArmAssign {
                    target: "x".to_string(),
                    value: Box::new(CanonExpr::Int(1)),
                }],
            })],
        },
        CanonStmt::Return(Some(CanonExpr::Var("x".to_string()))),
    ];
    let f1 = canonicalize_canon_stmts(&for_impure);
    let f2 = canonicalize_canon_stmts(&f1);
    assert_eq!(f1, f2, "impure for + MatchArmAssign must be idempotent");
    let f_barriers = f1
        .iter()
        .filter(|s| matches!(s, CanonStmt::LoopBarrier { indexed: false, .. }))
        .count();
    assert_eq!(f_barriers, 1, "must not duplicate outer LoopBarrier on impure for, got {f1:?}");
}

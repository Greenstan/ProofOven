//! KI-01 (spec 16 §J.1): games that differ only in generated binder names must be
//! equivalent, and the canonical renumbering must not make different games equal.
//!
//! Binders are numbered before pure assignments are inlined, so a game with one extra
//! inlined assignment used to keep an `effect_bind` binder numbered one higher (`_v2`
//! against `_v1`) and was reported as a mismatch (a false 🔥 BURNT).

use proofoven_prover::game_lower::{check_adjacent_games_equiv, collect_game_bodies, GameEquivResult};

const SRC: &str = r#"
level L3
game WithInlinedAssign:
  a <-$ Z_q
  u = a + 1
  y <- A.guess(u)
  return y

game Direct:
  a <-$ Z_q
  y <- A.guess(a + 1)
  return y

game ReturnsSample:
  a <-$ Z_q
  y <- A.guess(a + 1)
  return a

game OtherArgument:
  a <-$ Z_q
  y <- A.guess(a + 2)
  return y
"#;

fn equivalent(r: &GameEquivResult) -> bool {
    matches!(
        r,
        GameEquivResult::CanonIdentical { .. } | GameEquivResult::RewriteProved { .. }
    )
}

#[test]
fn ki01_games_differing_only_in_generated_binder_numbers_are_equivalent() {
    let sf = proofoven_syntax::parse(SRC).expect("parse games");
    let decls: Vec<&_> = sf.items.iter().collect();
    let games = collect_game_bodies(&decls);
    for (a, b) in [("WithInlinedAssign", "Direct"), ("Direct", "WithInlinedAssign")] {
        let r = check_adjacent_games_equiv(games[a], games[b]);
        assert!(equivalent(&r), "{a} ~ {b} must be equivalent (alpha-renaming only), got {r:?}");
    }
}

#[test]
fn ki01_canonical_binders_do_not_equate_different_games() {
    let sf = proofoven_syntax::parse(SRC).expect("parse games");
    let decls: Vec<&_> = sf.items.iter().collect();
    let games = collect_game_bodies(&decls);
    for (a, b) in [
        ("Direct", "ReturnsSample"),
        ("WithInlinedAssign", "ReturnsSample"),
        ("Direct", "OtherArgument"),
    ] {
        let r = check_adjacent_games_equiv(games[a], games[b]);
        assert!(!equivalent(&r), "{a} and {b} differ and must not be proved equivalent, got {r:?}");
    }
}

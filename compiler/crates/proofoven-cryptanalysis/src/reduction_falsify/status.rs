use proofoven_syntax::Span;
use std::collections::BTreeMap;

use super::game_collect::FiniteGameDef;
use super::game_eval::eval_game_stmts;
use super::rat::BigRat;
use crate::witness::AttackWitness;

/// Reason finite-domain exact TVD evaluation was skipped for a game pair (`Opus:RT-4-3`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FiniteGameSkipReason {
    /// One or both games declare formal parameters (e.g. `game Real(m: Z_7)`).
    ParameterizedGame {
        left_game: String,
        right_game: String,
        left_params: Vec<String>,
        right_params: Vec<String>,
    },
    /// One or both games use `base` / `with:` patches not expanded before evaluation.
    PatchedOrDerivedGame {
        left_game: String,
        right_game: String,
    },
    /// One or both games exceeded finite-domain bounds or used unsupported constructs.
    UnmodeledDomain {
        left_game: String,
        right_game: String,
    },
}

/// Record of a theorem whose finite-domain exact TVD falsification was skipped (`Opus:RT-4-3`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SkippedFiniteGameCheck {
    pub theorem_name: String,
    pub span: Span,
    pub reason: FiniteGameSkipReason,
}

impl SkippedFiniteGameCheck {
    pub fn is_parameterized(&self) -> bool {
        matches!(self.reason, FiniteGameSkipReason::ParameterizedGame { .. })
    }

    pub fn format_skip_reason(&self) -> String {
        match &self.reason {
            FiniteGameSkipReason::ParameterizedGame {
                left_game,
                right_game,
                left_params,
                right_params,
            } => {
                let mut parts = Vec::new();
                if !left_params.is_empty() {
                    parts.push(format!("{left_game}({})", left_params.join(", ")));
                }
                if !right_params.is_empty() {
                    parts.push(format!("{right_game}({})", right_params.join(", ")));
                }
                format!(
                    "finite-domain TVD check skipped (unverified): parameterized game(s) {}",
                    parts.join(", ")
                )
            }
            FiniteGameSkipReason::PatchedOrDerivedGame {
                left_game,
                right_game,
            } => format!(
                "finite-domain TVD check skipped (unverified): patched/derived game pair `{left_game}` vs `{right_game}`"
            ),
            FiniteGameSkipReason::UnmodeledDomain {
                left_game,
                right_game,
            } => format!(
                "finite-domain TVD check skipped (unverified): unmodeled or unbounded domain in `{left_game}` vs `{right_game}`"
            ),
        }
    }
}

/// Detailed result of finite-domain & bound-loss reduction falsification (`Opus:RT-4-3`).
#[derive(Debug, Clone)]
pub struct ReductionFalsifyReport {
    pub witnesses: Vec<AttackWitness>,
    pub skipped_games: Vec<SkippedFiniteGameCheck>,
}

pub(super) enum GameDistOutcome {
    Evaluated(Vec<(String, String, BigRat)>),
    SkippedParameterized(Vec<String>),
    SkippedPatched,
    SkippedUnmodeled,
}

pub(super) fn eval_finite_game_dist_status(game: &FiniteGameDef<'_>) -> GameDistOutcome {
    if !game.params.is_empty() {
        return GameDistOutcome::SkippedParameterized(
            game.params.iter().map(|p| p.name.clone()).collect(),
        );
    }
    if game.has_base_or_patches {
        return GameDistOutcome::SkippedPatched;
    }
    let mut out = BTreeMap::new();
    let mut steps = 0usize;
    let mut branches = 1usize;
    if eval_game_stmts(
        game.body,
        BTreeMap::new(),
        BigRat::one(),
        &mut steps,
        &mut branches,
        &mut out,
    )
    .is_none()
        || out.is_empty()
    {
        return GameDistOutcome::SkippedUnmodeled;
    }
    // Sanity check: total probability mass must equal 1.
    let mut total = BigRat::zero();
    for p in out.values() {
        total = total.add(p);
    }
    if total != BigRat::one() {
        return GameDistOutcome::SkippedUnmodeled;
    }
    GameDistOutcome::Evaluated(
        out.into_iter()
            .map(|(k, v)| (k.canonical_key(), k.label(), v))
            .collect(),
    )
}


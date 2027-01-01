//! Deep-embedded cryptographic game IR (`GameIr`, `GameStmt`, `Domain`),
//! verified pRHL program-equivalence step replayer (`PrhlStep`, `apply_prhl_step`,
//! `replay_prhl_steps`), oracle inlining with private-state isolation
//! (`inline_oracle_at`, `inline_all_oracle_calls`), and structural identical-until-bad
//! verification (`is_identical_until_bad`), mirroring `ProofOven.Kernel.GameIr` 1-to-1.

mod inline;
mod kp_provenance;
mod limits;
mod replay;
mod subst;
mod types;
mod until_bad;
mod vars;

pub use inline::{callee_is_closed, inline_all_oracle_calls, inline_oracle_at};
pub use kp_provenance::contains_kp_tag;
pub use limits::validate_game_limits;
pub use replay::{apply_prhl_step, replay_prhl_steps};
pub use subst::{rename_var_in_game, subst_var_in_stmts};
pub use types::{Domain, GameIr, GameStmt, PrhlStep, MAX_LOOP_UNROLL, MAX_POW2_BITS};
pub use until_bad::is_identical_until_bad;
pub use vars::{expr_free_vars, game_all_vars, stmt_reads, stmt_writes, stmts_reads, stmts_writes};

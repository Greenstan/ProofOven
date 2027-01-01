//! Pillar 6.1a — Direct `.oven` Game AST Canonicalizer & Semantic Lowering into
//! deep-embedded `CryptoExpr` AST nodes and Lean 4 `StatePkg` / `PRHL` proof obligations.
//!
//! ProofFrog-style adjacent-game canonicalization:
//! 1. Capture-avoiding alpha-renaming of local binders (`Assign`, `Sample`, `For`, `Recv`, `Lambda`)
//! 2. Dead pure local assignment elimination
//! 3. Independent-statement commuting (disjoint pure `Assign` / `Sample` statements)
//! 4. Branch normalization (`if true`, `if false`, `if !c`, identical-branch collapse, boolean simplification)
//!
//! Fixed-point canonicalization guarantees strict idempotence: `canon(canon(G)) == canon(G)`.

mod deep_crypto;
mod sexp;
mod canon_ir;
mod lower_expr;
mod lower_patterns;
mod lower_stmt;
mod impure_fns;
mod file_context;
mod inline_pure;
mod purity;
mod liveness;
mod alpha;
mod loops;
mod lift_impure;
mod to_crypto_expr;
mod mutation_check;
mod to_crypto_stmts;
mod to_crypto_loop;
mod dist_enc;
mod lean_emit;
mod binder_canon;
mod equiv;
mod equiv_check;
mod resolve_games;
mod game_patches;
mod assumptions;
mod syntax_subst;
mod assump_alpha;
mod rewrite_oracle_stmts;
mod rewrite_oracle_expr;
mod oracle_args_expr;
mod oracle_args_stmts;
mod free_ident;
mod inline_reduction;
mod reduction_hop;
mod gen_random;

#[cfg(test)]
mod tests;

pub use deep_crypto::{DeepCryptoBinOp, DeepCryptoConst, DeepCryptoExpr, DeepCryptoUnOp};
pub use canon_ir::{CanonBinOp, CanonExpr, CanonGame, CanonStmt, CanonUnaryOp};
pub use lower_expr::lower_syntax_expr;
pub use lower_stmt::lower_syntax_stmts;
pub use impure_fns::collect_impure_fns;
pub use file_context::{FileLowerContext, PureFnDef, collect_file_lower_context};
pub use purity::normalize_canon_expr;
pub use alpha::canonicalize_canon_stmts;
pub use lift_impure::{canonicalize_canon_stmts_with_params, canonicalize_game_decl, canonicalize_game_stmts, canonicalize_game_stmts_with_params};
pub use to_crypto_expr::lower_canon_expr_to_crypto_expr;
pub use to_crypto_stmts::{lower_canon_stmts_to_crypto_expr, lower_canon_stmts_to_crypto_expr_with_params};
pub use lean_emit::{lower_adjacent_games_to_lean_prhl, lower_game_to_crypto_expr, lower_game_to_lean_state_pkg};
pub use binder_canon::GameEquivResult;
pub use equiv::{check_adjacent_games_equiv, check_adjacent_games_equiv_with_context, check_adjacent_games_equiv_with_group_context, check_adjacent_games_equiv_with_params};
pub use equiv_check::{check_adjacent_games_equiv_with_file_context, collect_game_bodies};
pub use resolve_games::{ResolvedGame, expr_eq_ignore_span, extract_param_group_vars, extract_param_non_group_vars, extract_param_types, replace_expr_in_expr, replace_expr_in_stmts};
pub use game_patches::{apply_game_patches, apply_game_patches_checked, collect_resolved_games, resolve_local_game};
pub use assumptions::{builtin_assumption_games, extract_assumption_games};
pub use oracle_args_expr::inline_assumption_into_reduction;
pub use reduction_hop::{ReductionCheckResult, check_reduction_hop, check_reduction_hop_with_context, check_reduction_hop_with_file_context};
pub use gen_random::gen_random_canon_game;

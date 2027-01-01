#![forbid(unsafe_code)]

pub mod bound_algebra;
mod assumption_resolve;
pub mod keyspace;
pub mod cegis;
pub mod estimator;
pub mod game_lower;
pub mod infoflow;
pub mod mutants;
pub mod notions_lib;
pub mod prover;
pub mod recurrence;
pub mod types;
pub mod verdict_status;

pub use bound_algebra::{
    parse_bound_ast, parse_bound_ast_lower, parse_bound_str, AdvKey, BoundExpr, BoundMismatch,
    StatTerm, SymCoeff,
};
pub use cegis::{synthesize_simulator, CegisResult, SimTemplate};
pub use estimator::{
    assumption_game_min_key_bits, curve_order_bits, estimate_gnfs, estimate_mlwe_core_svp,
    estimate_pollard_rho, estimate_sis_core_svp, estimate_symmetric, estimate_theorem,
    estimate_theorem_with_issues, is_shor_broken_assumption, EstimatorIssue, RefineProfile,
};
pub use game_lower::{
    builtin_assumption_games, canonicalize_canon_stmts, canonicalize_game_decl,
    canonicalize_game_stmts, check_adjacent_games_equiv, check_reduction_hop,
    check_reduction_hop_with_context,
    extract_assumption_games, inline_assumption_into_reduction, lower_adjacent_games_to_lean_prhl,
    lower_game_to_crypto_expr, lower_game_to_lean_state_pkg, CanonBinOp, CanonExpr, CanonGame,
    CanonStmt, CanonUnaryOp, DeepCryptoBinOp, DeepCryptoConst, DeepCryptoExpr, DeepCryptoUnOp,
    GameEquivResult, ReductionCheckResult,
};
pub use infoflow::{check_infoflow, InfoFlowFinding, InfoFlowReport, Label};
pub use mutants::{soundness_mutant_suite, MutantSpec};
pub use notions_lib::{
    lookup_std_assumption, lookup_std_notion, notions_for_scheme_kind, parse_std_assumption,
    parse_std_notion, StdAssumptionSpec, StdNotionSpec, STD_ASSUMPTIONS_V1, STD_NOTIONS_V1,
};
pub use prover::{STD_ASSUMP_DDH_SRC, STD_NOTION_IND_CPA_SRC};
pub use recurrence::{parse_and_solve, solve_master, solve_simple, MasterRecurrence, MasterSolution};
pub use types::*;
pub use verdict_status::EstimateStatus;

use proofoven_ir::TypedIr;

/// Prove all theorems and lemmas in a `TypedIr` using `proofoven-rewrite`, bound algebra, and concrete estimators.
pub fn prove_ir(ir: &TypedIr, cfg: &ProverConfig) -> ProverReport {
    prover::prove_ir(ir, cfg)
}

/// Estimate concrete classical/quantum bit-security & tightness for a `TypedIr`.
pub fn estimate_ir(ir: &TypedIr, cfg: &ProverConfig) -> Vec<ComplexityEstimate> {
    prover::estimate_ir(ir, cfg)
}

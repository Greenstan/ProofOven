use crate::types::ReductionEndpointTraceIR;
use proofoven_syntax::{Param, Spanned, Stmt};
use std::collections::{BTreeMap, BTreeSet};

use super::assumptions::builtin_assumption_game_variants;
use super::binder_canon::GameEquivResult;
use super::equiv::check_adjacent_games_canon_identical_only;
use super::equiv_check::check_adjacent_games_equiv_with_file_context;
use super::file_context::FileLowerContext;
use super::inline_reduction::inline_assumption_into_reduction_variants_checked;

/// Outcome of two-endpoint reduction verification (`from_game == Red(Assump.Real)` and
/// `Red(Assump.Ideal) == to_game`, or the symmetric reversed orientation).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReductionCheckResult {
    Verified {
        real_trace: ReductionEndpointTraceIR,
        ideal_trace: ReductionEndpointTraceIR,
        swapped: bool,
    },
    Mismatch {
        endpoint: &'static str,
        detail: String,
    },
    UnsupportedAssumption {
        assumption: String,
    },
}

pub(super) fn equiv_result_to_endpoint_trace(res: GameEquivResult) -> Result<ReductionEndpointTraceIR, String> {
    match res {
        GameEquivResult::CanonIdentical { lhs_expr, rhs_expr } => Ok(ReductionEndpointTraceIR {
            lhs: lhs_expr,
            rhs: rhs_expr,
            steps: Vec::new(),
            used_rules: vec!["rw_game_alpha_rename".to_string()],
            replayed_valid: true,
            reversed: false,
        }),
        GameEquivResult::RewriteProved {
            lhs_expr,
            rhs_expr,
            trace,
        } => Ok(ReductionEndpointTraceIR {
            lhs: lhs_expr,
            rhs: rhs_expr,
            steps: trace.steps,
            used_rules: trace.used_rules,
            replayed_valid: trace.replayed_valid,
            reversed: trace.reversed,
        }),
        GameEquivResult::NotEquivalent {
            lhs_expr,
            rhs_expr,
            reason,
            ..
        } => Err(format!(
            "lhs `{}` != rhs `{}` ({reason})",
            lhs_expr.to_sexp(),
            rhs_expr.to_sexp()
        )),
    }
}

/// Verify a `reduction` hop by inlining both `Assump.Real` and `Assump.Ideal` into `red_body`
/// and proving semantic equivalence at both endpoints (`from_game == inst_real` and
/// `inst_ideal == to_game`, or reversed orientation `from_game == inst_ideal` and
/// `inst_real == to_game`).
pub fn check_reduction_hop(
    assump_name: &str,
    user_assump_games: Option<(&[Spanned<Stmt>], &[Spanned<Stmt>])>,
    red_params: &[Param],
    red_body: &[Spanned<Stmt>],
    from_game: &[Spanned<Stmt>],
    to_game: &[Spanned<Stmt>],
) -> ReductionCheckResult {
    let empty_params: &[String] = &[];
    let empty_types = BTreeMap::new();
    let empty_impure = BTreeSet::new();
    check_reduction_hop_with_context(
        assump_name,
        user_assump_games,
        red_params,
        red_body,
        from_game,
        empty_params,
        &empty_types,
        to_game,
        empty_params,
        &empty_types,
        &empty_impure,
    )
}

/// Full context-aware reduction hop verifier (`W1-P2-25`): passes module `impure_fns` AND
/// game `params`/`param_types` into all reduction endpoint equivalence checks so impure
/// functions (e.g. `coin() xor coin()`) never self-cancel inside reduction endpoints.
#[allow(clippy::too_many_arguments)]
pub fn check_reduction_hop_with_context(
    assump_name: &str,
    user_assump_games: Option<(&[Spanned<Stmt>], &[Spanned<Stmt>])>,
    red_params: &[Param],
    red_body: &[Spanned<Stmt>],
    from_game: &[Spanned<Stmt>],
    from_params: &[String],
    from_types: &BTreeMap<String, String>,
    to_game: &[Spanned<Stmt>],
    to_params: &[String],
    to_types: &BTreeMap<String, String>,
    impure_fns: &BTreeSet<String>,
) -> ReductionCheckResult {
    let empty_groups = BTreeSet::new();
    let from_non_groups: BTreeSet<String> = from_params.iter().cloned().collect();
    let to_non_groups: BTreeSet<String> = to_params.iter().cloned().collect();
    let default_ctx = FileLowerContext::default();
    check_reduction_hop_with_file_context(
        assump_name,
        user_assump_games,
        red_params,
        red_body,
        from_game,
        from_params,
        from_types,
        &empty_groups,
        &from_non_groups,
        to_game,
        to_params,
        to_types,
        &empty_groups,
        &to_non_groups,
        impure_fns,
        &default_ctx,
    )
}

/// Full file-aware reduction hop verifier (`W1-P2-25`, `RT-GW1-6`, `RT-GW1-7`): passes module
/// `impure_fns`, positive/negative group param typing, and file-level `FileLowerContext` into all
/// reduction endpoint equivalence checks.
#[allow(clippy::too_many_arguments)]
pub fn check_reduction_hop_with_file_context(
    assump_name: &str,
    user_assump_games: Option<(&[Spanned<Stmt>], &[Spanned<Stmt>])>,
    red_params: &[Param],
    red_body: &[Spanned<Stmt>],
    from_game: &[Spanned<Stmt>],
    from_params: &[String],
    from_types: &BTreeMap<String, String>,
    from_groups: &BTreeSet<String>,
    from_non_groups: &BTreeSet<String>,
    to_game: &[Spanned<Stmt>],
    to_params: &[String],
    to_types: &BTreeMap<String, String>,
    to_groups: &BTreeSet<String>,
    to_non_groups: &BTreeSet<String>,
    impure_fns: &BTreeSet<String>,
    file_ctx: &FileLowerContext,
) -> ReductionCheckResult {
    let mut p_from: Vec<String> = from_params.to_vec();
    p_from.extend(impure_fns.iter().cloned());
    let mut p_to: Vec<String> = to_params.to_vec();
    p_to.extend(impure_fns.iter().cloned());

    let candidates: Vec<(Vec<Spanned<Stmt>>, Vec<Spanned<Stmt>>)> =
        if let Some((r, i)) = user_assump_games {
            vec![(r.to_vec(), i.to_vec())]
        } else {
            let built = builtin_assumption_game_variants(assump_name);
            if built.is_empty() {
                return ReductionCheckResult::UnsupportedAssumption {
                    assumption: assump_name.to_string(),
                };
            }
            built
        };

    let mut best_mismatch: Option<(&'static str, String)> = None;
    let mut inst_candidates: Vec<(Vec<Vec<Spanned<Stmt>>>, Vec<Vec<Spanned<Stmt>>>)> =
        Vec::with_capacity(candidates.len());

    for (assump_real, assump_ideal) in &candidates {
        let inst_reals =
            match inline_assumption_into_reduction_variants_checked(assump_real, red_params, red_body) {
                Ok(v) => v,
                Err(msg) => {
                    best_mismatch = Some(("real", msg));
                    continue;
                }
            };
        let inst_ideals =
            match inline_assumption_into_reduction_variants_checked(assump_ideal, red_params, red_body) {
                Ok(v) => v,
                Err(msg) => {
                    best_mismatch = Some(("ideal", msg));
                    continue;
                }
            };
        inst_candidates.push((inst_reals, inst_ideals));
    }

    // Pass 1: Fast `CanonIdentical` pre-pass across all candidate templates so an exact
    // additive/multiplicative match succeeds immediately without spending `egg` budget
    // saturating mismatched assumption notations (e.g. `g^x` vs `x * G`).
    for (inst_reals, inst_ideals) in &inst_candidates {
        let fwd_real_ok = inst_reals.iter().find_map(|ir| {
            check_adjacent_games_canon_identical_only(
                from_game,
                &p_from,
                from_types,
                from_groups,
                from_non_groups,
                ir,
                &p_from,
                from_types,
                from_groups,
                from_non_groups,
                file_ctx,
            )
        });
        if let Some(real_trace) = fwd_real_ok {
            let fwd_ideal_ok = inst_ideals.iter().find_map(|ii| {
                check_adjacent_games_canon_identical_only(
                    ii,
                    &p_to,
                    to_types,
                    to_groups,
                    to_non_groups,
                    to_game,
                    &p_to,
                    to_types,
                    to_groups,
                    to_non_groups,
                    file_ctx,
                )
            });
            if let Some(ideal_trace) = fwd_ideal_ok {
                return ReductionCheckResult::Verified {
                    real_trace,
                    ideal_trace,
                    swapped: false,
                };
            }
        }

        let rev_ideal_ok = inst_ideals.iter().find_map(|ii| {
            check_adjacent_games_canon_identical_only(
                from_game,
                &p_from,
                from_types,
                from_groups,
                from_non_groups,
                ii,
                &p_from,
                from_types,
                from_groups,
                from_non_groups,
                file_ctx,
            )
        });
        if let Some(ideal_trace) = rev_ideal_ok {
            let rev_real_ok = inst_reals.iter().find_map(|ir| {
                check_adjacent_games_canon_identical_only(
                    ir,
                    &p_to,
                    to_types,
                    to_groups,
                    to_non_groups,
                    to_game,
                    &p_to,
                    to_types,
                    to_groups,
                    to_non_groups,
                    file_ctx,
                )
            });
            if let Some(real_trace) = rev_real_ok {
                return ReductionCheckResult::Verified {
                    real_trace,
                    ideal_trace,
                    swapped: true,
                };
            }
        }
    }

    // Pass 2: Full `egg` rewrite fallback, preserving partial-match mismatch diagnostics.
    for (inst_reals, inst_ideals) in &inst_candidates {

        // 1. Forward orientation: from_game == inst_real AND inst_ideal == to_game
        let mut fwd_real_ok: Option<ReductionEndpointTraceIR> = None;
        let mut fwd_real_err: Option<String> = None;
        for ir in inst_reals {
            match equiv_result_to_endpoint_trace(check_adjacent_games_equiv_with_file_context(
                from_game,
                &p_from,
                from_types,
                from_groups,
                from_non_groups,
                ir,
                &p_from,
                from_types,
                from_groups,
                from_non_groups,
                file_ctx,
            )) {
                Ok(tr) => {
                    fwd_real_ok = Some(tr);
                    break;
                }
                Err(e) => {
                    if fwd_real_err.is_none() {
                        fwd_real_err = Some(e);
                    }
                }
            }
        }

        let mut fwd_ideal_ok: Option<ReductionEndpointTraceIR> = None;
        let mut fwd_ideal_err: Option<String> = None;
        for ii in inst_ideals {
            match equiv_result_to_endpoint_trace(check_adjacent_games_equiv_with_file_context(
                ii,
                &p_to,
                to_types,
                to_groups,
                to_non_groups,
                to_game,
                &p_to,
                to_types,
                to_groups,
                to_non_groups,
                file_ctx,
            )) {
                Ok(tr) => {
                    fwd_ideal_ok = Some(tr);
                    break;
                }
                Err(e) => {
                    if fwd_ideal_err.is_none() {
                        fwd_ideal_err = Some(e);
                    }
                }
            }
        }

        if let (Some(real_trace), Some(ideal_trace)) = (fwd_real_ok.clone(), fwd_ideal_ok.clone()) {
            return ReductionCheckResult::Verified {
                real_trace,
                ideal_trace,
                swapped: false,
            };
        }

        // 2. Reversed orientation: from_game == inst_ideal AND inst_real == to_game
        let mut rev_ideal_ok: Option<ReductionEndpointTraceIR> = None;
        let mut rev_ideal_err: Option<String> = None;
        for ii in inst_ideals {
            match equiv_result_to_endpoint_trace(check_adjacent_games_equiv_with_file_context(
                from_game,
                &p_from,
                from_types,
                from_groups,
                from_non_groups,
                ii,
                &p_from,
                from_types,
                from_groups,
                from_non_groups,
                file_ctx,
            )) {
                Ok(tr) => {
                    rev_ideal_ok = Some(tr);
                    break;
                }
                Err(e) => {
                    if rev_ideal_err.is_none() {
                        rev_ideal_err = Some(e);
                    }
                }
            }
        }

        let mut rev_real_ok: Option<ReductionEndpointTraceIR> = None;
        let mut rev_real_err: Option<String> = None;
        for ir in inst_reals {
            match equiv_result_to_endpoint_trace(check_adjacent_games_equiv_with_file_context(
                ir,
                &p_to,
                to_types,
                to_groups,
                to_non_groups,
                to_game,
                &p_to,
                to_types,
                to_groups,
                to_non_groups,
                file_ctx,
            )) {
                Ok(tr) => {
                    rev_real_ok = Some(tr);
                    break;
                }
                Err(e) => {
                    if rev_real_err.is_none() {
                        rev_real_err = Some(e);
                    }
                }
            }
        }

        if let (Some(real_trace), Some(ideal_trace)) = (rev_real_ok.clone(), rev_ideal_ok.clone()) {
            return ReductionCheckResult::Verified {
                real_trace,
                ideal_trace,
                swapped: true,
            };
        }

        // Track the most informative mismatch (prefer a partial match that pinpoints a single bad endpoint!).
        if let (Some(_), Some(err)) = (fwd_real_ok.as_ref(), fwd_ideal_err.as_ref()) {
            best_mismatch = Some(("ideal", err.clone()));
        } else if let (Some(_), Some(err)) = (fwd_ideal_ok.as_ref(), fwd_real_err.as_ref()) {
            best_mismatch = Some(("real", err.clone()));
        } else if let (Some(_), Some(err)) = (rev_real_ok.as_ref(), rev_ideal_err.as_ref()) {
            best_mismatch = Some(("ideal", err.clone()));
        } else if let (Some(_), Some(err)) = (rev_ideal_ok.as_ref(), rev_real_err.as_ref()) {
            best_mismatch = Some(("real", err.clone()));
        } else if best_mismatch.is_none() {
            best_mismatch = Some((
                "real",
                fwd_real_err.unwrap_or_else(|| "endpoint expressions differ".to_string()),
            ));
        }
    }

    let (endpoint, detail) =
        best_mismatch.unwrap_or(("real", "reduction endpoints do not match".to_string()));
    ReductionCheckResult::Mismatch { endpoint, detail }
}


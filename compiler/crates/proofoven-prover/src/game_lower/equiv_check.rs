use proofoven_rewrite::{EggBudget, EquivOutcome, RewriteProofTrace, RewriteStep};
use proofoven_syntax::{Spanned, Stmt, TopDecl};
use std::collections::{BTreeMap, BTreeSet};

use super::binder_canon::GameEquivResult;
use super::deep_crypto::DeepCryptoExpr;
use super::equiv::{classify_unchecked_reason, prepare_adjacent_games_exprs};
use super::file_context::FileLowerContext;
use super::sexp::sanitize_sexp_atom;

#[allow(clippy::too_many_arguments)]
pub fn check_adjacent_games_equiv_with_file_context(
    g1: &[Spanned<Stmt>],
    p1: &[String],
    t1: &BTreeMap<String, String>,
    grp1: &BTreeSet<String>,
    non_grp1: &BTreeSet<String>,
    g2: &[Spanned<Stmt>],
    p2: &[String],
    t2: &BTreeMap<String, String>,
    grp2: &BTreeSet<String>,
    non_grp2: &BTreeSet<String>,
    file_ctx: &FileLowerContext,
) -> GameEquivResult {
    let (e1, e2, budget_reason) = prepare_adjacent_games_exprs(
        g1, p1, t1, grp1, non_grp1, g2, p2, t2, grp2, non_grp2, file_ctx,
    );

    // Fail closed when either game hit a lowering budget cutoff (e.g., branch depth cutoff).
    if let Some(reason) = budget_reason {
        return GameEquivResult::NotEquivalent {
            lhs_expr: e1,
            rhs_expr: e2,
            reason: format!("lowering budget exhausted: {reason}"),
            unchecked_reason: Some(reason),
        };
    }

    // AUD-PRV-7: Never equate games containing an empty/invalid sampling distribution (`uniform(5..2)`).
    if expr_has_invalid_empty_dist(&e1) || expr_has_invalid_empty_dist(&e2) {
        return GameEquivResult::NotEquivalent {
            lhs_expr: e1,
            rhs_expr: e2,
            reason: "game contains an empty or invalid sampling distribution".to_string(),
            unchecked_reason: Some("empty or invalid sampling distribution".to_string()),
        };
    }

    if e1 == e2 {
        return GameEquivResult::CanonIdentical {
            lhs_expr: e1,
            rhs_expr: e2,
        };
    }

    // Kimi:RT-1-46: Fail closed on non-identical opaque loops instead of feeding them to egg.
    if expr_has_app_head(&e1, "$opaque_for$")
        || expr_has_app_head(&e2, "$opaque_for$")
        || expr_has_app_head(&e1, "$opaque_while$")
        || expr_has_app_head(&e2, "$opaque_while$")
    {
        return GameEquivResult::NotEquivalent {
            lhs_expr: e1,
            rhs_expr: e2,
            reason: "loop semantics differ or require unrolling/invariant proof".to_string(),
            unchecked_reason: Some(
                "loop semantics cannot be soundly simplified without unrolling or invariant proof"
                    .to_string(),
            ),
        };
    }

    // DS:EXT-GW5-195: Fail closed on non-identical call-site `using` overrides.
    if expr_has_app_head(&e1, "$using_call") || expr_has_app_head(&e2, "$using_call") {
        return GameEquivResult::NotEquivalent {
            lhs_expr: e1,
            rhs_expr: e2,
            reason: "call-site `using` overrides differ or are unsupported by rewrite rules"
                .to_string(),
            unchecked_reason: Some(
                "call-site `using` override cannot be soundly equated via rewrite rules"
                    .to_string(),
            ),
        };
    }

    let s1 = e1.to_sexp();
    let s2 = e2.to_sexp();
    match proofoven_rewrite::prove_equiv(&s1, &s2, EggBudget::default()) {
        EquivOutcome::Proved(trace) => match proofoven_rewrite::replay_trace(&trace) {
            Ok(()) => GameEquivResult::RewriteProved {
                lhs_expr: e1,
                rhs_expr: e2,
                trace,
            },
            Err(err) => {
                let reason = format!("rewrite trace replay failed: {err}");
                let unchecked_reason = classify_unchecked_reason(&e1, &e2, &reason);
                GameEquivResult::NotEquivalent {
                    lhs_expr: e1,
                    rhs_expr: e2,
                    reason,
                    unchecked_reason,
                }
            }
        },
        other => {
            // Congruence fallback: when both games share identical leading `(sample v d ...)`
            // binders (e.g., ElGamal `(g^a)^b` vs `g^(a*b)` under `a <-$ Z_q; b <-$ Z_q`),
            // strip matching outer `Sample` frames, prove the inner body equivalent, and wrap
            // every step back in the stripped `Sample` context.
            if let Some(trace) = try_prove_under_matching_samples(&e1, &e2) {
                return GameEquivResult::RewriteProved {
                    lhs_expr: e1,
                    rhs_expr: e2,
                    trace,
                };
            }
            let reason = match other {
                EquivOutcome::NotEquivalent { reason } => reason,
                EquivOutcome::BudgetExhausted { reason, .. } => {
                    format!("rewrite budget exhausted: {reason}")
                }
                EquivOutcome::SideConditionRejected { code, reason, .. } => {
                    format!("side-condition rejected ({code}): {reason}")
                }
                EquivOutcome::Proved(_) => String::from("unexpected proved outcome in fallback"),
            };
            let unchecked_reason = classify_unchecked_reason(&e1, &e2, &reason);
            GameEquivResult::NotEquivalent {
                lhs_expr: e1,
                rhs_expr: e2,
                reason,
                unchecked_reason,
            }
        }
    }
}

fn expr_has_app_head(expr: &DeepCryptoExpr, head: &str) -> bool {
    match expr {
        DeepCryptoExpr::App(f, args) => f == head || args.iter().any(|a| expr_has_app_head(a, head)),
        DeepCryptoExpr::UnOp(_, e) => expr_has_app_head(e, head),
        DeepCryptoExpr::BinOp(_, l, r) => expr_has_app_head(l, head) || expr_has_app_head(r, head),
        DeepCryptoExpr::LetBind(_, r, b) => expr_has_app_head(r, head) || expr_has_app_head(b, head),
        DeepCryptoExpr::Sample(_, _, b) => expr_has_app_head(b, head),
        DeepCryptoExpr::Var(_) | DeepCryptoExpr::Const(_) => false,
    }
}

pub(super) fn expr_has_invalid_empty_dist(expr: &DeepCryptoExpr) -> bool {
    match expr {
        DeepCryptoExpr::Sample(_, dist, body) => {
            dist.starts_with("$dist$empty$") || expr_has_invalid_empty_dist(body)
        }
        DeepCryptoExpr::UnOp(_, e) => expr_has_invalid_empty_dist(e),
        DeepCryptoExpr::BinOp(_, l, r) => {
            expr_has_invalid_empty_dist(l) || expr_has_invalid_empty_dist(r)
        }
        DeepCryptoExpr::LetBind(_, r, b) => {
            expr_has_invalid_empty_dist(r) || expr_has_invalid_empty_dist(b)
        }
        DeepCryptoExpr::App(_, args) => args.iter().any(expr_has_invalid_empty_dist),
        _ => false,
    }
}

fn try_prove_under_matching_samples(
    e1: &DeepCryptoExpr,
    e2: &DeepCryptoExpr,
) -> Option<RewriteProofTrace> {
    let mut frames: Vec<(&str, &str)> = Vec::new();
    let mut cur1 = e1;
    let mut cur2 = e2;
    while let (
        DeepCryptoExpr::Sample(v1, d1, b1),
        DeepCryptoExpr::Sample(v2, d2, b2),
    ) = (cur1, cur2)
    {
        if v1 == v2 && d1 == d2 {
            frames.push((v1.as_str(), d1.as_str()));
            cur1 = b1;
            cur2 = b2;
        } else {
            break;
        }
    }
    if frames.is_empty() {
        return None;
    }
    let s1 = cur1.to_sexp();
    let s2 = cur2.to_sexp();
    let EquivOutcome::Proved(inner_trace) =
        proofoven_rewrite::prove_equiv(&s1, &s2, EggBudget::default())
    else {
        return None;
    };
    if proofoven_rewrite::replay_trace(&inner_trace).is_err() {
        return None;
    }

    let wrap = |sexp: &str| -> String {
        let mut out = sexp.to_string();
        for &(v, d) in frames.iter().rev() {
            let dist_tok = match d {
                "BitVec" | "Bits" | "U" => "U",
                "ZMod" | "Z_q" | "Zq" => "Zq",
                other => other,
            };
            out = format!("(sample {} {dist_tok} {out})", sanitize_sexp_atom(v));
        }
        out
    };

    let wrapped_steps: Vec<RewriteStep> = inner_trace
        .steps
        .into_iter()
        .map(|st| RewriteStep {
            rule_id: st.rule_id,
            direction: st.direction,
            before: wrap(&st.before),
            after: wrap(&st.after),
        })
        .collect();

    Some(RewriteProofTrace {
        lhs: e1.to_sexp(),
        rhs: e2.to_sexp(),
        steps: wrapped_steps,
        used_rules: inner_trace.used_rules,
        replayed_valid: true,
        reversed: inner_trace.reversed,
    })
}

/// Extract all top-level and proof-local `game` bodies by name from a slice of `TopDecl`s.
pub fn collect_game_bodies<'a>(decls: &[&'a Spanned<TopDecl>]) -> BTreeMap<String, &'a [Spanned<Stmt>]> {
    let mut map = BTreeMap::new();
    for d in decls {
        if let TopDecl::Game { name, body, .. } = &d.node {
            map.insert(name.clone(), body.as_slice());
        }
    }
    map
}


use std::collections::BTreeSet;

use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use proofoven_syntax::{BinOp, Expr, Span};

use crate::bound_algebra::{format_expr_compact, BoundExpr};
use crate::types::{HopVerification, SchemeNotionClaimInfo};

use super::context::ProofContext;
use super::helpers_decls::{endpoint_model_name, collect_claim_conjuncts, hops_connect_endpoints};

impl<'a> ProofContext<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn validate_claim_shape_exhaustive(
        &self,
        thm_name: &str,
        claim: &Expr,
        span: Span,
        qualify_sim_claim: bool,
        scheme_notion_claim: Option<&SchemeNotionClaimInfo>,
        defined_games: &BTreeSet<String>,
        hops: &[HopVerification],
        hop_is_synthetic: &[bool],
        assumption_cone: &[String],
        claimed_expr: &Option<BoundExpr>,
        summed_bound: &BoundExpr,
        admit_count: &mut usize,
        has_failure: &mut bool,
        has_underbaked: &mut bool,
        diags: &mut Vec<DiagnosticEnvelope>,
    ) {
        match claim {
            Expr::Binary {
                op: BinOp::Indist | BinOp::IndistComp | BinOp::IndistStat | BinOp::IndistPerf,
                ..
            } => {}
            Expr::Binary {
                op: BinOp::IsNotion,
                lhs,
                rhs,
            } => {
                // DS:EXT-GW5-194: Require a verified/deferred scheme-notion claim matching `S is N`.
                let sname = endpoint_model_name(&lhs.node);
                let nname = format_expr_compact(&rhs.node).trim().to_string();
                let matched = scheme_notion_claim.is_some_and(|info| {
                    info.scheme_name == sname && info.notion_name == nname
                });
                if !matched && !*has_failure {
                    *has_underbaked = true;
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_PROVER_UNCHECKED_CLAIM",
                            OvenVerdict::Underbaked,
                            span,
                            format!(
                                "scheme-notion claim '{sname} is {nname}' in '{thm_name}' is not backed by a matching scheme-notion reduction or hybrid proof"
                            ),
                        )
                        .with_cause(BurnCause::CapabilityGap)
                        .with_repair(format!(
                            "Prove '{sname} is {nname}' using `by reduce <Assump> using <Reduction>` (or functor hybrid proof), not unrelated game hops."
                        )),
                    );
                }
            }
            Expr::Realizes { .. } => {
                if !qualify_sim_claim && !*has_failure {
                    self.record_unchecked_tactic_gap(
                        "claim `realizes`",
                        span,
                        admit_count,
                        has_underbaked,
                        diags,
                    );
                }
            }
            Expr::Indiff { .. } => {
                if !*has_failure {
                    self.record_unchecked_tactic_gap(
                        "claim `indiff`",
                        span,
                        admit_count,
                        has_underbaked,
                        diags,
                    );
                }
            }
            Expr::Binary { op: BinOp::And, .. } => {
                // DS:EXT-GW5-154: Recursively validate every conjunct in a conjunction claim.
                let mut conjuncts = Vec::new();
                collect_claim_conjuncts(claim, &mut conjuncts);
                for conj in conjuncts {
                    match conj {
                        Expr::Binary {
                            op:
                                op @ (BinOp::Indist
                                | BinOp::IndistComp
                                | BinOp::IndistStat
                                | BinOp::IndistPerf),
                            lhs,
                            rhs,
                        } => {
                            let l = format_expr_compact(&lhs.node).trim().to_string();
                            let r = format_expr_compact(&rhs.node).trim().to_string();
                            let endpoints_defined =
                                self.is_defined_claim_endpoint(&lhs.node, defined_games)
                                    && self.is_defined_claim_endpoint(&rhs.node, defined_games);
                            let op_ok = match op {
                                BinOp::IndistPerf => {
                                    claimed_expr.as_ref().is_none_or(BoundExpr::is_zero)
                                        && summed_bound.is_zero()
                                        && self
                                            .collect_computational_assumptions_for_claim(
                                                assumption_cone,
                                                conj,
                                            )
                                            .is_empty()
                                }
                                BinOp::IndistStat => {
                                    claimed_expr
                                        .as_ref()
                                        .is_none_or(|b| b.adv_terms.is_empty())
                                        && summed_bound.adv_terms.is_empty()
                                        && self
                                            .collect_computational_assumptions_for_claim(
                                                assumption_cone,
                                                conj,
                                            )
                                            .is_empty()
                                }
                                _ => true,
                            };
                            let proved_by_chain =
                                hops_connect_endpoints(hops, hop_is_synthetic, &l, &r);
                            if (!endpoints_defined || !op_ok || !proved_by_chain) && !*has_failure {
                                *has_underbaked = true;
                                diags.push(
                                    DiagnosticEnvelope::error(
                                        "E_PROVER_UNCHECKED_CLAIM",
                                        OvenVerdict::Underbaked,
                                        span,
                                        format!(
                                            "conjunct '{}' in compound claim of '{thm_name}' is not proved (endpoints_defined={endpoints_defined}, op_ok={op_ok}, proved_by_chain={proved_by_chain})",
                                            format_expr_compact(conj)
                                        ),
                                    )
                                    .with_cause(BurnCause::CapabilityGap)
                                    .with_repair("Split compound `and` claims into separate theorems, each with its own complete proof chain."),
                                );
                            }
                        }
                        Expr::Binary {
                            op: BinOp::IsNotion,
                            ..
                        }
                        | Expr::Realizes { .. }
                        | Expr::Indiff { .. } => {
                            self.validate_claim_shape_exhaustive(
                                thm_name,
                                conj,
                                span,
                                qualify_sim_claim,
                                scheme_notion_claim,
                                defined_games,
                                hops,
                                hop_is_synthetic,
                                assumption_cone,
                                claimed_expr,
                                summed_bound,
                                admit_count,
                                has_failure,
                                has_underbaked,
                                diags,
                            );
                        }
                        other => {
                            if !*has_failure {
                                *has_underbaked = true;
                                diags.push(
                                    DiagnosticEnvelope::error(
                                        "E_PROVER_UNCHECKED_CLAIM",
                                        OvenVerdict::Underbaked,
                                        span,
                                        format!(
                                            "unsupported conjunct '{}' in compound claim of '{thm_name}'",
                                            format_expr_compact(other)
                                        ),
                                    )
                                    .with_cause(BurnCause::CapabilityGap)
                                    .with_repair("Replace with supported single-relation claims (`===`, `~=_s`, `~=_c`, `S is N`, `P realizes F`)."),
                                );
                            }
                        }
                    }
                }
            }
            Expr::Binary {
                op:
                    BinOp::Pow
                    | BinOp::Mul
                    | BinOp::Div
                    | BinOp::Mod
                    | BinOp::ClMul
                    | BinOp::Add
                    | BinOp::Sub
                    | BinOp::RotL
                    | BinOp::RotR
                    | BinOp::Shl
                    | BinOp::Shr
                    | BinOp::Concat
                    | BinOp::Inter
                    | BinOp::Union
                    | BinOp::BitAnd
                    | BinOp::Xor
                    | BinOp::BitOr
                    | BinOp::Eq
                    | BinOp::Ne
                    | BinOp::Lt
                    | BinOp::Le
                    | BinOp::Gt
                    | BinOp::Ge
                    | BinOp::In
                    | BinOp::Or
                    | BinOp::Implies
                    | BinOp::Iff
                    | BinOp::Tensor
                    | BinOp::After,
                ..
            }
            | Expr::Int(_)
            | Expr::BigInt(_)
            | Expr::Float(_)
            | Expr::Bool(_)
            | Expr::Str(_)
            | Expr::Bits { .. }
            | Expr::HexBytes(_)
            | Expr::Ident(_)
            | Expr::Unary { .. }
            | Expr::Call { .. }
            | Expr::Field { .. }
            | Expr::Index { .. }
            | Expr::Slice { .. }
            | Expr::Range { .. }
            | Expr::Tuple(_)
            | Expr::List(_)
            | Expr::Set(_)
            | Expr::Map(_)
            | Expr::ListComp { .. }
            | Expr::SetComp { .. }
            | Expr::Lambda { .. }
            | Expr::InlineSample(_)
            | Expr::Card(_)
            | Expr::IfExpr { .. }
            | Expr::Prob(_) => {
                let _ = has_failure;
                *has_underbaked = true;
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_PROVER_UNCHECKED_CLAIM",
                        OvenVerdict::Underbaked,
                        span,
                        format!(
                            "unsupported claim shape '{}' in '{thm_name}' (fail-closed)",
                            format_expr_compact(claim)
                        ),
                    )
                    .with_cause(BurnCause::CapabilityGap)
                    .with_repair("Use a supported claim form (`L === R`, `L ~=_s R`, `L ~=_c R`, `S is N`, `P realizes F`), or split compound claims into separate theorems."),
                );
            }
        }
    }
}

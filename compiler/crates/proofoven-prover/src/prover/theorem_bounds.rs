use std::collections::{BTreeMap, BTreeSet};

use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict};
use proofoven_syntax::{BinOp, Expr, Span, Spanned, TheoremHeaders};

use crate::bound_algebra::{parse_bound_ast_with_consts, BoundExpr};
use crate::estimator::is_shor_broken_assumption;
use crate::types::SecurityRegime;

use super::context::ProofContext;
use super::theorem_headers::HeaderCheckOutput;
use super::theorem::TheoremAccum;
use super::helpers_params::is_assumption_pq_hybrid_guarded;
use super::helpers_bounds::eval_check_bound_relation;

impl<'a> ProofContext<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_theorem_bounds(
        &self,
        name: &str,
        headers: &TheoremHeaders,
        span: Span,
        scoped_consts: &BTreeMap<String, Expr>,
        hdr: &HeaderCheckOutput,
        summed_bound: &BoundExpr,
        case_bound_map: &BTreeMap<String, BoundExpr>,
        pending_check_bounds: Vec<(Span, &'a Spanned<Expr>, &'a Spanned<Expr>)>,
        acc: &mut TheoremAccum,
    ) -> (bool, BoundExpr, SecurityRegime) {
        let assuming_only = &hdr.assuming_only;
        let is_quantum_context = hdr.is_quantum_context;
        let claimed_expr = &hdr.claimed_expr;
        let _hops = &acc.hops;
        let has_failure = &mut acc.has_failure;
        let diags = &mut acc.diags;
        let mut bound_algebra_valid = true;
        if let Some(claimed) = claimed_expr {
            let mismatches = summed_bound.check_le(claimed);
            if !mismatches.is_empty() {
                bound_algebra_valid = false;
                *has_failure = true;
                for mm in mismatches {
                    diags.push(
                        DiagnosticEnvelope::error(
                            mm.diagnostic_code(),
                            OvenVerdict::Burnt,
                            headers.bound.as_ref().map(|b| b.span).unwrap_or(span),
                            format!("in '{name}': {}", mm.message()),
                        )
                        .with_cause(BurnCause::BoundFalsified)
                        .with_repair("Adjust the theorem bound header to include every hop's assumption term and hybrid multiplier."),
                    );
                }
            }
        }

        // Spec 14 PRF-04 + W1-P2-21: Evaluate EVERY `check_bound lhs <= rhs` using exact
        // polarity-sound `BoundExpr` comparison (`LHS` upper-bound, `RHS` lower-bound),
        // including `max(...)`, `sqrt(...)`, `case corrupt(X)`, and `claimed_bound`!
        let claimed_lower_cb = claimed_expr
            .as_ref()
            .cloned()
            .unwrap_or_else(BoundExpr::zero);
        let claimed_upper_cb = headers
            .bound
            .as_ref()
            .map(|b| parse_bound_ast_with_consts(&b.node, scoped_consts))
            .unwrap_or_else(BoundExpr::zero);
        for (cb_span, cb_lhs, cb_rhs) in pending_check_bounds {
            match eval_check_bound_relation(
                BinOp::Le,
                &cb_lhs.node,
                &cb_rhs.node,
                case_bound_map,
                &claimed_upper_cb,
                &claimed_lower_cb,
                summed_bound,
                scoped_consts,
            ) {
                Ok((lb, rb, mms)) => {
                    if !mms.is_empty() {
                        bound_algebra_valid = false;
                        *has_failure = true;
                        for mm in mms {
                            diags.push(
                                DiagnosticEnvelope::error(
                                    "E_PROVER_CHECK_BOUND_FAILED",
                                    OvenVerdict::Burnt,
                                    cb_span,
                                    format!(
                                        "check_bound `{} <= {}` failed: {}",
                                        lb.format_canonical(),
                                        rb.format_canonical(),
                                        mm.message()
                                    ),
                                )
                                .with_cause(BurnCause::BoundFalsified)
                                .with_repair("Fix the proof hops or theorem `bound:` so the `check_bound` inequality holds."),
                            );
                        }
                    }
                }
                Err(err) => {
                    bound_algebra_valid = false;
                    *has_failure = true;
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_PROVER_CHECK_BOUND_FAILED",
                            OvenVerdict::Burnt,
                            cb_span,
                            format!("check_bound evaluation failed: {err}"),
                        )
                        .with_cause(BurnCause::BoundFalsified),
                    );
                }
            }
        }

        let effective_bound = claimed_expr
            .clone()
            .unwrap_or_else(|| summed_bound.clone());

        // Quantum adequacy enforcement for Shor-broken computational assumptions:
        // Under any quantum context (`--quantum`, `threat: ... QPT/quantum/QROM`, referenced
        // protocol `threat:`, or `refine { target: quantum ... }`), every Shor-broken assumption
        // in `headers.assuming` OR the theorem's bound MUST fail with `E_ADEQ_QUANTUM_BROKEN_ASSUMP`
        // unless structurally guarded by a `|` disjunction containing a PQ-safe, non-broken disjunct
        // (`AUD-QUANT-01`).
        if is_quantum_context {
            let mut reported_shor = BTreeSet::new();
            let candidate_assumps = assuming_only
                .iter()
                .cloned()
                .chain(effective_bound.adv_terms.keys().map(|k| k.name.clone()));
            for assump_name in candidate_assumps {
                let key = assump_name.to_ascii_lowercase();
                if reported_shor.contains(&key) {
                    continue;
                }
                if is_shor_broken_assumption(&assump_name)
                    && !is_assumption_pq_hybrid_guarded(&assump_name, headers)
                {
                    reported_shor.insert(key);
                    *has_failure = true;
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_ADEQ_QUANTUM_BROKEN_ASSUMP",
                            OvenVerdict::Burnt,
                            span,
                            format!(
                                "theorem '{name}' relies on classical assumption '{assump_name}' under a quantum / QPT threat model (broken in polynomial time by Shor's algorithm: 0.0 b quantum security)"
                            ),
                        )
                        .with_cause(BurnCause::AdequacyCollapse)
                        .with_repair(format!(
                            "Replace Shor-broken assumption '{assump_name}' with a post-quantum lattice/hash primitive (e.g. MLWE / LatticeTLP / ML-KEM / ML-DSA) or combine via an explicit disjunction `{assump_name} | MLWE`."
                        )),
                    );
                }
            }
        }

        let regime = if effective_bound.classify_regime() == SecurityRegime::Computational {
            SecurityRegime::Computational
        } else {
            summed_bound.classify_regime()
        };

        (bound_algebra_valid, effective_bound, regime)
    }
}

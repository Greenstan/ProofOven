use std::collections::{BTreeMap, BTreeSet};

use proofoven_ir::{DiagnosticEnvelope, OvenVerdict};
use proofoven_syntax::{Expr, HopStrategy, Span, TheoremHeaders};

use crate::bound_algebra::BoundExpr;
use crate::game_lower::ResolvedGame;
use crate::types::{HopStatus, HopVerification, ReductionEndpointTraceIR, SchemeNotionClaimInfo};

pub(super) struct HopEnv<'a> {
    pub(super) case_name: &'a str,
    pub(super) is_corrupt_case: bool,
    pub(super) in_declared_sim_case: bool,
    pub(super) corrupted_parties: &'a BTreeSet<String>,
    pub(super) current_scope: &'a str,
    pub(super) scoped_consts: &'a BTreeMap<String, Expr>,
    pub(super) headers: &'a TheoremHeaders,
    pub(super) from_game: &'a str,
    pub(super) to_game: &'a str,
    pub(super) is_standalone_by: bool,
    pub(super) strategy: &'a HopStrategy,
    pub(super) kind: &'a str,
    pub(super) explicit_loss: &'a Option<BoundExpr>,
    pub(super) span: Span,
    pub(super) assuming_only: &'a [String],
    pub(super) assumption_cone: &'a [String],
    pub(super) claim_anchors: &'a BTreeSet<String>,
    pub(super) scheme_notion_ctx: Option<(&'a str, &'a str, bool)>,
    pub(super) claimed_bound_str: &'a str,
    pub(super) proof_has_reduce: bool,
    pub(super) defined_games: &'a BTreeSet<String>,
    pub(super) local_games: &'a BTreeMap<String, ResolvedGame>,
    pub(super) lemma_proved: &'a BTreeMap<String, bool>,
    pub(super) lemma_verdicts: &'a BTreeMap<String, OvenVerdict>,
}

pub(super) struct HopState<'a> {
    pub(super) status: HopStatus,
    pub(super) mechanically_verified: bool,
    pub(super) proof_trace: Option<proofoven_rewrite::RewriteProofTrace>,
    pub(super) reduction_real_trace: Option<ReductionEndpointTraceIR>,
    pub(super) reduction_ideal_trace: Option<ReductionEndpointTraceIR>,
    pub(super) detail: String,
    pub(super) hop_loss: BoundExpr,
    pub(super) saw_bad_event_hop: &'a mut bool,
    pub(super) scheme_notion_claim: &'a mut Option<SchemeNotionClaimInfo>,
    pub(super) admit_count: &'a mut usize,
    pub(super) has_failure: &'a mut bool,
    pub(super) has_underbaked: &'a mut bool,
    pub(super) has_weak: &'a mut bool,
    pub(super) forked_assumptions: &'a mut BTreeSet<String>,
    pub(super) checked_simulators: &'a mut BTreeSet<String>,
    pub(super) diags: &'a mut Vec<DiagnosticEnvelope>,
}

impl<'a> HopState<'a> {
    pub(super) fn into_result(self, env: &HopEnv<'_>) -> (HopVerification, BoundExpr) {
        (
            HopVerification {
                case_name: env.case_name.to_string(),
                from_game: env.from_game.to_string(),
                to_game: env.to_game.to_string(),
                strategy: env.kind.to_string(),
                loss_expr: self.hop_loss.format_canonical(),
                status: self.status,
                proof_trace: self.proof_trace,
                reduction_real_trace: self.reduction_real_trace,
                reduction_ideal_trace: self.reduction_ideal_trace,
                detail: self.detail,
            },
            self.hop_loss,
        )
    }
}

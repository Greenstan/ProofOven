use std::collections::BTreeSet;

use proofoven_ir::{BurnCause, DiagnosticEnvelope, OvenVerdict};

use crate::bound_algebra::{
    canonical_assump_name,
    format_expr_compact,
    parse_bound_str,
    BoundExpr,
    ExactRat,
    SymCoeff,
};
use crate::types::HopStatus;

use super::context::ProofContext;
use super::hop_ctx::{HopEnv, HopState};
use super::helpers_builtins::assump_in_cone;
use super::helpers_params::{
    parse_hcoeff_detail,
    looks_like_bound_expr,
    is_unchopped_merkle_damgard,
    is_ideal_ro_target,
    extract_indiff_simulator,
    infer_u64_param_from_strategy,
};

impl<'a> ProofContext<'a> {
    pub(super) fn eval_hop_h_coeff(
        &self,
        env: &HopEnv<'_>,
        st: &mut HopState<'_>,
    ) {
        let from_game = env.from_game;
        let to_game = env.to_game;
        let strategy = env.strategy;
        let explicit_loss = &env.explicit_loss;
        let span = env.span;
        let assumption_cone = env.assumption_cone;
        let has_failure = &mut *st.has_failure;
        let has_weak = &mut *st.has_weak;
        let diags = &mut *st.diags;
        // Pillar 6.5 — Patarin's H-Coefficient Technique (`by h_coeff`):
        // Adv <= Pr[T_ideal in Bad] + eps1 (ratio deficit).
        // Validate bad-transcript bound + ratio bound `eps1`, reject missing/negative bounds,
        // and clamp/flag `eps1 + eps2 >= 1` as weak (`BurntWeak`).
        let parsed_kv = parse_hcoeff_detail(&strategy.detail);
        let has_explicit_named = parsed_kv.has_named_bad || parsed_kv.has_named_ratio;

        // Reject when bad-transcript probability is explicitly omitted (e.g. `by h_coeff (ratio: 0)`
        // or `by h_coeff ()` with no bad-transcript argument and zero/missing loss).
        let bad_omitted = (has_explicit_named && !parsed_kv.has_named_bad)
            || (strategy.args.is_empty() && explicit_loss.is_none());
        if bad_omitted {
            st.status = HopStatus::Failed;
            *has_failure = true;
            st.detail = format!(
                "h_coeff hop '{from_game} ~> {to_game}' omits bad-transcript probability bound"
            );
            diags.push(
                DiagnosticEnvelope::error(
                    "E_HCOEFF_MISSING_BAD_BOUND",
                    OvenVerdict::Burnt,
                    span,
                    st.detail.clone(),
                )
                .with_cause(BurnCause::BoundFalsified)
                .with_repair("Provide both the bad-transcript event/bound (`bad: ...`) and good-transcript ratio deficit (`ratio: ...`) plus a positive `| loss: ...` bound."),
            );
        }

        // Check for negative bounds in named args or explicit loss.
        let mut bad_bound_opt: Option<BoundExpr> = parsed_kv
            .bad_expr
            .as_deref()
            .filter(|s| looks_like_bound_expr(s))
            .map(parse_bound_str);
        let ratio_bound_opt: Option<BoundExpr> = parsed_kv
            .ratio_expr
            .as_deref()
            .filter(|s| looks_like_bound_expr(s))
            .map(parse_bound_str);

        if let Some(ref bb) = bad_bound_opt {
            if bb.has_negative_term() {
                st.status = HopStatus::Failed;
                *has_failure = true;
                st.detail = format!(
                    "h_coeff bad-transcript bound cannot be negative: '{}'",
                    bb.format_canonical()
                );
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_HCOEFF_INVALID_BOUND",
                        OvenVerdict::Burnt,
                        span,
                        st.detail.clone(),
                    )
                    .with_cause(BurnCause::BoundFalsified),
                );
            }
        }
        if let Some(ref rb) = ratio_bound_opt {
            if rb.has_negative_term() {
                st.status = HopStatus::Failed;
                *has_failure = true;
                st.detail = format!(
                    "h_coeff good-transcript ratio deficit eps1 cannot be negative: '{}'",
                    rb.format_canonical()
                );
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_HCOEFF_INVALID_BOUND",
                        OvenVerdict::Burnt,
                        span,
                        st.detail.clone(),
                    )
                    .with_cause(BurnCause::BoundFalsified),
                );
            }
        }

        if let Some(exp_b) = explicit_loss {
            if exp_b.has_negative_term() {
                st.status = HopStatus::Failed;
                *has_failure = true;
                st.detail = format!(
                    "h_coeff hop has negative loss '{}'",
                    exp_b.format_canonical()
                );
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_HCOEFF_INVALID_BOUND",
                        OvenVerdict::Burnt,
                        span,
                        st.detail.clone(),
                    )
                    .with_cause(BurnCause::BoundFalsified),
                );
            } else if exp_b.is_zero() {
                st.status = HopStatus::Failed;
                *has_failure = true;
                st.detail = format!(
                    "h_coeff hop '{from_game} ~> {to_game}' cannot claim zero loss without bad-transcript probability"
                );
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_HCOEFF_MISSING_BAD_BOUND",
                        OvenVerdict::Burnt,
                        span,
                        st.detail.clone(),
                    )
                    .with_cause(BurnCause::BoundFalsified),
                );
            } else {
                for k in exp_b.adv_terms.keys() {
                    if !assump_in_cone(&k.name, assumption_cone) {
                        st.status = HopStatus::Failed;
                        *has_failure = true;
                        st.detail = format!(
                            "h_coeff loss references undeclared assumption 'Adv({})'",
                            k.name
                        );
                        diags.push(DiagnosticEnvelope::error(
                            "E_PROVER_UNSAT_OBLIGATION",
                            OvenVerdict::Burnt,
                            span,
                            st.detail.clone(),
                        ));
                    }
                }
            }
            st.hop_loss = exp_b.clone();
        } else {
            // Derive hop_loss from bad + ratio if explicit `| loss:` was omitted.
            let mut derived = BoundExpr::zero();
            if let Some(ref bb) = bad_bound_opt {
                derived.add_assign(bb);
            }
            if let Some(ref rb) = ratio_bound_opt {
                derived.add_assign(rb);
            }
            if derived.is_zero() {
                if !bad_omitted {
                    st.status = HopStatus::Failed;
                    *has_failure = true;
                    st.detail = format!(
                        "h_coeff hop '{from_game} ~> {to_game}' requires a positive `| loss: ...` or concrete bad-transcript bound"
                    );
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_HCOEFF_MISSING_BAD_BOUND",
                            OvenVerdict::Burnt,
                            span,
                            st.detail.clone(),
                        )
                        .with_cause(BurnCause::BoundFalsified),
                    );
                }
            } else {
                st.hop_loss = derived;
            }
        }

        // If both bad and ratio bounds are concrete/symbolic, verify (bad + ratio) <= hop_loss.
        if st.status == HopStatus::Verified {
            let mut sum_br = BoundExpr::zero();
            let mut has_br = false;
            if let Some(ref bb) = bad_bound_opt {
                sum_br.add_assign(bb);
                has_br = true;
            }
            if let Some(ref rb) = ratio_bound_opt {
                sum_br.add_assign(rb);
                has_br = true;
            }
            if has_br && !sum_br.is_zero() {
                let mms = sum_br.check_le(&st.hop_loss);
                if !mms.is_empty() {
                    st.status = HopStatus::Failed;
                    *has_failure = true;
                    st.detail = format!(
                        "h_coeff bad+ratio bound '{}' exceeds claimed hop loss '{}'",
                        sum_br.format_canonical(),
                        st.hop_loss.format_canonical()
                    );
                    diags.push(
                        DiagnosticEnvelope::error(
                            "E_LEAN_BOUND_MISMATCH",
                            OvenVerdict::Burnt,
                            span,
                            st.detail.clone(),
                        )
                        .with_cause(BurnCause::BoundFalsified),
                    );
                }
            }
        }

        // Clamp / flag vacuous H-Coefficient bound `eps1 + eps2 >= 1` as weak (`BurntWeak`)
        // using exact arbitrary-precision rational arithmetic (PRF-19).
        let concrete_prob_sum = {
            let b_part = bad_bound_opt
                .as_ref()
                .map(|b| b.exact_constant.clone())
                .unwrap_or_else(ExactRat::zero);
            let r_part = ratio_bound_opt
                .as_ref()
                .map(|r| r.exact_constant.clone())
                .unwrap_or_else(ExactRat::zero);
            let from_parts = b_part.add(&r_part);
            if st.hop_loss.exact_constant >= from_parts {
                st.hop_loss.exact_constant.clone()
            } else {
                from_parts
            }
        };
        if st.status == HopStatus::Verified && concrete_prob_sum >= ExactRat::one() {
            *has_weak = true;
            st.hop_loss.clamp_constant_to_one();
            diags.push(
                DiagnosticEnvelope::error(
                    "W_HCOEFF_VACUOUS_BOUND",
                    OvenVerdict::BurntWeak,
                    span,
                    format!(
                        "h_coeff bound eps1 + eps2 = {} >= 1 is vacuous (clamped to 1)",
                        concrete_prob_sum.format_exact()
                    ),
                )
                .with_cause(BurnCause::WeakBitSecurity)
                .with_repair("Tighten bad-transcript probability or increase block/key size so Pr[Bad] + eps1 << 1."),
            );
        }

        if bad_bound_opt.is_none() && !st.hop_loss.is_zero() {
            bad_bound_opt = Some(st.hop_loss.clone());
        }
        if st.status == HopStatus::Verified {
            let bad_str = bad_bound_opt
                .as_ref()
                .map(BoundExpr::format_canonical)
                .unwrap_or_else(|| st.hop_loss.format_canonical());
            let ratio_str = ratio_bound_opt
                .as_ref()
                .map(BoundExpr::format_canonical)
                .unwrap_or_else(|| "0".to_string());
            let model_str = if strategy.detail.trim().is_empty() {
                "h_coeff_transcript".to_string()
            } else {
                strategy.detail.trim().to_string()
            };
            st.detail = format!("h_coeff[bad={bad_str}; ratio={ratio_str}; model={model_str}]");
        }
    }

    pub(super) fn eval_hop_indiff(
        &self,
        env: &HopEnv<'_>,
        st: &mut HopState<'_>,
    ) {
        let case_name = env.case_name;
        let corrupted_parties = env.corrupted_parties;
        let headers = env.headers;
        let from_game = env.from_game;
        let to_game = env.to_game;
        let strategy = env.strategy;
        let explicit_loss = &env.explicit_loss;
        let span = env.span;
        let has_failure = &mut *st.has_failure;
        let checked_simulators = &mut *st.checked_simulators;
        let diags = &mut *st.diags;
        // Pillar 6.5 — Maurer-Renner-Holenstein Indifferentiability hop (`by indiff`):
        let sim_name = extract_indiff_simulator(strategy, headers);
        let mut lb = BTreeSet::new();
        let mut esc = false;
        for a in &strategy.args {
            self.check_expr_secret_escape(
                &a.node,
                a.span,
                case_name,
                corrupted_parties,
                None,
                &mut lb,
                &mut esc,
                diags,
            );
        }
        if let Some(ref sname) = sim_name {
            let sbase = sname.split('(').next().unwrap_or(sname).trim();
            if let Some((_, sim_body)) = self.simulators.get(sbase) {
                checked_simulators.insert(sbase.to_string());
                let mut sim_lb = BTreeSet::new();
                self.check_stmts_secret_escape(
                    sim_body,
                    &format!("{case_name} / indiff simulator {sbase}"),
                    corrupted_parties,
                    None,
                    &mut sim_lb,
                    &mut esc,
                    diags,
                );
            }
        }
        if esc {
            st.status = HopStatus::Failed;
            *has_failure = true;
            st.detail = "indifferentiability simulator secret escape detected".to_string();
        }

        if is_unchopped_merkle_damgard(from_game) && is_ideal_ro_target(to_game) {
            st.status = HopStatus::Failed;
            *has_failure = true;
            st.detail = format!(
                "plain un-chopped Merkle-Damgard '{from_game}' is NOT indifferentiable from '{to_game}' (length-extension attack)"
            );
            diags.push(
                DiagnosticEnvelope::error(
                    "E_INDIFF_LENGTH_EXTENSION",
                    OvenVerdict::Burnt,
                    span,
                    st.detail.clone(),
                )
                .with_cause(BurnCause::BoundFalsified),
            );
        }

        if sim_name.is_none() {
            st.status = HopStatus::Failed;
            *has_failure = true;
            st.detail = format!(
                "indiff hop '{from_game} ~> {to_game}' is missing an explicit simulator"
            );
            diags.push(
                DiagnosticEnvelope::error(
                    "E_INDIFF_MISSING_SIMULATOR",
                    OvenVerdict::Burnt,
                    span,
                    st.detail.clone(),
                )
                .with_cause(BurnCause::CapabilityGap),
            );
        }

        if let Some(exp_b) = explicit_loss {
            if exp_b.is_zero() || exp_b.has_negative_term() {
                st.status = HopStatus::Failed;
                *has_failure = true;
                st.detail = format!(
                    "indiff hop requires a strictly positive indifferentiability bound, got '{}'",
                    exp_b.format_canonical()
                );
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_INDIFF_INVALID_LOSS",
                        OvenVerdict::Burnt,
                        span,
                        st.detail.clone(),
                    )
                    .with_cause(BurnCause::BoundFalsified),
                );
            }
            st.hop_loss = exp_b.clone();
        } else {
            st.status = HopStatus::Failed;
            *has_failure = true;
            st.detail = format!(
                "indiff hop '{from_game} ~> {to_game}' requires an explicit indifferentiability loss bound"
            );
            diags.push(
                DiagnosticEnvelope::error(
                    "E_INDIFF_INVALID_LOSS",
                    OvenVerdict::Burnt,
                    span,
                    st.detail.clone(),
                )
                .with_cause(BurnCause::BoundFalsified),
            );
        }

        if st.status == HopStatus::Verified {
            let sname = sim_name.unwrap_or_else(|| "Sim".to_string());
            let cap_bits = infer_u64_param_from_strategy(strategy, &["c", "cap", "capacity"], 256);
            let q_budget = infer_u64_param_from_strategy(strategy, &["q", "queries"], 1);
            st.detail = format!("indiff[sim={sname}; q={q_budget}; c={cap_bits}]");
        }
    }

    pub(super) fn eval_hop_agm(
        &self,
        env: &HopEnv<'_>,
        st: &mut HopState<'_>,
    ) {
        let headers = env.headers;
        let from_game = env.from_game;
        let to_game = env.to_game;
        let strategy = env.strategy;
        let kind = env.kind;
        let explicit_loss = &env.explicit_loss;
        let span = env.span;
        let assumption_cone = env.assumption_cone;
        let has_failure = &mut *st.has_failure;
        let diags = &mut *st.diags;
        // Pillar 6.5 — Algebraic Group Model (`in AGM(G)`) / Generic Group Model (`in GGM(G)`):
        if !self.has_agm_or_ggm_in_scope(headers) {
            st.status = HopStatus::Failed;
            *has_failure = true;
            st.detail = format!(
                "algebraic extraction hop '{from_game} ~> {to_game}' via `{kind}` requires `in AGM(G)` or `in GGM(G)` in theorem threat model"
            );
            diags.push(
                DiagnosticEnvelope::error(
                    "E_PROVER_AGM_REQUIRES_MODEL",
                    OvenVerdict::Burnt,
                    span,
                    st.detail.clone(),
                )
                .with_cause(BurnCause::CapabilityGap)
                .with_repair("Declare `threat: ... in AGM(G)` (or `in GGM(G)`) on the theorem header."),
            );
        }

        let cited_assump = strategy
            .args
            .first()
            .map(|a| canonical_assump_name(&format_expr_compact(&a.node)))
            .filter(|s| !s.is_empty() && !s.contains('=') && s.chars().next().is_some_and(|c| c.is_ascii_alphabetic()))
            .unwrap_or_default();

        if !cited_assump.is_empty() && !assump_in_cone(&cited_assump, assumption_cone) {
            // Only enforce if it names a hardness assumption (not a scheme label like `kzg`/`bls`).
            let low = cited_assump.to_ascii_lowercase();
            let is_assump_name = matches!(
                low.split('(').next().unwrap_or(""),
                "dlog" | "ddh" | "cdh" | "q_sdh" | "qsdh" | "sdh" | "co_cdh" | "bilin_ddh"
            );
            if is_assump_name {
                st.status = HopStatus::Failed;
                *has_failure = true;
                st.detail = format!(
                    "AGM/GGM hop cites undeclared assumption '{cited_assump}'"
                );
                diags.push(DiagnosticEnvelope::error(
                    "E_PROVER_UNSAT_OBLIGATION",
                    OvenVerdict::Burnt,
                    span,
                    st.detail.clone(),
                ));
            }
        }

        if let Some(exp_b) = explicit_loss {
            if exp_b.is_zero() || exp_b.has_negative_term() {
                st.status = HopStatus::Failed;
                *has_failure = true;
                st.detail = format!(
                    "AGM/GGM hop requires a strictly positive extraction/Schwartz-Zippel bound, got '{}'",
                    exp_b.format_canonical()
                );
                diags.push(
                    DiagnosticEnvelope::error(
                        "E_PROVER_AGM_INVALID_LOSS",
                        OvenVerdict::Burnt,
                        span,
                        st.detail.clone(),
                    )
                    .with_cause(BurnCause::BoundFalsified),
                );
            }
            st.hop_loss = exp_b.clone();
        } else if !cited_assump.is_empty() {
            st.hop_loss = BoundExpr::adv(&cited_assump, SymCoeff::constant(1.0));
        } else {
            st.hop_loss = parse_bound_str("d / 2^lambda");
        }

        if st.status == HopStatus::Verified {
            let bits = infer_u64_param_from_strategy(strategy, &["bits", "order_bits", "group_bits"], 256);
            let deg = infer_u64_param_from_strategy(strategy, &["deg", "d", "degree"], 1);
            let inputs = infer_u64_param_from_strategy(strategy, &["inputs", "n"], 1);
            let scheme = if !cited_assump.is_empty() {
                cited_assump
            } else {
                kind.to_string()
            };
            st.detail = format!("agm[bits={bits}; deg={deg}; inputs={inputs}; scheme={scheme}]");
        }
    }
}
